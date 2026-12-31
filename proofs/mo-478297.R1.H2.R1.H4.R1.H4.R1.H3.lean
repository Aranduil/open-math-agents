import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @s618392
-- The statement of mo-478297.R1.H2.R1.H4.R1.H4.R1.H3 is word for word the statement of mo-478297.R2.H3.R1.H3;
-- the merged proof of that step (by its author) is reused here with only the names changed.

/- 
本文件改编自 lefttosolve2/open-math-agents 的 mo-478297.R1 系列（@bigdegenenergy，
Apache-2.0），合并依赖并重组归约。下列部分沿用原证明中的数学构造。
https://github.com/lefttosolve2/open-math-agents/tree/2ba9582
-/
/-
本文件改编自 OpenAI Math，Apache-2.0，版本 0364b3e06d1c3b91010358658966a9ae79491f15。
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis
已按定理依赖精简、整合源码，并适配 Lean 4.33.1。
-/

namespace FreeTransfer

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Filter

noncomputable section

private def Claim1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ω : Ultrafilter ℕ),
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (c : O → Q), (∀ a n, c a n = a) →
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
    (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U),
    (∀ a ξ, ρ (c a) (J ξ) = J (a ξ)) ∧
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) ∧
    ∀ a d, 0 ≤ d → (∀ᶠ n in (ω : Filter ℕ), ‖a n‖ ≤ d) → ‖ρ a‖ ≤ d

private def Claim2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  ∀ (P R : StarSubalgebra ℂ O) (F : ℕ → StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → Set.centralizer (Set.centralizer (P : Set O)) = P → R ≤ P →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set O))) = R →
    (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ z : ℂ, x = z • (1 : O)) →
    ∃ u : lp (fun _ : ℕ => O) ∞, (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) ∧
    ∀ l : List (Bool × O), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ R) ∧ (a.1 = false → a.2 ∈ P) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      Tendsto (fun n => ⟪(l.map (fun a => if a.1 then u n * a.2 * star (u n) else a.2)).prod Ω, Ω⟫_ℂ)
        (ω : Filter ℕ) (nhds 0)

private def Claim3 : Prop :=
  ∀ (E U : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (ω : Ultrafilter ℕ),
    (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U) (c : O → Q), (∀ a n, c a n = a) →
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) →
    ∀ (P R : StarSubalgebra ℂ O) (Ω : E) (u : Q),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → R ≤ P →
    Set.centralizer (Set.centralizer (P : Set O)) = P →
    Set.centralizer (Set.centralizer (R : Set O)) = R →
    (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B),
    let T := B →L[ℂ] B
    ∃ (L D A : StarSubalgebra ℂ T) (V : E →ₗᵢ[ℂ] B) (W : B →ₗᵢ[ℂ] U)
      (π : P ≃⋆ₐ[ℂ] A) (σ : R ≃⋆ₐ[ℂ] D),
    let p := fun (a : Q) (b : T) => ∀ ξ, ρ a (W ξ) = W (b ξ)
    (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
    Dense {ξ | ∃ x ∈ L, ξ = x (V Ω)} ∧ Set.centralizer (Set.centralizer ((D : Set T) ∪ A)) = L ∧
    Set.centralizer (Set.centralizer (A : Set T)) = A ∧ (∀ ξ, W (V ξ) = J ξ) ∧
    (∀ x : P, p (c x.1) (π x).1) ∧ (∀ x : R, p (u * c x.1 * star u) (σ x).1) ∧
    (∀ s : Set R, Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = R →
      Set.centralizer (Set.centralizer ((fun x => (σ x).1) '' s : Set T)) = D) ∧
    ∀ x ∈ L, ∀ ε : ℝ, 0 < ε → ∃ a : Q, (∀ n, a n ∈ P ∧ ‖a n‖ ≤ ‖x‖ + ε) ∧
      p a x ∧ p (star a) (star x)

private def Claim4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
  let O := E →L[ℂ] E
  ∀ (R : StarSubalgebra ℂ O) (F : ℕ → StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ R, ∀ y ∈ R, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set O))) = R →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ f ∈ R, IsStarProjection f ∧ ⟪f Ω, Ω⟫_ℂ = (t : ℂ)

section Helpers

variable {B U : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

private theorem compression_bound (W : B →ₗᵢ[ℂ] U) (a T : U →L[ℂ] U) (b : B →L[ℂ] B)
    (h : ∀ ξ, a (W ξ) = W (b ξ)) (hs : ∀ ξ, star a (W ξ) = W (star b ξ)) :
    let C := W.toContinuousLinearMap.adjoint.comp (T.comp W.toContinuousLinearMap)
    ‖C * b - b * C‖ ≤ ‖T * a - a * T‖ := by
  let I := W.toContinuousLinearMap
  let C := I.adjoint.comp (T.comp I)
  change ‖C * b - b * C‖ ≤ ‖T * a - a * T‖
  have hs' : (star a).comp I = I.comp (star b) := by
    ext ξ
    exact hs ξ
  have ha : I.adjoint.comp a = b.comp I.adjoint := by
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using congrArg adjoint hs'
  have he : C * b - b * C = I.adjoint.comp ((T * a - a * T).comp I) := by
    ext ξ
    have ha' (v : U) : I.adjoint (a v) = b (I.adjoint v) := DFunLike.congr_fun ha v
    change I.adjoint (T (W (b ξ))) - b (I.adjoint (T (W ξ))) =
      I.adjoint (T (a (W ξ)) - a (T (W ξ)))
    rw [map_sub, h ξ, ha']
  have hi : ‖I‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun ξ => by
    change ‖W ξ‖ ≤ 1 * ‖ξ‖
    rw [W.norm_map, one_mul]
  have hj : ‖I.adjoint‖ ≤ 1 := by rwa [adjoint.norm_map]
  rw [he]
  exact (opNorm_comp_le _ _).trans <| (mul_le_mul
    hj ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hi))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Helpers

theorem combine : Claim1 → Claim2 → Claim3 → Claim4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 E _ _ _ _ P R F Ω m δ S hΩ htr hcyc hP hRP hF hFm hR hirr hS hm hδ hcorner
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  let c : O → Q := fun x => ⟨fun _ => x, memℓp_infty ⟨‖x‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  have hc (x : O) (n : ℕ) : c x n = x := rfl
  let ω := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  obtain ⟨U, _, _, _, ρ, J, hcact, hlim, hnorm⟩ := h1 E ω c hc
  obtain ⟨u, hu, hfree⟩ := h2 E ω hω P R F Ω hΩ htr hcyc hP hRP hF hFm hR hirr
  have hRR : Set.centralizer (Set.centralizer (R : Set O)) = R := by
    rw [← hR, Set.centralizer_centralizer_centralizer]
  obtain ⟨B, _, _, _, L, D, A, V, W, π, σ, htr', hcyc', hL, hA, hWV, hπ, hσ, hnormal, hLP⟩ :=
    h3 E U ω hω ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hRR hu
  let act := fun (a : Q) (b : B →L[ℂ] B) => ∀ ξ, ρ a (W ξ) = W (b ξ)
  let conj := fun x : O => u * c x * star u
  have hconj (x : O) (n : ℕ) : conj x n = u n * x * star (u n) := rfl
  have hconjstar (x : O) : star (conj x) = conj (star x) := by
    apply Subtype.ext
    funext n
    change star (u n * x * star (u n)) = u n * star x * star (u n)
    simp [star_mul, mul_assoc]
  have hmul {a a' : Q} {b b' : B →L[ℂ] B} (h : act a b) (h' : act a' b') :
      act (a * a') (b * b') := by
    intro ξ
    change ρ (a * a') (W ξ) = W (b (b' ξ))
    rw [map_mul]
    change ρ a (ρ a' (W ξ)) = W (b (b' ξ))
    rw [h', h]
  have hmoment {a : Q} {b : B →L[ℂ] B} (h : act a b) :
      Tendsto (fun n => ⟪a n Ω, Ω⟫_ℂ) (ω : Filter ℕ) (nhds ⟪b (V Ω), V Ω⟫_ℂ) := by
    have ht := hlim a Ω Ω
    rwa [← hWV Ω, h, W.inner_map_map] at ht
  have hconjtrace {x : O} (hx : x ∈ R) (n : ℕ) :
      ⟪conj x n Ω, Ω⟫_ℂ = ⟪x Ω, Ω⟫_ℂ := by
    rw [hconj, htr _ (P.mul_mem (hRP (hu n).1) (hRP hx)) _
      (star_mem (hRP (hu n).1)), ← mul_assoc, (hu n).2.1, one_mul]
  have htrσ (x : R) : ⟪(σ x).1 (V Ω), V Ω⟫_ℂ = ⟪x.1 Ω, Ω⟫_ℂ :=
    tendsto_nhds_unique (hmoment (hσ x)) (tendsto_const_nhds.congr fun n => (hconjtrace x.2 n).symm)
  have htrπ (x : P) : ⟪(π x).1 (V Ω), V Ω⟫_ℂ = ⟪x.1 Ω, Ω⟫_ℂ :=
    tendsto_nhds_unique (hmoment (hπ x)) tendsto_const_nhds
  have hFR (j : ℕ) : F j ≤ R := by
    intro x hx
    change x ∈ (R : Set O)
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  let τ := D.subtype.comp σ.toStarAlgHom
  let F' := fun j => ((F j).comap R.subtype).map τ
  have hF' : Monotone F' := fun i j hij =>
    StarSubalgebra.map_mono (StarSubalgebra.comap_mono (hF hij))
  have hF'm (j : ℕ) : ∃ k, j ≤ k ∧ Nonempty (F' j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) := by
    obtain ⟨k, hjk, ⟨g⟩⟩ := hFm j
    let i : F j →⋆ₐ[ℂ] R := (F j).subtype.codRestrict R fun x => hFR j x.2
    let f : F j →⋆ₐ[ℂ] F' j := (τ.comp i).codRestrict _ fun x =>
      StarSubalgebra.mem_map.mpr ⟨i x, x.2, rfl⟩
    have hinj : Function.Injective f := by
      intro x y h
      have hxy : σ (i x) = σ (i y) := Subtype.ext (congrArg (fun v : F' j => (v : B →L[ℂ] B)) h)
      exact Subtype.ext (congrArg (fun v : R => (v : O)) (σ.injective hxy))
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨x, hx, hy⟩ := StarSubalgebra.mem_map.mp y.2
      exact ⟨⟨x.1, hx⟩, Subtype.ext hy⟩
    exact ⟨k, hjk, ⟨(StarAlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans g⟩⟩
  have hD : Set.centralizer (Set.centralizer (⋃ j, (F' j : Set (B →L[ℂ] B)))) = D := by
    let X : Set R := ⋃ j, ((F j).comap R.subtype : Set R)
    have hX : Subtype.val '' X = ⋃ j, (F j : Set O) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      · intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨x, hFR j hj⟩, Set.mem_iUnion.mpr ⟨j, hj⟩, rfl⟩
    have hY : (fun x => (σ x).1) '' X = ⋃ j, (F' j : Set (B →L[ℂ] B)) := by
      simp only [X, F', StarSubalgebra.coe_map, Set.image_iUnion]
      rfl
    rw [← hY]
    exact hnormal X (by rwa [hX])
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let r : ℝ := 1 / (2 * (m : ℝ))
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨f, hfR, hf, hftr⟩ := h4 E R F Ω hΩ
    (fun x hx y hy => htr x (hRP hx) y (hRP hy)) hF hFm hR r hrpos.le hrle
  let fR : R := ⟨f, hfR⟩
  let e : B →L[ℂ] B := (σ fR).1
  have hfRproj : IsStarProjection fR := ⟨Subtype.ext hf.isIdempotentElem, Subtype.ext hf.isSelfAdjoint.star_eq⟩
  have he : IsStarProjection e := hfRproj.map τ
  have hetr : ⟪e (V Ω), V Ω⟫_ℂ = 1 / ((2 * m : ℕ) : ℂ) := by
    rw [show e = (σ fR).1 from rfl, htrσ, show fR.1 = f from rfl, hftr]
    simp [r, Nat.cast_mul]
  have hfe : act (conj f) e := hσ fR
  have hfe' : act (star (conj f)) (star e) := by
    rw [hconjstar]
    have hs : (σ (star fR)).1 = star e := congrArg Subtype.val (map_star σ fR)
    rw [← hs]
    exact hσ (star fR)
  let T := ρ (c S)
  let G := W.toContinuousLinearMap.adjoint.comp (T.comp W.toContinuousLinearMap)
  refine ⟨B, ‹_›, ‹_›, ‹_›, L, D, A, F', G, e, V, π.toStarAlgHom,
    htr', hcyc', hL, hF', hF'm, hD, hA, ?_, ?_, (σ fR).2, he, hetr, ?_, ?_, ?_⟩
  · intro l hne hchain hcenter
    let letter : Bool × O → Q := fun a => if a.1 then conj a.2 else c a.2
    let Good := fun b : Bool × O =>
      (b.1 = true → b.2 ∈ R) ∧ (b.1 = false → b.2 ∈ P) ∧ ⟪b.2 Ω, Ω⟫_ℂ = 0
    let Related := fun (a : Bool × (B →L[ℂ] B)) (b : Bool × O) => a.1 = b.1 ∧ act (letter b) a.2
    have hLift : ∀ a ∈ l, ∃ b, Good b ∧ Related a b := by
      rintro ⟨a, x⟩ hx
      obtain ⟨hDx, hAx, hzero⟩ := hcenter (a, x) hx
      cases a with
      | false =>
        let p := π.symm ⟨x, hAx rfl⟩
        have hp : (π p).1 = x := congrArg Subtype.val (π.apply_symm_apply ⟨x, hAx rfl⟩)
        refine ⟨(false, p.1), ⟨by simp, fun _ => p.2, ?_⟩, rfl, ?_⟩
        · simpa only [← htrπ p, hp] using hzero
        · simpa only [letter, Bool.false_eq_true, if_false, hp] using hπ p
      | true =>
        let p := σ.symm ⟨x, hDx rfl⟩
        have hp : (σ p).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hDx rfl⟩)
        refine ⟨(true, p.1), ⟨fun _ => p.2, by simp, ?_⟩, rfl, ?_⟩
        · simpa only [← htrσ p, hp] using hzero
        · simpa only [letter, if_true, hp] using hσ p
    have hex : ∃ k : List (Bool × O), (∀ b ∈ k, Good b) ∧ List.Forall₂ Related l k := by
      clear hne hchain hcenter
      induction l with
      | nil => exact ⟨[], by simp, .nil⟩
      | cons a l ih =>
        obtain ⟨b, hb, hab⟩ := hLift a (by simp)
        obtain ⟨k, hk, hlk⟩ := ih (fun d hd => hLift d (List.mem_cons_of_mem a hd))
        exact ⟨b :: k, List.forall_mem_cons.mpr ⟨hb, hk⟩, .cons hab hlk⟩
    obtain ⟨k, hk, hlk⟩ := hex
    have htags : ∀ {l k}, List.Forall₂ Related l k → l.map Prod.fst = k.map Prod.fst := by
      intro l k hlk
      induction hlk with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
    have htags' := htags hlk
    have hkchain : k.IsChain (fun a b => a.1 ≠ b.1) :=
      (List.isChain_map Prod.fst).mp (htags' ▸ (List.isChain_map Prod.fst).mpr hchain)
    have hkne : k ≠ [] := by
      intro hz
      apply hne
      cases l with
      | nil => rfl
      | cons a l => simp [hz] at htags'
    let word := fun k : List (Bool × O) => k.foldr (fun b a => letter b * a) (c 1)
    have hword : ∀ {l k}, List.Forall₂ Related l k → act (word k) (l.map Prod.snd).prod := by
      intro l k hlk
      induction hlk with
      | nil =>
        have hπone := hπ (1 : P)
        rw [map_one] at hπone
        exact hπone
      | cons h _ ih =>
        exact hmul h.2 ih
    have heval (k : List (Bool × O)) (n : ℕ) :
        word k n = (k.map fun a => if a.1 then u n * a.2 * star (u n) else a.2).prod := by
      induction k with
      | nil => rfl
      | cons a k ih =>
        change letter a n * word k n = _
        rw [List.map_cons, List.prod_cons, ih]
        by_cases ha : a.1 = true
        · rw [if_pos ha]
          simp only [letter, if_pos ha, hconj]
        · rw [if_neg ha]
          simp only [letter, if_neg ha, hc]
    exact tendsto_nhds_unique ((hmoment (hword hlk)).congr fun n => by rw [heval])
      (hfree k hkne hkchain hk)
  · intro x hx
    let y : R := σ.symm ⟨x, hx⟩
    have hy : (σ y).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)
    have hy' : (σ (star y)).1 = star x := by rw [map_star]; exact congrArg star hy
    have h₁ : act (conj y.1) x := hy ▸ hσ y
    have h₂ : act (star (conj y.1)) (star x) := by rw [hconjstar, ← hy']; exact hσ (star y)
    have hh : T * ρ (conj y.1) - ρ (conj y.1) * T = 0 := by
      have hz : c S * conj y.1 - conj y.1 * c S = 0 := by
        apply Subtype.ext
        funext n
        change S * conj y.1 n - conj y.1 n * S = 0
        apply sub_eq_zero.mpr (hS _ _)
        rw [hconj]
        exact R.mul_mem (R.mul_mem (hu n).1 y.2) (show star (u n) ∈ R from star_mem (hu n).1)
      simpa only [T, map_sub, map_mul, map_zero] using congrArg ρ hz
    have hle := compression_bound W (ρ (conj y.1)) T x h₁ (by simpa only [act, map_star] using h₂)
    rw [hh, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro x hx hex hxe
    have htrace := hmoment hfe
    rw [hetr] at htrace
    have htvalue : (1 / ((2 * m : ℕ) : ℂ)).re = 1 / (2 * (m : ℝ)) := by
      push_cast
      rw [one_div, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    have htgap : (1 / ((2 * m : ℕ) : ℂ)).re < 1 / (m : ℝ) := by
      rw [htvalue]
      exact one_div_lt_one_div_of_lt hmpos (by linarith)
    have hsmall : ∀ᶠ n in (ω : Filter ℕ), (⟪conj f n Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) :=
      (((Complex.continuous_re.tendsto _).comp htrace).eventually (gt_mem_nhds htgap)).mono
        fun _ h => h.le
    apply le_of_forall_pos_le_add
    intro ε hε
    let ε' := ε / (δ + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨a, ha, hax, hax'⟩ := hLP x hx ε' hε'
    let b := conj f * a * conj f
    have hb : act b x := by
      have hh := hmul (hmul hfe hax) hfe
      rw [hex, hxe] at hh
      exact hh
    have hb' : act (star b) (star x) := by
      have hh := hmul hfe' (hmul hax' hfe')
      have hh' := congrArg star (show e * x * e = x by rw [hex, hxe])
      rw [star_mul, star_mul] at hh'
      have hbs : star b = star (conj f) * (star a * star (conj f)) := by
        apply Subtype.ext
        funext n
        change star (conj f n * a n * conj f n) = star (conj f n) * (star (a n) * star (conj f n))
        rw [star_mul, star_mul]
      rw [hbs]
      rwa [hh'] at hh
    have hbound : ‖T * ρ b - ρ b * T‖ ≤ δ * (‖x‖ + ε') := by
      have hbnd : 0 ≤ δ * (‖x‖ + ε') := mul_nonneg hδ (by positivity)
      have hn := hnorm (c S * b - b * c S) _ hbnd
      have hcoord : ∀ᶠ n in (ω : Filter ℕ), ‖(c S * b - b * c S) n‖ ≤ δ * (‖x‖ + ε') := by
        filter_upwards [hsmall] with n hn
        let p := conj f n
        change ‖S * (p * a n * p) - (p * a n * p) * S‖ ≤ δ * (‖x‖ + ε')
        have hpR : p ∈ R := R.mul_mem (R.mul_mem (hu n).1 hfR) (show star (u n) ∈ R from star_mem (hu n).1)
        have hp : IsStarProjection p := by
          change IsStarProjection (u n * f * star (u n))
          refine ⟨?_, ?_⟩
          · change (u n * f * star (u n)) * (u n * f * star (u n)) = _
            have hh : f * f = f := hf.isIdempotentElem
            calc
              _ = u n * (f * ((star (u n) * u n) * f)) * star (u n) := by noncomm_ring
              _ = _ := by rw [(hu n).2.1, one_mul, hh]
          · change star (u n * f * star (u n)) = _
            simp [star_mul, hf.isSelfAdjoint.star_eq, mul_assoc]
        have hp2 : p * p = p := hp.isIdempotentElem
        have hpn : ‖p‖ ≤ 1 := by
          have hh := CStarRing.norm_star_mul_self (x := p)
          rw [hp.isSelfAdjoint.star_eq, hp2] at hh
          nlinarith [norm_nonneg p]
        have hmem : p * a n * p ∈ P := P.mul_mem (P.mul_mem (hRP hpR) (ha n).1) (hRP hpR)
        have hnorm' : ‖p * a n * p‖ ≤ ‖a n‖ := by
          calc
            _ ≤ ‖p * a n‖ * ‖p‖ := norm_mul_le _ _
            _ ≤ ‖p‖ * ‖a n‖ := (mul_le_of_le_one_right (norm_nonneg _) hpn).trans (norm_mul_le _ _)
            _ ≤ ‖a n‖ := mul_le_of_le_one_left (norm_nonneg _) hpn
        refine (hcorner p hpR hp hn _ hmem ?_ ?_).trans
          (mul_le_mul_of_nonneg_left (hnorm'.trans (ha n).2) hδ)
        · rw [← mul_assoc, ← mul_assoc, hp2]
        · rw [mul_assoc (p * a n), hp2]
      simpa only [T, map_mul, map_sub] using hn hcoord
    have hεbound : δ * ε' ≤ ε := by
      dsimp [ε']
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < δ + 1)]
      nlinarith
    exact (compression_bound W (ρ b) T x hb (by simpa only [act, map_star] using hb')).trans
      (hbound.trans (by linarith))
  · intro x ξ
    apply W.injective
    change W ((π x).1 (V ξ)) = W (V (x.1 ξ))
    rw [← hπ x, hWV, hcact, hWV]
  · intro ξ η
    change ⟪W.toContinuousLinearMap.adjoint (T (W (V ξ))), V η⟫_ℂ = _
    rw [adjoint_inner_left]
    change ⟪T (W (V ξ)), W (V η)⟫_ℂ = _
    rw [hWV, hWV, hcact, J.inner_map_map]

end

end FreeTransfer

section
noncomputable section
open Filter Topology UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ω : Ultrafilter ℕ)

theorem UHlim (f : ℕ → ℂ) (C : ℝ) (hC : ∀ i, ‖f i‖ ≤ C) : Tendsto f ω (𝓝 (limUnder ω.1 f)) :=
  tendsto_nhds_limUnder (((isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (ω.map f)
    (tendsto_principal.2 (.of_forall fun i => by simpa using hC i))).imp fun _ h => h.2)

variable (E) in
def UPH (_ : Ultrafilter ℕ) := lp (fun _ : ℕ => E) ⊤

instance : AddCommGroup (UPH E ω) := inferInstanceAs (AddCommGroup (lp _ ⊤))
instance : Module ℂ (UPH E ω) := inferInstanceAs (Module ℂ (lp _ ⊤))

theorem UHinner (x y : UPH E ω) :
    Tendsto (fun i => inner ℂ (x.1 i) (y.1 i)) ω
      (𝓝 (limUnder ω.1 fun i => inner ℂ (x.1 i) (y.1 i))) :=
  UHlim ω _ _ fun i => (norm_inner_le_norm _ _).trans (mul_le_mul
    (lp.norm_apply_le_norm (by simp) x i) (lp.norm_apply_le_norm (by simp) y i)
    (norm_nonneg _) (norm_nonneg _))

def UHcore : PreInnerProductSpace.Core ℂ (UPH E ω) where
  inner x y := limUnder ω.1 fun i => inner ℂ (x.1 i) (y.1 i)
  conj_inner_symm x y := tendsto_nhds_unique ((UHinner ω y x).star.congr
    fun i => inner_conj_symm (x.1 i) (y.1 i)) (UHinner ω x y)
  re_inner_nonneg x := ge_of_tendsto' ((RCLike.continuous_re.tendsto _).comp (UHinner ω x x))
    fun _ => inner_self_nonneg
  add_left x y z := tendsto_nhds_unique (UHinner ω _ z)
    (((UHinner ω x z).add (UHinner ω y z)).congr fun i => (inner_add_left _ _ _).symm)
  smul_left x y r := tendsto_nhds_unique (UHinner ω _ y)
    (((UHinner ω x y).const_mul _).congr fun i => (inner_smul_left _ _ _).symm)

instance : SeminormedAddCommGroup (UPH E ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := UHcore ω)

instance : InnerProductSpace ℂ (UPH E ω) := .ofCore (UHcore ω)

theorem UHnorm (x : UPH E ω) : Tendsto (fun i => ‖x.1 i‖) ω (𝓝 ‖x‖) :=
  ((RCLike.continuous_re.tendsto _).comp (UHinner ω x x)).sqrt.congr
    fun _ => (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm

variable (E) in
abbrev UHU := Completion (UPH E ω)

def UHcP : E →ₗᵢ[ℂ] UPH E ω where
  toFun x := ⟨fun _ => x, memℓp_infty ⟨‖x‖, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := tendsto_nhds_unique (UHnorm ω _) tendsto_const_nhds

theorem UHext {A B : UHU E ω →L[ℂ] UHU E ω} (h : ∀ x : UPH E ω, A x = B x) : A = B :=
  DFunLike.ext' (Completion.ext A.continuous B.continuous h)

variable (T : lp (fun _ : ℕ => E →L[ℂ] E) ⊤)

def UHmapL : UPH E ω →ₗ[ℂ] UPH E ω where
  toFun x := ⟨fun i => T i (x.1 i), memℓp_infty ⟨_, by
    rintro _ ⟨i, rfl⟩
    exact (T i).le_of_opNorm_le_of_le (lp.norm_apply_le_norm (by simp) T i)
      (lp.norm_apply_le_norm (by simp) x i)⟩⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (T i) _ _)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (T i) _ _)

theorem UHbound (C : ℝ) (hT : ∀ᶠ i in ω, ‖T i‖ ≤ C) (x) : ‖UHmapL ω T x‖ ≤ C * ‖x‖ :=
  le_of_tendsto_of_tendsto (UHnorm ω _) ((UHnorm ω x).const_mul C)
    (hT.mono fun i hi => (T i).le_of_opNorm_le hi _)

def UHmap : UHU E ω →L[ℂ] UHU E ω :=
  ((UHmapL ω T).mkContinuous _ (UHbound ω T _ (.of_forall (lp.norm_apply_le_norm (by simp) T)))).completion

theorem UHcoe (x : UPH E ω) : UHmap ω T x = (UHmapL ω T x : UHU E ω) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem UHnorm_le (C : ℝ) (hC : 0 ≤ C) (hT : ∀ᶠ i in ω, ‖T i‖ ≤ C) : ‖UHmap ω T‖ ≤ C :=
  (UHmap ω T).opNorm_le_bound hC fun x =>
    Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun x => by
      simpa only [UHcoe, Completion.norm_coe] using UHbound ω T C hT x

theorem UHP1 (a : E →L[ℂ] E) (h : ∀ n, T n = a) (x : E) :
    UHmap ω T (UHcP ω x) = ↑(UHcP ω (a x)) := by
  rw [UHcoe]
  congr 1
  exact Subtype.ext (funext fun n => DFunLike.congr_fun (h n) x)

theorem UHP2 (ξ η : E) :
    Tendsto (fun n => inner ℂ (T n ξ) η) ω (𝓝 (inner ℂ (UHmap ω T (UHcP ω ξ)) ↑(UHcP ω η))) := by
  rw [UHcoe, Completion.inner_coe]
  exact UHinner ω (UHmapL ω T (UHcP ω ξ)) (UHcP ω η)

def UHrep : lp (fun _ : ℕ => E →L[ℂ] E) ⊤ →⋆ₙₐ[ℂ] (UHU E ω →L[ℂ] UHU E ω) where
  toFun := UHmap ω
  map_smul' c T := UHext ω fun x => by
    simp only [UHcoe, smul_apply, ← Completion.coe_smul]
    rfl
  map_zero' := UHext ω (UHcoe ω 0)
  map_add' T U := UHext ω fun x => by
    simp only [UHcoe, add_apply, ← Completion.coe_add]
    rfl
  map_mul' T U := UHext ω fun x => by
    simp only [UHcoe, mul_apply_eq_comp]
    rfl
  map_star' T := (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y =>
    Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by
      simp only [UHcoe, Completion.inner_coe]
      exact congrArg (limUnder ω.1) (funext fun i => (T i).adjoint_inner_left (y.1 i) (x.1 i))

theorem FreeTransfer.step1 : FreeTransfer.Claim1 := by
  intro E _ _ _ ω _ _ c hc
  exact ⟨_, inferInstance, inferInstance, inferInstance, UHrep ω, Completion.toComplₗᵢ.comp (UHcP ω),
    fun a => UHP1 ω _ a (hc a), UHP2 ω, UHnorm_le ω⟩

end

end

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

open scoped InnerProductSpace
open Filter Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def tr (Ω : E) : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun x := ⟪Ω, x Ω⟫_ℂ
  map_add' x y := by simp
  map_smul' c x := by simp

private structure Tc (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop where
  one : ‖Ω‖ = 1
  com : ∀ x ∈ P, ∀ y ∈ P, tr Ω (x * y) = tr Ω (y * x)

variable {P : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma tr_star_mul (x y : E →L[ℂ] E) : tr Ω (star x * y) = ⟪x Ω, y Ω⟫_ℂ := by
  change ⟪Ω, (star x) (y Ω)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma tr_nsq (x : E →L[ℂ] E) : tr Ω (star x * x) = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [tr_star_mul, inner_self_eq_norm_sq_to_K]; simp

private lemma tr_one (h : Tc P Ω) : tr Ω 1 = 1 := by
  have := tr_nsq (Ω := Ω) 1
  simpa [h.one] using this

private lemma nstar (h : Tc P Ω) {x : E →L[ℂ] E} (hx : x ∈ P) : ‖(star x) Ω‖ = ‖x Ω‖ := by
  have h1 := tr_nsq (Ω := Ω) x
  have h2 := tr_nsq (Ω := Ω) (star x)
  rw [star_star, h.com x hx _ (star_mem hx), h1] at h2
  have h3 : ‖x Ω‖ ^ 2 = ‖(star x) Ω‖ ^ 2 := by exact_mod_cast h2
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3).symm

private lemma tr_le (h : Tc P Ω) {x : E →L[ℂ] E} (hx : x ∈ P) (y : E →L[ℂ] E) :
    ‖tr Ω (x * y)‖ ≤ ‖x Ω‖ * ‖y Ω‖ := by
  have h1 := tr_star_mul (Ω := Ω) (star x) y
  rw [star_star] at h1
  rw [h1, ← nstar h hx]
  exact norm_inner_le_norm _ _

private lemma tr_le1 (h : Tc P Ω) (x : E →L[ℂ] E) : ‖tr Ω x‖ ≤ ‖x Ω‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) Ω (x Ω)
  rwa [h.one, one_mul] at h1

private lemma nml (x y : E →L[ℂ] E) : ‖(x * y) Ω‖ ≤ ‖x‖ * ‖y Ω‖ := x.le_opNorm (y Ω)

private lemma nmr (h : Tc P Ω) {x y : E →L[ℂ] E} (hx : x ∈ P) (hy : y ∈ P) :
    ‖(x * y) Ω‖ ≤ ‖x Ω‖ * ‖y‖ := by
  rw [← nstar h (mul_mem hx hy), star_mul, ← nstar h hx, mul_comm, ← norm_star y]
  exact nml _ _

private lemma nop (h : Tc P Ω) (x : E →L[ℂ] E) : ‖x Ω‖ ≤ ‖x‖ := by
  simpa [h.one] using x.le_opNorm Ω

private structure MU (P : StarSubalgebra ℂ (E →L[ℂ] E)) (k : ℕ)
    (e : Fin k × Fin k → (E →L[ℂ] E)) : Prop where
  mem : ∀ p, e p ∈ P
  mul : ∀ a b c d, e (a, b) * e (c, d) = if b = c then e (a, d) else 0
  st : ∀ a b, star (e (a, b)) = e (b, a)
  one : ∑ a, e (a, a) = 1
  pos : 0 < k

variable {k : ℕ} {e : Fin k × Fin k → (E →L[ℂ] E)}

private def Ex (e : Fin k × Fin k → (E →L[ℂ] E)) (x : E →L[ℂ] E) : E →L[ℂ] E :=
  (k : ℂ)⁻¹ • ∑ p, e p * x * e p.swap

private lemma swap_sum {M : Type*} [AddCommMonoid M] (f : Fin k × Fin k → M) :
    ∑ p : Fin k × Fin k, f p.swap = ∑ p, f p := (Equiv.prodComm (Fin k) (Fin k)).sum_comp f

private lemma Ex_eq' (x : E →L[ℂ] E) : Ex e x = (k : ℂ)⁻¹ • ∑ p : Fin k × Fin k, e p.swap * x * e p := by
  rw [Ex, ← swap_sum]; simp

private lemma Ex_add (x y : E →L[ℂ] E) : Ex e (x + y) = Ex e x + Ex e y := by
  simp [Ex, mul_add, add_mul, Finset.sum_add_distrib]

private lemma Ex_smul (c : ℂ) (x : E →L[ℂ] E) : Ex e (c • x) = c • Ex e x := by
  simp only [Ex, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm]

private def ExL (e : Fin k × Fin k → (E →L[ℂ] E)) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun := Ex e
  map_add' := Ex_add
  map_smul' := Ex_smul

private lemma Ex_sum {I : Type*} (s : Finset I) (f : I → (E →L[ℂ] E)) :
    Ex e (∑ i ∈ s, f i) = ∑ i ∈ s, Ex e (f i) := map_sum (ExL e) f s

private lemma st' (h : MU P k e) (p) : star (e p) = e p.swap := h.st p.1 p.2

private lemma Ex_star (h : MU P k e) (x : E →L[ℂ] E) : star (Ex e x) = Ex e (star x) := by
  simp only [Ex, star_smul, star_sum, star_mul, st' h, Prod.swap_swap, mul_assoc]
  congr 1
  simp

private lemma Ex_mem (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) : Ex e x ∈ P :=
  P.smul_mem (sum_mem fun p _ => mul_mem (mul_mem (h.mem p) hx) (h.mem _)) _

private lemma Ex_com1 (h : MU P k e) (p) (x : E →L[ℂ] E) : Ex e (e p * x) = Ex e (x * e p) := by
  obtain ⟨c, d⟩ := p
  simp only [Ex]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b, e (a, b) * (e (c, d) * x) * e (Prod.swap (a, b)) =
      if b = c then e (a, d) * x * e (c, a) else 0 := by
    intro b
    rw [← mul_assoc, h.mul]
    split_ifs with hb
    · subst hb; rfl
    · simp
  have h2 : ∀ b, e (a, b) * (x * e (c, d)) * e (Prod.swap (a, b)) =
      if d = b then e (a, d) * x * e (c, a) else 0 := by
    intro b
    rw [Prod.swap_prod_mk, mul_assoc, mul_assoc, h.mul]
    split_ifs with hb
    · subst hb; rw [mul_assoc]
    · simp
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun b _ => h2 b]
  simp

private lemma Ex_com (h : MU P k e) {z : E →L[ℂ] E} (hz : z ∈ Submodule.span ℂ (Set.range e))
    (x : E →L[ℂ] E) : Ex e (z * x) = Ex e (x * z) := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨p, rfl⟩ := hz; exact Ex_com1 h p x
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, mul_add, Ex_add, Ex_add, hy, hz]
  | smul c z _ hz => rw [smul_mul_assoc, mul_smul_comm, Ex_smul, Ex_smul, hz]

private lemma kne (h : MU P k e) : (k : ℂ) ≠ 0 := by
  have := h.pos; exact_mod_cast this.ne'

private lemma sum_sq (h : MU P k e) : ∑ p : Fin k × Fin k, e p * e p.swap = (k : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk, h.mul, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, h.one]
  exact (Nat.cast_smul_eq_nsmul ℂ k _).symm

private lemma sum_sq' (h : MU P k e) : ∑ p : Fin k × Fin k, e p.swap * e p = (k : ℂ) • 1 := by
  rw [← sum_sq h, ← swap_sum]; simp

private lemma tower {k' : ℕ} {f : Fin k' × Fin k' → (E →L[ℂ] E)} (h : MU P k e) (hf : MU P k' f)
    (hs : ∀ p, f p ∈ Submodule.span ℂ (Set.range e)) (x : E →L[ℂ] E) :
    Ex e (Ex f x) = Ex e x := by
  rw [show Ex f x = (k' : ℂ)⁻¹ • ∑ p, f p * x * f p.swap from rfl, Ex_smul, Ex_sum]
  have : ∀ p, Ex e (f p * x * f p.swap) = Ex e ((f p.swap * f p) * x) := fun p => by
    rw [← Ex_com h (hs _)]; simp only [mul_assoc]
  simp only [this]
  rw [← Ex_sum, ← Finset.sum_mul, sum_sq' hf, smul_mul_assoc, one_mul, Ex_smul, smul_smul,
    inv_mul_cancel₀ (kne hf), one_smul]

private lemma Ex_idem (h : MU P k e) (x : E →L[ℂ] E) : Ex e (Ex e x) = Ex e x :=
  tower h h (fun p => Submodule.subset_span ⟨p, rfl⟩) x

private lemma tr_Ex (hT : Tc P Ω) (h : MU P k e) {x y : E →L[ℂ] E} (hx : x ∈ P) (hy : y ∈ P) :
    tr Ω (Ex e x * y) = tr Ω (x * Ex e y) := by
  rw [Ex_eq' y, Ex]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, Finset.sum_mul, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, mul_assoc, hT.com _ (h.mem p) _ (mul_mem hx (mul_mem (h.mem _) hy))]
  simp only [mul_assoc]

private lemma Ex_nsq (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ((‖(Ex e x) Ω‖ ^ 2 : ℝ) : ℂ) = tr Ω (star x * Ex e x) := by
  rw [← tr_nsq, Ex_star h, tr_Ex hT h (star_mem hx) (Ex_mem h hx), Ex_idem h]

private lemma Ex_n2 (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ‖(Ex e x) Ω‖ ≤ ‖x Ω‖ := by
  have h1 := congrArg norm (Ex_nsq hT h hx)
  have h2 := tr_le hT (star_mem hx) (Ex e x)
  rw [← h1, nstar hT hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  by_contra h3
  push Not at h3
  have h4 : 0 < ‖(Ex e x) Ω‖ := (norm_nonneg _).trans_lt h3
  nlinarith

private lemma tr_Ex1 (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    tr Ω (Ex e x) = tr Ω x := by
  have h1 : Ex e 1 = 1 := by
    simp only [Ex, mul_one, sum_sq h]
    rw [smul_smul, inv_mul_cancel₀ (kne h), one_smul]
  have := tr_Ex hT h hx (one_mem P)
  rwa [h1, mul_one, mul_one] at this

private lemma tr_le_Ex (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ‖tr Ω x‖ ≤ ‖(Ex e x) Ω‖ := by
  rw [← tr_Ex1 hT h hx]; exact tr_le1 hT _

private lemma cs (hT : Tc P Ω) (X Y : Fin k × Fin k → (E →L[ℂ] E)) (hX : ∀ p, X p ∈ P) :
    ‖(k : ℂ)⁻¹ * ∑ p, tr Ω (X p * Y p)‖ ^ 2 ≤
      ((k : ℝ)⁻¹ * ∑ p, ‖X p Ω‖ ^ 2) * ((k : ℝ)⁻¹ * ∑ p, ‖Y p Ω‖ ^ 2) := by
  have h1 : ‖∑ p, tr Ω (X p * Y p)‖ ≤ ∑ p, ‖X p Ω‖ * ‖Y p Ω‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => tr_le hT (hX p) _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖X p Ω‖) (fun p => ‖Y p Ω‖)
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  calc _ ≤ ((k : ℝ)⁻¹) ^ 2 * (∑ p, ‖X p Ω‖ * ‖Y p Ω‖) ^ 2 := by gcongr
    _ ≤ ((k : ℝ)⁻¹) ^ 2 * ((∑ p, ‖X p Ω‖ ^ 2) * ∑ p, ‖Y p Ω‖ ^ 2) := by gcongr
    _ = _ := by ring

private lemma sum_e (hT : Tc P Ω) (h : MU P k e) : ∑ p, ‖(e p) Ω‖ ^ 2 = (k : ℝ) := by
  have h1 : ((∑ p, ‖(e p) Ω‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) := by
    push_cast
    have : ∀ p, ((‖(e p) Ω‖ : ℂ)) ^ 2 = tr Ω (e p.swap * e p) := fun p => by
      rw [← st' h, tr_nsq]; push_cast; rfl
    simp only [this]
    rw [← map_sum, sum_sq' h, map_smul, tr_one hT, smul_eq_mul, mul_one]
  exact_mod_cast h1

private lemma sum_sand (hT : Tc P Ω) (h : MU P k e) {A B : E →L[ℂ] E} (hB : B ∈ P)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) :
    (k : ℝ)⁻¹ * ∑ p, ‖(A * e p * B) Ω‖ ^ 2 ≤ 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  rw [inv_mul_le_iff₀ hk, mul_one, ← sum_e hT h]
  refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [mul_assoc]
  refine (nml _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA1).trans ?_)
  exact (nmr hT (h.mem p) hB).trans (mul_le_of_le_one_right (norm_nonneg _) hB1)

private def dq (Ω : E) (e : Fin k × Fin k → (E →L[ℂ] E)) (x : E →L[ℂ] E) : ℝ :=
  (k : ℝ)⁻¹ * ∑ p, ‖(Ex e (star x * e p * x)) Ω‖ ^ 2

private lemma dq_nonneg (x : E →L[ℂ] E) : 0 ≤ dq Ω e x := by unfold dq; positivity

private lemma crossT (hT : Tc P Ω) (h : MU P k e) {x A B C : E →L[ℂ] E} (hx : x ∈ P) (hA : A ∈ P)
    (hB : B ∈ P) (hC : C ∈ P) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (hC1 : ‖C‖ ≤ 1) :
    ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p, ∑ q, tr Ω (x * e q.swap * A * e p * (B * e q * C) * e p.swap))‖ ≤
      √√(dq Ω e (star x)) := by
  have m := h.mem
  have h1 : (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p, ∑ q, tr Ω (x * e q.swap * A * e p * (B * e q * C) * e p.swap)) =
      (k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, tr Ω (Ex e (C * e p.swap * x) * (A * e p * B)) := by
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Ex]
    simp only [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have a1 : x * e q.swap * A * e p * (B * e q * C) * e p.swap =
      (x * e q.swap * A * e p * B) * (e q * (C * e p.swap)) := by simp only [mul_assoc]
    rw [a1, hT.com _ (mul_mem (mul_mem (mul_mem (mul_mem hx (m _)) hA) (m _)) hB) _
      (mul_mem (m _) (mul_mem hC (m _)))]
    simp only [mul_assoc]
  have h2 := cs hT (fun p : Fin k × Fin k => Ex e (C * e p.swap * x)) (fun p => A * e p * B)
    (fun p => Ex_mem h (mul_mem (mul_mem hC (m _)) hx))
  rw [← h1] at h2
  have h3 := sum_sand hT h (A := A) hB hA1 hB1
  set U := (k : ℝ)⁻¹ * ∑ p : Fin k × Fin k, ‖(Ex e (C * e p.swap * x)) Ω‖ ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have h4 : (U : ℂ) = (k : ℂ)⁻¹ * ∑ q : Fin k × Fin k, tr Ω ((star C * e q * C) * Ex e (star (star x) * e q.swap * star x)) := by
    rw [hU]
    push_cast
    congr 1
    have b1 : ∀ p : Fin k × Fin k, ((‖(Ex e (C * e p.swap * x)) Ω‖ : ℂ)) ^ 2 =
        (k : ℂ)⁻¹ * ∑ q, tr Ω ((star C * e q * C) * (e p.swap * (x * e q.swap * star x) * e p)) := by
      intro p
      have := Ex_nsq hT h (mul_mem (mul_mem hC (m p.swap)) hx)
      push_cast at this
      rw [this, Ex]
      simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      rw [star_mul, star_mul, st' h, Prod.swap_swap]
      have a1 : star x * (e p * star C) * (e q * (C * e p.swap * x) * e q.swap) =
        (star x * e p) * (star C * e q * C * (e p.swap * x * e q.swap)) := by simp only [mul_assoc]
      rw [a1, hT.com _ (mul_mem (star_mem hx) (m _)) _
        (mul_mem (mul_mem (mul_mem (star_mem hC) (m _)) hC) (mul_mem (mul_mem (m _) hx) (m _)))]
      simp only [mul_assoc]
    simp only [b1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Ex_eq', star_star]
    simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
  have h5 := cs hT (fun q : Fin k × Fin k => star C * e q * C) (fun q => Ex e (star (star x) * e q.swap * star x))
    (fun q => mul_mem (mul_mem (star_mem hC) (m _)) hC)
  rw [← h4, Complex.norm_real, Real.norm_of_nonneg hU0] at h5
  have h6 := sum_sand hT h (A := star C) hC (by rwa [norm_star]) hC1
  have h7 : (k : ℝ)⁻¹ * ∑ q : Fin k × Fin k, ‖(Ex e (star (star x) * e q.swap * star x)) Ω‖ ^ 2 =
      dq Ω e (star x) := by
    rw [dq, swap_sum (fun q => ‖(Ex e (star (star x) * e q * star x)) Ω‖ ^ 2)]
  rw [h7] at h5
  have h8 : U ^ 2 ≤ dq Ω e (star x) := h5.trans (mul_le_of_le_one_left (dq_nonneg _) h6)
  refine Real.le_sqrt_of_sq_le ((h2.trans (mul_le_of_le_one_right hU0 h3)).trans ?_)
  exact Real.le_sqrt_of_sq_le h8

private def sg (u : E →L[ℂ] E) (s : Bool) : E →L[ℂ] E := if s then u else star u

private def ev (u : E →L[ℂ] E) : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | [] => 1
  | a :: l => sg u a.1 * a.2 * ev u l

private def dv (u A : E →L[ℂ] E) : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | [] => 0
  | a :: l => (if a.1 then A * u else -(star u * A)) * a.2 * ev u l + sg u a.1 * a.2 * dv u A l

private def Rr (e : Fin k × Fin k → (E →L[ℂ] E)) (u : E →L[ℂ] E) :
    (E →L[ℂ] E) → List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | _, [] => 0
  | Y, a :: l => (if a.1 then Ex e Y * u else -Ex e (Y * star u)) * a.2 * ev u l +
      Rr e u (Y * sg u a.1 * a.2) l

private def Gg (Ω : E) (e : Fin k × Fin k → (E →L[ℂ] E)) (u : E →L[ℂ] E) :
    (E →L[ℂ] E) → List (Bool × (E →L[ℂ] E)) → ℝ
  | _, [] => 0
  | Y, a :: l => ‖(Ex e (if a.1 then Y else Y * star u)) Ω‖ + Gg Ω e u (Y * sg u a.1 * a.2) l

private def Lt (P : StarSubalgebra ℂ (E →L[ℂ] E)) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  ∀ a ∈ l, a.2 ∈ P ∧ ‖a.2‖ ≤ 1

private structure Uc (P : StarSubalgebra ℂ (E →L[ℂ] E)) (u : E →L[ℂ] E) : Prop where
  mem : u ∈ P
  l : star u * u = 1
  r : u * star u = 1

private lemma Uc.nle {u : E →L[ℂ] E} (h : Uc P u) : ‖u‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := u)
  rw [h.l] at h1
  have h2 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg u]

private lemma sg_mem {u : E →L[ℂ] E} (h : Uc P u) (s) : sg u s ∈ P := by
  unfold sg; split_ifs
  exacts [h.mem, star_mem h.mem]

private lemma sg_le {u : E →L[ℂ] E} (h : Uc P u) (s) : ‖sg u s‖ ≤ 1 := by
  unfold sg; split_ifs
  exacts [h.nle, by rw [norm_star]; exact h.nle]

private lemma mul_le1 {x y : E →L[ℂ] E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

private lemma ev_mem {u : E →L[ℂ] E} (h : Uc P u) {l} (hl : Lt P l) : ev u l ∈ P := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    exact mul_mem (mul_mem (sg_mem h _) (hl a (by simp)).1) (ih fun b hb => hl b (by simp [hb]))

private lemma ev_le {u : E →L[ℂ] E} (h : Uc P u) {l} (hl : Lt P l) : ‖ev u l‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    exact mul_le1 (mul_le1 (sg_le h _) (hl a (by simp)).2) (ih fun b hb => hl b (by simp [hb]))

private lemma ev_append (u : E →L[ℂ] E) (l m) : ev u (l ++ m) = ev u l * ev u m := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp only [List.cons_append, ev, ih, mul_assoc]

private lemma ev_flip (u : E →L[ℂ] E) (l) :
    ev (star u) (l.map fun a => (!a.1, a.2)) = ev u l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ev, ih]
    congr 2
    cases a.1 <;> simp [sg]

private lemma sum_dv (h : MU P k e) (u Y : E →L[ℂ] E) (l) :
    ∑ q : Fin k × Fin k, e q.swap * Y * dv u (e q) l = (k : ℂ) • Rr e u Y l := by
  have hk := kne h
  have hE : ∀ Z, ∑ q : Fin k × Fin k, e q.swap * Z * e q = (k : ℂ) • Ex e Z := fun Z => by
    rw [Ex_eq', smul_smul, mul_inv_cancel₀ hk, one_smul]
  induction l generalizing Y with
  | nil => simp [dv, Rr]
  | cons a l ih =>
    simp only [dv, Rr, mul_add, Finset.sum_add_distrib, smul_add]
    congr 1
    · cases a.1
      · simp only [Bool.false_eq_true, if_false]
        have : ∀ q : Fin k × Fin k, e q.swap * Y * (-(star u * e q) * a.2 * ev u l) =
            -((e q.swap * (Y * star u) * e q) * (a.2 * ev u l)) := fun q => by
          simp only [neg_mul, mul_neg, mul_assoc]
        simp only [this]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hE]
        simp only [neg_mul, smul_mul_assoc, smul_neg, mul_assoc]
      · simp only [if_true]
        have : ∀ q : Fin k × Fin k, e q.swap * Y * (e q * u * a.2 * ev u l) =
            (e q.swap * Y * e q) * (u * a.2 * ev u l) := fun q => by
          simp only [mul_assoc]
        simp only [this]
        rw [← Finset.sum_mul, hE]
        simp only [smul_mul_assoc, mul_assoc]
    · rw [← ih]
      simp only [mul_assoc]

private lemma sum_dv1 (h : MU P k e) (u x : E →L[ℂ] E) (l) :
    ∑ q : Fin k × Fin k, e q.swap * dv u (e q) ((true, x) :: l) =
      (k : ℂ) • (ev u ((true, x) :: l) + Rr e u (u * x) l) := by
  have h1 : ∀ q : Fin k × Fin k, e q.swap * dv u (e q) ((true, x) :: l) =
      (e q.swap * e q) * (u * x * ev u l) + e q.swap * (u * x) * dv u (e q) l := fun q => by
    simp only [dv, sg, if_true, mul_add, mul_assoc]
  simp only [h1]
  rw [Finset.sum_add_distrib, sum_dv h, ← Finset.sum_mul, sum_sq' h, smul_add]
  simp [ev, sg]

private lemma Rr_bound (hT : Tc P Ω) (h : MU P k e) {u x V : E →L[ℂ] E} (hu : Uc P u) (hx : x ∈ P)
    (hx1 : ‖x‖ ≤ 1) (hV : V ∈ P) (hV1 : ‖V Ω‖ ≤ 1) {l} (hl : Lt P l) {Y : E →L[ℂ] E} (hY : Y ∈ P) :
    ‖tr Ω (x * Rr e u Y l * V)‖ ≤ Gg Ω e u Y l := by
  induction l generalizing Y with
  | nil => simp [Rr, Gg]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : Lt P l := fun b hb => hl b (by simp [hb])
    have key : ∀ Z ∈ P, ∀ w ∈ P, ‖w‖ ≤ 1 → ‖tr Ω (x * (Ex e Z * w) * V)‖ ≤ ‖(Ex e Z) Ω‖ := by
      intro Z hZ w hw hw1
      have a1 : x * (Ex e Z * w) * V = x * (Ex e Z * (w * V)) := by simp only [mul_assoc]
      rw [a1, hT.com _ hx _ (mul_mem (Ex_mem h hZ) (mul_mem hw hV)), mul_assoc]
      refine (tr_le hT (Ex_mem h hZ) _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      refine (nmr hT (mul_mem hw hV) hx).trans (mul_le_one₀ ?_ (norm_nonneg _) hx1)
      exact (nml _ _).trans (mul_le_one₀ hw1 (norm_nonneg _) hV1)
    have e1 := ev_mem hu hl'
    have e2 := ev_le hu hl'
    rw [Rr, Gg, mul_add, add_mul, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih hl' (mul_mem (mul_mem hY (sg_mem hu _)) ha.1)))
    cases a.1
    · simp only [Bool.false_eq_true, if_false]
      have a1 : x * (-Ex e (Y * star u) * a.2 * ev u l) * V =
          -(x * (Ex e (Y * star u) * (a.2 * ev u l)) * V) := by
        simp only [neg_mul, mul_neg, mul_assoc]
      rw [a1, map_neg, norm_neg]
      exact key _ (mul_mem hY (star_mem hu.mem)) _ (mul_mem ha.1 e1) (mul_le1 ha.2 e2)
    · simp only [if_true]
      have a1 : x * (Ex e Y * u * a.2 * ev u l) * V = x * (Ex e Y * (u * a.2 * ev u l)) * V := by
        simp only [mul_assoc]
      rw [a1]
      exact key _ hY _ (mul_mem (mul_mem hu.mem ha.1) e1) (mul_le1 (mul_le1 hu.nle ha.2) e2)

private lemma cross_bound (hT : Tc P Ω) (h : MU P k e) {u x A Z : E →L[ℂ] E} (hu : Uc P u) (hx : x ∈ P)
    (hA : A ∈ P) (hA1 : ‖A‖ ≤ 1) (hZ : Z ∈ P) (hZ1 : ‖Z‖ ≤ 1) {l} (hl : Lt P l) :
    ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
      tr Ω (x * e q.swap * A * e p * star (Z * dv u (star (e q)) l) * e p.swap))‖ ≤
      l.length * √√(dq Ω e (star x)) := by
  induction l generalizing Z with
  | nil => simp [dv]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : Lt P l := fun b hb => hl b (by simp [hb])
    have e1 := ev_mem hu hl'
    have e2 := ev_le hu hl'
    have i2 := ih (mul_mem (mul_mem hZ (sg_mem hu a.1)) ha.1)
      (mul_le1 (mul_le1 hZ1 (sg_le hu a.1)) ha.2) hl'
    have i1 : ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        tr Ω (x * e q.swap * A * e p *
          star (Z * ((if a.1 then star (e q) * u else -(star u * star (e q))) * a.2 * ev u l)) *
            e p.swap))‖ ≤ √√(dq Ω e (star x)) := by
      cases a.1
      · simp only [Bool.false_eq_true, if_false]
        have t := crossT hT h hx hA (B := star (a.2 * ev u l)) (C := star (Z * star u))
          (star_mem (mul_mem ha.1 e1)) (star_mem (mul_mem hZ (star_mem hu.mem))) hA1
          (by rw [norm_star]; exact mul_le1 ha.2 e2)
          (by rw [norm_star]; exact mul_le1 hZ1 (by rw [norm_star]; exact hu.nle))
        have a1 : ∀ q, star (Z * (-(star u * star (e q)) * a.2 * ev u l)) =
            -(star (a.2 * ev u l) * e q * star (Z * star u)) := fun q => by
          simp only [neg_mul, mul_neg, star_neg, star_mul, star_star, mul_assoc]
        simp only [a1]
        simp only [mul_neg, neg_mul, map_neg, Finset.sum_neg_distrib, norm_neg]
        exact t
      · simp only [if_true]
        have t := crossT hT h hx hA (B := star (u * a.2 * ev u l)) (C := star Z)
          (star_mem (mul_mem (mul_mem hu.mem ha.1) e1)) (star_mem hZ) hA1
          (by rw [norm_star]; exact mul_le1 (mul_le1 hu.nle ha.2) e2) (by rwa [norm_star])
        have a1 : ∀ q, star (Z * (star (e q) * u * a.2 * ev u l)) =
            star (u * a.2 * ev u l) * e q * star Z := fun q => by
          simp only [star_mul, star_star, mul_assoc]
        simp only [a1]
        exact t
    have a2 : ∀ q, Z * dv u (star (e q)) (a :: l) =
        Z * ((if a.1 then star (e q) * u else -(star u * star (e q))) * a.2 * ev u l) +
          Z * sg u a.1 * a.2 * dv u (star (e q)) l := fun q => by
      simp only [dv, mul_add, mul_assoc]
    simp only [a2, star_add, mul_add, add_mul, map_add, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans (le_of_eq ?_))
    push_cast [List.length_cons]; ring

private abbrev UG (k : ℕ) := Matrix.unitaryGroup (Fin k) ℂ

private lemma un_compact (k : ℕ) : CompactSpace (UG k) := by
  have h1 : IsCompact ((Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Metric.closedBall (0 : ℂ) 1) : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h2 : IsClosed ({U | star U * U = 1} ∩ {U | U * star U = 1} : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have h3 : ((Matrix.unitaryGroup (Fin k) ℂ : Submonoid _) : Set (Matrix (Fin k) (Fin k) ℂ)) =
      {U | star U * U = 1} ∩ {U | U * star U = 1} := by
    ext U; exact Unitary.mem_iff
  refine isCompact_iff_compactSpace.mp (h1.of_isClosed_subset (h3 ▸ h2) ?_)
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

private instance un_sc (k : ℕ) : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
private instance un_sc2 (k : ℕ) : SecondCountableTopology (UG k) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private instance un_c (k : ℕ) : CompactSpace (UG k) := un_compact k
private instance un_m (k : ℕ) : MeasurableSpace (UG k) := borel _
private instance un_b (k : ℕ) : BorelSpace (UG k) := ⟨rfl⟩

open MeasureTheory

private def mu (k : ℕ) : Measure (UG k) := Measure.haarMeasure ⊤
private instance mu_p (k : ℕ) : IsProbabilityMeasure (mu k) :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (UG k)))⟩
private instance mu_l (k : ℕ) : (mu k).IsMulLeftInvariant :=
  inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure ⊤))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma itg {f : UG k → F} (hf : Continuous f) : Integrable f (mu k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma int_inv {f : UG k → ℝ} (hf : Continuous f) :
    ∫ u, f u⁻¹ ∂(mu k) = ∫ u, f u ∂(mu k) := by
  have h1 : ∀ v : UG k, ∫ u, f (u⁻¹ * v) ∂(mu k) = ∫ u, f u⁻¹ ∂(mu k) := fun v => by
    rw [← integral_mul_left_eq_self (fun u => f (u⁻¹ * v)) v]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp
  have h2 : ∀ u : UG k, ∫ v, f (u⁻¹ * v) ∂(mu k) = ∫ u, f u ∂(mu k) := fun u =>
    integral_mul_left_eq_self f u⁻¹
  have h3 : ∫ v, ∫ u, f (u⁻¹ * v) ∂(mu k) ∂(mu k) = ∫ u, ∫ v, f (u⁻¹ * v) ∂(mu k) ∂(mu k) := by
    refine integral_integral_swap ?_
    have hc : Continuous (Function.uncurry fun (v u : UG k) => f (u⁻¹ * v)) :=
      hf.comp (continuous_snd.inv.mul continuous_fst)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa [h1, h2] using h3

section Real
variable (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))

private lemma io_cont : Continuous fun u : UG k => ι (u : Matrix (Fin k) (Fin k) ℂ) :=
  (LinearMap.continuous_of_finiteDimensional ι.toAlgHom.toLinearMap).comp continuous_subtype_val

private lemma ev_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) (l) :
    Continuous fun x => ev (g x) l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [ev]
    refine (Continuous.mul ?_ continuous_const).mul ih
    unfold sg; split_ifs
    exacts [hg, hg.star]

private lemma dv_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g)
    (A : E →L[ℂ] E) (l) : Continuous fun x => dv (g x) A l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [dv]
    refine ((Continuous.mul ?_ continuous_const).mul (ev_cont hg l)).add
      ((Continuous.mul ?_ continuous_const).mul ih)
    · split_ifs
      exacts [continuous_const.mul hg, (hg.star.mul continuous_const).neg]
    · unfold sg; split_ifs
      exacts [hg, hg.star]

private lemma dv_add (u A B : E →L[ℂ] E) (l) : dv u (A + B) l = dv u A l + dv u B l := by
  induction l with
  | nil => simp [dv]
  | cons a l ih =>
    simp only [dv, ih]
    cases a.1 <;> simp only [if_true, Bool.false_eq_true, if_false] <;> noncomm_ring

private lemma dv_smul (c : ℂ) (u A : E →L[ℂ] E) (l) : dv u (c • A) l = c • dv u A l := by
  induction l with
  | nil => simp [dv]
  | cons a l ih =>
    simp only [dv, ih, smul_add]
    cases a.1 <;> simp [smul_mul_assoc, mul_smul_comm]

private lemma ev_deriv {g : ℝ → (E →L[ℂ] E)} {A : E →L[ℂ] E} (hA : star A = -A) {t : ℝ}
    (hg : HasDerivAt g (A * g t) t) (l) :
    HasDerivAt (fun t => ev (g t) l) (dv (g t) A l) t := by
  have hs : HasDerivAt (fun t => star (g t)) (-(star (g t) * A)) t := by
    have := hg.star
    rwa [star_mul, hA, mul_neg] at this
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    simp only [ev, dv]
    refine HasDerivAt.mul (HasDerivAt.mul_const ?_ _) ih
    unfold sg
    cases a.1
    · simpa using hs
    · simpa using hg

private def Df (Ω : E) (X Y Z : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) (u A : E →L[ℂ] E) : ℂ :=
  tr Ω (X * dv u A l * Y * star (ev u l) * Z) - tr Ω (X * ev u l * Y * star (dv u (star A) l) * Z)

private lemma Df_add (X Y Z : E →L[ℂ] E) (l u A B) :
    Df Ω X Y Z l u (A + B) = Df Ω X Y Z l u A + Df Ω X Y Z l u B := by
  simp only [Df, star_add, dv_add, mul_add, add_mul, map_add]; ring

private lemma Df_smul (X Y Z : E →L[ℂ] E) (l u A) (c : ℂ) :
    Df Ω X Y Z l u (c • A) = c * Df Ω X Y Z l u A := by
  simp only [Df, star_smul, dv_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp; ring

private lemma trc : Continuous (tr Ω : (E →L[ℂ] E) → ℂ) := by
  change Continuous fun x : E →L[ℂ] E => ⟪Ω, x Ω⟫_ℂ
  fun_prop

private lemma Df_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g)
    (X' Y Z : E →L[ℂ] E) (l A) : Continuous fun x => Df Ω X' Y Z l (g x) A := by
  unfold Df
  have a := ev_cont hg l
  have b := dv_cont hg A l
  have c := dv_cont hg (star A) l
  exact (trc.comp ((((continuous_const.mul b).mul continuous_const).mul a.star).mul continuous_const)).sub
    (trc.comp ((((continuous_const.mul a).mul continuous_const).mul c.star).mul continuous_const))

private lemma sd_proj (X Y Z : E →L[ℂ] E) (l) {q : Matrix (Fin k) (Fin k) ℂ} (hq : q * q = q)
    (hqs : star q = q) : ∫ u : UG k, Df Ω X Y Z l (ι u) (ι q) ∂(mu k) = 0 := by
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : ∀ t, c t * star (c t) = 1 := fun t => by
    have : ‖c t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp
  have hg : ∀ t, (1 + (c t - 1) • q) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    intro t
    have e1 : star (1 + (c t - 1) • q) = 1 + (star (c t) - 1) • q := by simp [hqs]
    have e2 : ∀ a b : ℂ, a * b = 1 →
        (1 + (a - 1) • q) * (1 + (b - 1) • q) = 1 := fun a b hab => by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, hq, add_assoc,
        ← add_smul, ← add_smul]
      rw [show (a - 1 + (b - 1 + (a - 1) * (b - 1))) = 0 by linear_combination hab]; simp
    rw [Unitary.mem_iff, e1]
    exact ⟨e2 _ _ (by rw [mul_comm]; exact hc t), e2 _ _ (hc t)⟩
  let g : ℝ → UG k := fun t => ⟨_, hg t⟩
  have hgd : ∀ (u : UG k) t, HasDerivAt (fun t => ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ))
      ((Complex.I • ι q) * ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) t := by
    intro u t
    have d1 : HasDerivAt c (c t * Complex.I) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _
      simpa using h0.cexp
    have d2 : HasDerivAt (fun t => (1 + (c t - 1) • ι q) * ι u) (((c t * Complex.I) • ι q) * ι u) t :=
      (((d1.sub_const 1).smul_const (ι q)).const_add 1).mul_const _
    have e1 : ∀ t, ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ) = (1 + (c t - 1) • ι q) * ι u := fun t => by
      change ι ((1 + (c t - 1) • q) * u) = _
      simp
    simp only [e1]
    convert d2 using 1
    rw [← mul_assoc]
    congr 1
    rw [smul_mul_assoc, mul_add, mul_one, mul_smul_comm, ← map_mul, hq]
    module
  have hA : star (Complex.I • ι q) = -(Complex.I • ι q) := by
    rw [star_smul, ← map_star, hqs]; simp
  let f : UG k → ℂ := fun u => tr Ω (X * ev (ι u) l * Y * star (ev (ι u) l) * Z)
  have hfc : Continuous f := by
    have a := ev_cont (io_cont ι) l
    exact trc.comp ((((continuous_const.mul a).mul continuous_const).mul a.star).mul continuous_const)
  let D : UG k → ℂ := fun u => Df Ω X Y Z l (ι u) (Complex.I • ι q)
  have hDc : Continuous D := Df_cont (io_cont ι) _ _ _ _ _
  have hfd : ∀ (u : UG k) t, HasDerivAt (fun t => f (g t * u)) (D (g t * u)) t := by
    intro u t
    have a := ev_deriv hA (hgd u t) l
    have b := ((((a.const_mul X).mul_const Y).mul a.star).mul_const Z)
    have trd : HasDerivAt (fun t => tr Ω ((X * ev (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) l * Y *
        star (ev (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) l) * Z))) _ t :=
      ((⟨tr Ω, trc⟩ : (E →L[ℂ] E) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t b
    convert trd using 1
    change Df Ω X Y Z l _ _ = tr Ω _
    rw [Df, hA, add_mul, map_add, sub_eq_add_neg, ← map_neg]
    congr 2
    have := dv_smul (-1) (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) (Complex.I • ι q) l
    rw [neg_one_smul, neg_one_smul] at this
    rw [this, star_neg]
    simp only [mul_neg, neg_mul, neg_neg]
  obtain ⟨C, hC⟩ := (isCompact_univ (X := UG k)).exists_bound_of_continuousOn hDc.continuousOn
  have hgc : ∀ t, Continuous fun u : UG k => g t * u := fun t => continuous_const.mul continuous_id
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mu k) (𝕜 := ℝ)
    (F := fun t u => f (g t * u)) (F' := fun t u => D (g t * u)) (x₀ := 0) (s := Set.univ)
    (bound := fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun t => (itg (hfc.comp (hgc t))).aestronglyMeasurable)
    (itg (hfc.comp (hgc 0))) (itg (hDc.comp (hgc 0))).aestronglyMeasurable
    (Eventually.of_forall fun u t _ => hC _ (Set.mem_univ _)) (integrable_const C)
    (Eventually.of_forall fun u t _ => hfd u t)).2
  have e1 : (fun t => ∫ u, f (g t * u) ∂(mu k)) = fun _ => ∫ u, f u ∂(mu k) :=
    funext fun t => integral_mul_left_eq_self f (g t)
  rw [e1] at key
  have h0 := key.unique (hasDerivAt_const _ _)
  rw [integral_mul_left_eq_self D (g 0)] at h0
  simp only [D, Df_smul] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

private lemma sd_unit (X Y Z : E →L[ℂ] E) (l) (a b : Fin k) :
    ∫ u : UG k, Df Ω X Y Z l (ι u) (ι (Matrix.single a b 1)) ∂(mu k) = 0 := by
  have hI : ∀ A, Integrable (fun u : UG k => Df Ω X Y Z l (ι u) A) (mu k) := fun A =>
    itg (Df_cont (io_cont ι) _ _ _ _ _)
  by_cases hab : a = b
  · subst hab
    refine sd_proj ι X Y Z l (by simp) ?_
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]; simp
  · let J : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun A => ∫ u : UG k, Df Ω X Y Z l (ι u) (ι A) ∂(mu k)
        map_add' := fun A B => by
          rw [← integral_add (hI _) (hI _)]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [map_add, Df_add]
        map_smul' := fun c A => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [map_smul, Df_smul] }
    let Q : ℂ → Matrix (Fin k) (Fin k) ℂ := fun c => (1 / 2 : ℂ) • (Matrix.single a a 1 +
      Matrix.single b b 1 + c • Matrix.single a b 1 + star c • Matrix.single b a 1)
    have hQ : ∀ c, c * star c = 1 → J (Q c) = 0 := by
      intro c hc
      refine sd_proj ι X Y Z l ?_ ?_
      · have hc' : star c * c = 1 := by rw [mul_comm]; exact hc
        have hba : b ≠ a := Ne.symm hab
        simp only [Q, smul_mul_smul_comm, mul_add, add_mul, Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne _ _ _ _ hab, Matrix.single_mul_single_of_ne _ _ _ _ hba,
          smul_mul_assoc, mul_smul_comm, smul_zero, add_zero, zero_add, mul_one, smul_smul, hc, hc']
        match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * hc | linear_combination (1 / 4 : ℂ) * hc'
      · simp only [Q, star_smul, star_add, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
          star_one, star_star]
        have : star (1 / 2 : ℂ) = 1 / 2 := by simp
        rw [this]
        congr 1
        abel
    have h1 := hQ 1 (by simp)
    have h2 := hQ (-1) (by simp)
    have h3 := hQ Complex.I (by simp)
    have h4 := hQ (-Complex.I) (by simp)
    have e : Matrix.single a b (1 : ℂ) = (1 / 2 : ℂ) • (Q 1 - Q (-1) - Complex.I • Q Complex.I +
        Complex.I • Q (-Complex.I)) := by
      simp only [Q, star_one, star_neg, Complex.star_def, Complex.conj_I, map_one, map_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * (Matrix.single a b (1 : ℂ) i j - Matrix.single b a (1 : ℂ) i j) * hI2
    change J (Matrix.single a b 1) = 0
    rw [e]
    simp [h1, h2, h3, h4]
end Real

private def es {k : ℕ} (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (p : Fin k × Fin k) :
    E →L[ℂ] E := ι (Matrix.single p.1 p.2 1)

private lemma es_mu {k : ℕ} (hk : 0 < k) (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))
    (h : ∀ A, ι A ∈ P) : MU P k (es ι) where
  mem _ := h _
  mul a b c d := by
    simp only [es]
    rw [← map_mul]
    split_ifs with hbc
    · subst hbc; rw [Matrix.single_mul_single_same, one_mul]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hbc, map_zero]
  st a b := by
    simp only [es]
    rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  one := by
    simp only [es]
    rw [← map_sum, Matrix.sum_single_one, map_one]
  pos := hk

private lemma es_span {k : ℕ} (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (A) :
    ι A ∈ Submodule.span ℂ (Set.range (es ι)) := by
  rw [Matrix.matrix_eq_sum_single A, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by simp
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private lemma Ex_comm (h : MU P k e) (x : E →L[ℂ] E) (p) : e p * Ex e x = Ex e x * e p := by
  obtain ⟨c, d⟩ := p
  simp only [Ex, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ a b, e (c, d) * (e (a, b) * x * e (Prod.swap (a, b))) =
      if d = a then e (c, b) * x * e (b, a) else 0 := by
    intro a b
    rw [← mul_assoc, ← mul_assoc, h.mul]
    split_ifs with hb
    · rfl
    · simp
  have h2 : ∀ a b, e (a, b) * x * e (Prod.swap (a, b)) * e (c, d) =
      if a = c then e (a, b) * x * e (b, d) else 0 := by
    intro a b
    rw [Prod.swap_prod_mk, mul_assoc, h.mul]
    split_ifs with hb
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h2 a b, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp

private lemma sum_e' (h : MU P k e) (ξ : E) : ∑ p : Fin k × Fin k, ‖(e p) ξ‖ ^ 2 = (k : ℝ) * ‖ξ‖ ^ 2 := by
  have h1 : ((∑ p, ‖(e p) ξ‖ ^ 2 : ℝ) : ℂ) = ((k * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have : ∀ p, ((‖(e p) ξ‖ : ℂ)) ^ 2 = tr ξ (e p.swap * e p) := fun p => by
      rw [← st' h, tr_nsq]; push_cast; rfl
    simp only [this]
    rw [← map_sum, sum_sq' h, map_smul, smul_eq_mul]
    congr 1
    have := tr_nsq (Ω := ξ) 1
    simpa using this
  exact_mod_cast h1

private lemma Ex_op (h : MU P k e) (x : E →L[ℂ] E) : ‖Ex e x‖ ≤ ‖x‖ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η => ?_
  have h0 : ∀ w, ⟪w, Ex e x η⟫_ℂ = (k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ⟪(e p.swap) w, x ((e p.swap) η)⟫_ℂ := by
    intro w
    rw [Ex, smul_apply, inner_smul_right, ContinuousLinearMap.sum_apply, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    change ⟪w, (e p) (x ((e p.swap) η))⟫_ℂ = _
    rw [← st' h p, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  set v := Ex e x η with hv
  have h1 := h0 v
  have h2 : ‖v‖ ^ 2 ≤ (k : ℝ)⁻¹ * ∑ p : Fin k × Fin k, ‖(e p.swap) v‖ * (‖x‖ * ‖(e p.swap) η‖) := by
    have h3 := congrArg norm h1
    rw [inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, Complex.norm_natCast] at h3
    have h4 : ‖((‖v‖ : ℂ)) ^ 2‖ = ‖v‖ ^ 2 := by simp
    rw [← h4]
    refine (le_of_eq h3).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _))
  rw [swap_sum (fun p => ‖(e p) v‖ * (‖x‖ * ‖(e p) η‖))] at h2
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖(e p) v‖) (fun p => ‖(e p) η‖)
  rw [sum_e' h, sum_e' h] at h5
  have h6 : ∑ p : Fin k × Fin k, ‖(e p) v‖ * ‖(e p) η‖ ≤ k * (‖v‖ * ‖η‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := h5
      _ = _ := by ring
  have h7 : ∑ p : Fin k × Fin k, ‖(e p) v‖ * (‖x‖ * ‖(e p) η‖) =
      ‖x‖ * ∑ p : Fin k × Fin k, ‖(e p) v‖ * ‖(e p) η‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [h7] at h2
  have h8 : ‖v‖ ^ 2 ≤ ‖x‖ * (‖v‖ * ‖η‖) := by
    refine h2.trans ?_
    rw [inv_mul_le_iff₀ hk]
    calc _ ≤ ‖x‖ * (k * (‖v‖ * ‖η‖)) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = _ := by ring
  by_contra hc
  push Not at hc
  have h9 : 0 < ‖v‖ := (by positivity : 0 ≤ ‖x‖ * ‖η‖).trans_lt hc
  nlinarith

private lemma ulim (g : Ultrafilter ℕ) (C : ℝ) (h : ℕ → E →L[ℂ] E) (hC : ∀ n, ‖h n‖ ≤ C) :
    ∃ K : E →L[ℂ] E, ∀ ξ η, Filter.Tendsto (fun n => ⟪ξ, h n η⟫_ℂ)
      (g : Filter ℕ) (nhds ⟪ξ, K η⟫_ℂ) := by
  have h1 : ∀ v w : E, ∃ l : ℂ, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ) (g : Filter ℕ) (nhds l) := by
    intro v w
    have hc : IsCompact (Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)) := isCompact_closedBall _ _
    obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds (g.map fun n => ⟪h n v, w⟫_ℂ) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      change ⟪h n v, w⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _)))
    exact ⟨l, hl⟩
  choose b hb using h1
  have uq : ∀ {v w : E} {l : ℂ}, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (g : Filter ℕ) (nhds l) → b v w = l := fun ht => tendsto_nhds_unique (hb _ _) ht
  let bl : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b
    (fun v v' w => uq (by simpa only [map_add, inner_add_left] using (hb v w).add (hb v' w)))
    (fun c v w => uq (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using (hb v w).const_mul _))
    (fun v w w' => uq (by simpa only [inner_add_right] using (hb v w).add (hb v w')))
    (fun c v w => uq (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using (hb v w).const_mul _))
  have hbn : ∀ v w, ‖bl v w‖ ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    refine le_of_tendsto (hb v w).norm (Filter.Eventually.of_forall fun n => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _))
  let K := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℂ) (bl.mkContinuous₂ C hbn)
  have hK : ∀ v w, ⟪K v, w⟫_ℂ = b v w := by
    intro v w
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  refine ⟨K, fun ξ η => ?_⟩
  have h2 := (Complex.continuous_conj.tendsto _).comp (hb η ξ)
  rw [← hK] at h2
  simpa only [Function.comp_def, inner_conj_symm] using h2

private structure Sq (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (K : ℕ → ℕ)
    (ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) : Prop where
  tc : Tc P Ω
  bic : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P
  mem : ∀ j A, ι j A ∈ P
  mono : ∀ i j, i ≤ j → ∀ A, ∃ B, ι i A = ι j B
  big : ∀ j, j ≤ K j
  pos : ∀ j, 0 < K j
  irr : ∀ x ∈ P, (∀ j A, ι j A * x = x * ι j A) → ∃ z : ℂ, x = z • (1 : E →L[ℂ] E)

variable {K : ℕ → ℕ} {ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)}

private lemma Sq.mu (h : Sq P Ω K ι) (j) : MU P (K j) (es (ι j)) := es_mu (h.pos j) _ (h.mem j)

private lemma span_comm (h : MU P k e) (x : E →L[ℂ] E) {z : E →L[ℂ] E}
    (hz : z ∈ Submodule.span ℂ (Set.range e)) : z * Ex e x = Ex e x * z := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨p, rfl⟩ := hz; exact Ex_comm h x p
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | smul c z _ hz => rw [smul_mul_assoc, mul_smul_comm, hz]

private lemma ex0 (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (h0 : tr Ω x = 0) :
    Tendsto (fun j => ‖(Ex (es (ι j)) x) Ω‖) atTop (𝓝 0) := by
  have adj : ∀ (y : E →L[ℂ] E) (ξ η : E), ⟪ξ, y η⟫_ℂ = ⟪(star y) ξ, η⟫_ℂ := fun y ξ η => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 : Tendsto (fun j => ‖(Ex (es (ι j)) x) Ω‖ ^ 2) atTop (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro g hg
    obtain ⟨T, hT⟩ := ulim g ‖x‖ (fun j => Ex (es (ι j)) x) (fun j => Ex_op (h.mu j) x)
    have comm : ∀ c : E →L[ℂ] E, (∀ᶠ j in (g : Filter ℕ), c * Ex (es (ι j)) x = Ex (es (ι j)) x * c) →
        c * T = T * c := by
      intro c hc
      ext η
      refine ext_inner_left ℂ fun ξ => ?_
      change ⟪ξ, c (T η)⟫_ℂ = ⟪ξ, T (c η)⟫_ℂ
      rw [adj]
      refine tendsto_nhds_unique (hT _ _) ((hT ξ (c η)).congr' ?_)
      filter_upwards [hc] with j hj
      rw [← adj]
      exact congrArg (fun y : E →L[ℂ] E => ⟪ξ, y η⟫_ℂ) hj.symm
    have hTP : T ∈ P := by
      rw [← SetLike.mem_coe, ← h.bic]
      intro c hc
      exact comm c (Eventually.of_forall fun j => (hc _ (Ex_mem (h.mu j) hx)).symm)
    obtain ⟨z, hz⟩ := h.irr T hTP fun i A => comm _ (by
      filter_upwards [hg (eventually_ge_atTop i)] with j hj
      obtain ⟨B, hB⟩ := h.mono i j hj A
      rw [hB]
      exact span_comm (h.mu j) x (es_span _ _))
    have h2 := hT (x Ω) Ω
    have h3 : ⟪x Ω, T Ω⟫_ℂ = 0 := by
      have : ⟪x Ω, Ω⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        change (starRingEnd ℂ) (tr Ω x) = 0
        rw [h0, map_zero]
      rw [hz, smul_apply, inner_smul_right]
      change z * ⟪x Ω, Ω⟫_ℂ = 0
      rw [this, mul_zero]
    rw [h3] at h2
    have h4 := h2.norm
    rw [norm_zero] at h4
    refine h4.congr fun j => ?_
    have h5 := Ex_nsq h.tc (h.mu j) hx
    rw [tr_star_mul] at h5
    rw [← h5, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun j => Real.sqrt_sq (norm_nonneg _)

private lemma bessel (hT : Tc P Ω) (h : MU P k e) (y : E →L[ℂ] E) :
    ∑ p, ‖tr Ω (star (e p) * y)‖ ^ 2 ≤ (k : ℝ)⁻¹ * ‖y Ω‖ ^ 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have h1 : ∀ a b, tr Ω (e (a, a)) = tr Ω (e (b, b)) := by
    intro a b
    have a1 := hT.com _ (h.mem (a, b)) _ (h.mem (b, a))
    rwa [h.mul, h.mul, if_pos rfl, if_pos rfl] at a1
  have h2 : ∀ a, tr Ω (e (a, a)) = (k : ℂ)⁻¹ := by
    intro a
    have a1 := congrArg (tr Ω) h.one
    rw [map_sum, Finset.sum_congr rfl fun b _ => h1 b a, tr_one hT] at a1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1
    exact eq_inv_of_mul_eq_one_right a1
  have hs : ((√(k : ℝ) : ℝ) : ℂ) * ((√(k : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]; simp
  have ho : Orthonormal ℂ (fun p : Fin k × Fin k => ((√(k : ℝ) : ℝ) : ℂ) • (e p) Ω) := by
    have h5 : ∀ a b, a ≠ b → tr Ω (e (a, b)) = 0 := by
      intro a b hab
      have a1 := hT.com _ (h.mem (a, a)) _ (h.mem (a, b))
      rwa [h.mul, h.mul, if_pos rfl, if_neg (Ne.symm hab), map_zero] at a1
    rw [orthonormal_iff_ite]
    rintro ⟨a, b⟩ ⟨c, d⟩
    rw [inner_smul_left, inner_smul_right, ← tr_star_mul, h.st, h.mul, Complex.conj_ofReal, ← mul_assoc, hs]
    by_cases hac : a = c
    · subst hac
      rw [if_pos rfl]
      by_cases hbd : b = d
      · subst hbd
        rw [if_pos rfl, h2, mul_inv_cancel₀ (kne h)]
      · rw [h5 _ _ hbd, mul_zero, if_neg (by simpa using hbd)]
    · rw [if_neg hac, map_zero, mul_zero, if_neg (by simp [hac])]
  have h3 := ho.sum_inner_products_le (y Ω) (s := Finset.univ)
  have h4 : ∀ p, ‖⟪((√(k : ℝ) : ℝ) : ℂ) • (e p) Ω, y Ω⟫_ℂ‖ ^ 2 = k * ‖tr Ω (star (e p) * y)‖ ^ 2 := by
    intro p
    rw [inner_smul_left, norm_mul, mul_pow, tr_star_mul]
    congr 1
    simp [Real.sq_sqrt hk.le]
  simp only [h4] at h3
  rw [← Finset.mul_sum] at h3
  rw [inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
  exact h3

private lemma dq_le (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) (i : ℕ) :
    ∃ a : ℕ → ℝ, (∀ j, i ≤ j → dq Ω (es (ι j)) x ≤ a j) ∧
      ∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧ L ≤ (K i : ℝ)⁻¹ := by
  set f := es (ι i) with hf
  have hi := h.mu i
  rw [← hf] at hi
  have hT := h.tc
  have sx := star_mem hx
  have hki : (0 : ℝ) < K i := by exact_mod_cast h.pos i
  refine ⟨fun j => (K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2, ?_, ?_⟩
  · intro j hj
    have hJ := h.mu j
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hm : star x * es (ι j) p * x ∈ P := mul_mem (mul_mem sx (hJ.mem p)) hx
    rw [← tower hJ hi (fun q => ?_) (star x * es (ι j) p * x)]
    · exact Ex_n2 hT hJ (Ex_mem hi hm)
    · obtain ⟨B, hB⟩ := h.mono i j hj (Matrix.single q.1 q.2 1)
      rw [hf, es, hB]
      exact es_span _ _
  · let z : Fin (K i) × Fin (K i) → (E →L[ℂ] E) := fun s => x * f s * star x
    have hz : ∀ s, z s ∈ P := fun s => mul_mem (mul_mem hx (hi.mem s)) sx
    have e1 : ∀ j, (((K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2 : ℝ) : ℂ) =
        (K i : ℂ)⁻¹ * ∑ s, tr Ω (Ex (es (ι j)) (z s) * (x * f s.swap * star x)) := by
      intro j
      have hJ := h.mu j
      push_cast
      have b1 : ∀ p, ((‖(Ex f (star x * es (ι j) p * x)) Ω‖ : ℂ)) ^ 2 =
          (K i : ℂ)⁻¹ * ∑ s, tr Ω ((es (ι j) p.swap * z s * es (ι j) p) * (x * f s.swap * star x)) := by
        intro p
        have hm : star x * es (ι j) p * x ∈ P := mul_mem (mul_mem sx (hJ.mem p)) hx
        have := Ex_nsq hT hi hm
        push_cast at this
        rw [this, Ex]
        simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [star_mul, star_mul, st' hJ, star_star]
        have a1 : star x * (es (ι j) p.swap * x) * (f s * (star x * es (ι j) p * x) * f s.swap) =
          star x * (es (ι j) p.swap * x * f s * star x * es (ι j) p * x * f s.swap) := by
          simp only [mul_assoc]
        rw [a1, hT.com _ sx _ (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hJ.mem _) hx)
          (hi.mem _)) sx) (hJ.mem _)) hx) (hi.mem _))]
        simp only [z, mul_assoc]
      simp only [b1]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Ex_eq']
      simp only [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul]
    let L : ℂ := (K i : ℂ)⁻¹ * ∑ s, tr Ω (z s) * tr Ω (x * f s.swap * star x)
    have t1 : Tendsto (fun j => (((K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 L) := by
      simp only [e1]
      refine (tendsto_finsetSum _ fun s _ => ?_).const_mul _
      have hw : x * f s.swap * star x ∈ P := mul_mem (mul_mem hx (hi.mem _)) sx
      set w := x * f s.swap * star x
      have hz0 : z s - tr Ω (z s) • (1 : E →L[ℂ] E) ∈ P := sub_mem (hz s) (P.smul_mem (one_mem _) _)
      have t2 := ex0 h hz0 (by rw [map_sub, map_smul, tr_one hT]; simp)
      have t3 := t2.mul_const ‖w Ω‖
      rw [zero_mul] at t3
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) t3
      have hJ := h.mu j
      have a1 : tr Ω (Ex (es (ι j)) (z s) * w) - tr Ω (z s) * tr Ω w =
          tr Ω (Ex (es (ι j)) (z s - tr Ω (z s) • (1 : E →L[ℂ] E)) * w) := by
        have b1 : Ex (es (ι j)) (1 : E →L[ℂ] E) = 1 := by
          simp only [Ex, mul_one, sum_sq hJ]
          rw [smul_smul, inv_mul_cancel₀ (kne hJ), one_smul]
        rw [sub_eq_add_neg (z s), ← neg_smul, Ex_add, Ex_smul, b1, add_mul, map_add, smul_mul_assoc, one_mul,
          map_smul, smul_eq_mul]
        ring
      rw [a1]
      exact tr_le hT (Ex_mem hJ hz0) _
    have t2 : Tendsto (fun j => (K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2)
        atTop (𝓝 L.re) := by
      have := (Complex.continuous_re.tendsto _).comp t1
      simpa only [Function.comp_def, Complex.ofReal_re] using this
    refine ⟨L.re, t2, (Complex.re_le_norm _).trans ?_⟩
    have b1 : ∀ s, tr Ω (x * f s * star x) = tr Ω (star (f s.swap) * (star x * x)) := by
      intro s
      rw [mul_assoc, hT.com _ hx _ (mul_mem (hi.mem _) sx), mul_assoc, st' hi, Prod.swap_swap]
    have b2 : ∀ s, ‖tr Ω (z s) * tr Ω (x * f s.swap * star x)‖ ≤
        (‖tr Ω (star (f s.swap) * (star x * x))‖ ^ 2 + ‖tr Ω (star (f s) * (star x * x))‖ ^ 2) / 2 := by
      intro s
      rw [norm_mul, b1, b1, Prod.swap_swap]
      nlinarith [sq_nonneg (‖tr Ω (star (f s.swap) * (star x * x))‖ - ‖tr Ω (star (f s) * (star x * x))‖)]
    have b3 := bessel hT hi (star x * x)
    have b4 : ‖(star x * x) Ω‖ ≤ 1 := (nop hT _).trans (by
      rw [CStarRing.norm_star_mul_self]; exact mul_le_one₀ hx1 (norm_nonneg _) hx1)
    have b5 : ‖∑ s, tr Ω (z s) * tr Ω (x * f s.swap * star x)‖ ≤ (K i : ℝ)⁻¹ * ‖(star x * x) Ω‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => b2 s).trans ?_)
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        swap_sum (fun s => ‖tr Ω (star (f s) * (star x * x))‖ ^ 2)]
      linarith
    have b6 : (1 : ℝ) ≤ K i := by exact_mod_cast h.pos i
    have b7 : (K i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ b6
    have b8 : (0 : ℝ) ≤ (K i : ℝ)⁻¹ := by positivity
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc _ ≤ (K i : ℝ)⁻¹ * ((K i : ℝ)⁻¹ * ‖(star x * x) Ω‖ ^ 2) := mul_le_mul_of_nonneg_left b5 b8
      _ ≤ (K i : ℝ)⁻¹ * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul b7 (pow_le_one₀ (norm_nonneg _) b4) (by positivity) zero_le_one) b8
      _ = _ := by ring

private lemma dq0 (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) :
    Tendsto (fun j => dq Ω (es (ι j)) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨a, ha, L, hL, hLe⟩ := dq_le h hx hx1 n
  have h1 : L < ε := by
    refine hLe.trans_lt ?_
    have : ε⁻¹ < (K n : ℝ) := hn.trans_le (by exact_mod_cast h.big n)
    exact inv_lt_of_inv_lt₀ hε this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually_lt_const h1)
  refine ⟨max N n, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dq_nonneg _)]
  exact (ha j ((le_max_right _ _).trans hj)).trans_lt (hN j ((le_max_left _ _).trans hj))

private lemma Ex_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) :
    Continuous fun x => Ex e (g x) := by
  unfold Ex
  exact Continuous.const_smul (continuous_finsetSum _ fun p _ => (continuous_const.mul hg).mul continuous_const)
    ((k : ℂ)⁻¹)

private lemma nn_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) :
    Continuous fun x => ‖(g x) Ω‖ := (hg.clm_apply continuous_const).norm

private lemma Gg_cont {X : Type*} [TopologicalSpace X] {g Y : X → (E →L[ℂ] E)} (hg : Continuous g)
    (hY : Continuous Y) (l) : Continuous fun x => Gg Ω e (g x) (Y x) l := by
  induction l generalizing Y with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [Gg]
    refine (nn_cont (Ex_cont ?_)).add (ih ((hY.mul ?_).mul continuous_const))
    · split_ifs
      exacts [hY, hY.mul hg.star]
    · unfold sg; split_ifs
      exacts [hg, hg.star]

private lemma io_uc (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (hι : ∀ A, ι A ∈ P) (u : UG k) :
    Uc P (ι (u : Matrix (Fin k) (Fin k) ℂ)) := by
  have h := Unitary.mem_iff.mp u.2
  exact ⟨hι _, by rw [← map_star, ← map_mul, h.1, map_one], by rw [← map_star, ← map_mul, h.2, map_one]⟩

private lemma step (hT : Tc P Ω) (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (hι : ∀ A, ι A ∈ P)
    (hk : 0 < k) {x y : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) {l} (hl : Lt P ((true, y) :: l)) :
    ∫ u : UG k, ‖(Ex (es ι) (x * ev (ι u) ((true, y) :: l))) Ω‖ ^ 2 ∂(mu k) ≤
      ∫ u : UG k, Gg Ω (es ι) (ι u) (ι u * y) l ∂(mu k) +
        (((true, y) :: l).length : ℝ) * √√(dq Ω (es ι) (star x)) := by
  have h := es_mu hk ι hι
  have hy := hl (true, y) (by simp)
  have hl' : Lt P l := fun b hb => hl b (by simp [hb])
  set L := (true, y) :: l with hL
  set f := es ι with hf
  have ioc := io_cont ι
  let S : UG k → ℂ := fun u => (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
    Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q))
  have hS : ∫ u, S u ∂(mu k) = 0 := by
    simp only [S]
    have i1 : ∀ p q : Fin k × Fin k, Integrable (fun u : UG k =>
        Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q)) (mu k) := fun p q =>
      itg (Df_cont ioc _ _ _ _ _)
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ => i1 p q]
    have : ∀ p : Fin k × Fin k, ∫ u : UG k, ∑ q : Fin k × Fin k,
        Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q) ∂(mu k) = 0 := fun p => by
      rw [integral_finsetSum _ fun q _ => i1 p q]
      exact Finset.sum_eq_zero fun q _ => sd_unit ι _ _ _ _ _ _
    simp [this]
  have hSc : Continuous S := by
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun p _ =>
      continuous_finsetSum _ fun q _ => Df_cont ioc _ _ _ _ _))
  have key : ∀ u : UG k, ‖((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) - S u‖ ≤
      Gg Ω f (ι u) (ι u * y) l + (L.length : ℝ) * √√(dq Ω f (star x)) := by
    intro u
    have hu := io_uc ι hι u
    set v := ι (u : Matrix (Fin k) (Fin k) ℂ)
    have hWP : x * ev v L ∈ P := mul_mem hx (ev_mem hu hl)
    have hW1 : ‖x * ev v L‖ ≤ 1 := mul_le1 hx1 (ev_le hu hl)
    set V := Ex f (star (x * ev v L)) with hV
    have hVP : V ∈ P := Ex_mem h (star_mem hWP)
    have hV1 : ‖V Ω‖ ≤ 1 := (Ex_n2 hT h (star_mem hWP)).trans ((nop hT _).trans (by rwa [norm_star]))
    have b1 := Rr_bound hT h hu hx hx1 hVP hV1 hl' (mul_mem hu.mem hy.1)
    have b2 := cross_bound hT h hu hx (ev_mem hu hl) (ev_le hu hl) hx hx1 hl
    have e1 : ((‖(Ex f (x * ev v L)) Ω‖ ^ 2 : ℝ) : ℂ) = tr Ω (x * ev v L * V) := by
      have a1 := Ex_nsq hT h (star_mem hWP)
      rw [star_star, ← Ex_star h, nstar hT (Ex_mem h hWP)] at a1
      rw [a1, Ex_star h]
    have e2 : (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        tr Ω (x * f q.swap * dv v (f q) L * f p * star (ev v L) * (star x * f p.swap))) =
        tr Ω (x * ev v L * V) + tr Ω (x * Rr f v (v * y) l * V) := by
      have a1 : ∀ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
          tr Ω (x * f q.swap * dv v (f q) L * f p * star (ev v L) * (star x * f p.swap)) =
          (k : ℂ) * tr Ω (x * (ev v L + Rr f v (v * y) l) * (f p * star (x * ev v L) * f p.swap)) := by
        intro p
        have c1 := sum_dv1 h v y l
        have c2 : (k : ℂ) * tr Ω (x * (ev v L + Rr f v (v * y) l) * (f p * star (x * ev v L) * f p.swap)) =
            tr Ω (x * ((k : ℂ) • (ev v L + Rr f v (v * y) l)) * (f p * star (x * ev v L) * f p.swap)) := by
          simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
        rw [c2, ← c1, Finset.mul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul]
        simp only [mul_assoc, hL]
      simp only [a1]
      rw [← Finset.mul_sum, inv_mul_cancel_left₀ (kne h), ← map_sum, ← Finset.mul_sum, ← smul_eq_mul,
        ← map_smul, ← mul_smul_comm, ← map_add]
      change tr Ω (x * (ev v L + Rr f v (v * y) l) * V) = _
      rw [mul_add, add_mul]
    have e3 : S u = tr Ω (x * ev v L * V) + tr Ω (x * Rr f v (v * y) l * V) -
        (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
          tr Ω (x * f q.swap * ev v L * f p * star (x * dv v (star (f q)) L) * f p.swap)) := by
      rw [← e2]
      simp only [S, Df, Finset.sum_sub_distrib, mul_sub]
      congr 3
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul]
      simp only [mul_assoc]
      rfl
    rw [e1, e3]
    have e4 : ∀ a b c : ℂ, a - (a + b - c) = c - b := fun a b c => by ring
    rw [e4, add_comm (Gg _ _ _ _ _)]
    exact (norm_sub_le _ _).trans (add_le_add b2 b1)
  have hWc : Continuous fun u : UG k => ‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 :=
    (nn_cont (Ex_cont (continuous_const.mul (ev_cont ioc L)))).pow 2
  have hGc : Continuous fun u : UG k => Gg Ω f (ι u) (ι u * y) l :=
    Gg_cont ioc (ioc.mul continuous_const) l
  have hWc' : Continuous fun u : UG k => ((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hWc
  have c1 : ((∫ u : UG k, ‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 ∂(mu k) : ℝ) : ℂ) =
      ∫ u : UG k, (((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) - S u) ∂(mu k) := by
    rw [integral_sub (itg hWc') (itg hSc), hS, sub_zero]
    exact (integral_ofReal (𝕜 := ℂ)).symm
  have c2 := norm_integral_le_of_norm_le ((itg hGc).add (integrable_const
    ((L.length : ℝ) * √√(dq Ω f (star x))))) (Eventually.of_forall key)
  rw [← c1, Complex.norm_real, integral_add' (itg hGc) (integrable_const _), integral_const] at c2
  simp only [probReal_univ, one_smul] at c2
  exact (le_abs_self _).trans c2

private lemma l1_of_l2 {f : ∀ j, UG (K j) → ℝ} (hc : ∀ j, Continuous (f j)) (h0 : ∀ j u, 0 ≤ f j u)
    (h : Tendsto (fun j => ∫ u, f j u ^ 2 ∂(mu (K j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u, f j u ∂(mu (K j))) atTop (𝓝 0) := by
  have h1 := h.sqrt
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun j => integral_nonneg (h0 j)) (fun j => Real.le_sqrt_of_sq_le ?_) h1
  set m := ∫ u, f j u ∂(mu (K j)) with hm
  have a1 : 0 ≤ ∫ u, (f j u ^ 2 - (2 * m) * f j u + m ^ 2) ∂(mu (K j)) := integral_nonneg fun u => by
    change 0 ≤ f j u ^ 2 - (2 * m) * f j u + m ^ 2
    nlinarith [sq_nonneg (f j u - m)]
  have i1 : Integrable (fun u => f j u ^ 2) (mu (K j)) := itg ((hc j).pow 2)
  have i2 : Integrable (fun u => 2 * m * f j u) (mu (K j)) := (itg (hc j)).const_mul (2 * m)
  have i3 : Integrable (fun u => f j u ^ 2 - 2 * m * f j u) (mu (K j)) := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hm,
    integral_const] at a1
  simp only [probReal_univ, one_smul] at a1
  nlinarith

private def G2 (Ω : E) (ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))
    (x : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0)

private lemma G2.l1 {x l} (h : G2 Ω ι x l) :
    Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ∂(mu (K j))) atTop (𝓝 0) :=
  l1_of_l2 (fun j => nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) l))))
    (fun _ _ => norm_nonneg _) h

private lemma gg0 {y : E →L[ℂ] E} (l p : List (Bool × (E →L[ℂ] E)))
    (H : ∀ p' a s, p ++ l = p' ++ a :: s → Tendsto (fun j => ∫ u : UG (K j),
      ‖(Ex (es (ι j)) (if a.1 then ev (ι j u) ((true, y) :: p') else ev (ι j u) ((true, y) :: p') * star (ι j u))) Ω‖
        ∂(mu (K j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u : UG (K j), Gg Ω (es (ι j)) (ι j u) (ev (ι j u) ((true, y) :: p)) l ∂(mu (K j)))
      atTop (𝓝 0) := by
  induction l generalizing p with
  | nil => simp [Gg]
  | cons a l ih =>
    have h1 := H p a l rfl
    have h2 := ih (p ++ [a]) fun p' b s hs => H p' b s (by rw [← hs]; simp)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun j => ?_
    have c0 := ev_cont (io_cont (ι j)) ((true, y) :: p)
    rw [← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [Gg]
      congr 2
      rw [← List.cons_append, ev_append]
      simp [ev, mul_assoc]
    · refine itg (nn_cont (Ex_cont ?_))
      split_ifs
      exacts [c0, c0.mul (io_cont (ι j)).star]
    · exact itg (Gg_cont (io_cont (ι j)) (ev_cont (io_cont (ι j)) _) l)

private lemma flip2 (x : E →L[ℂ] E) (l) (h : G2 Ω ι x (l.map fun a => (!a.1, a.2))) : G2 Ω ι x l := by
  refine h.congr fun j => ?_
  have hc : Continuous fun u : UG (K j) => ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ^ 2 :=
    (nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) _)))).pow 2
  rw [← int_inv hc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e1 : ι j ((u⁻¹ : UG (K j)) : Matrix (Fin (K j)) (Fin (K j)) ℂ) = star (ι j u) := by
    rw [← map_star]; rfl
  change ‖(Ex (es (ι j)) (x * ev (ι j u) (l.map fun a => (!a.1, a.2)))) Ω‖ ^ 2 =
    ‖(Ex (es (ι j)) (x * ev (ι j ((u⁻¹ : UG (K j)) : Matrix (Fin (K j)) (Fin (K j)) ℂ)) l)) Ω‖ ^ 2
  rw [e1, ← ev_flip (star (ι j u)) l, star_star]

private def Adm (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  l.IsChain fun a b => a.1 ≠ b.1 → tr Ω a.2 = 0

private lemma main_ind (h : Sq P Ω K ι) (n : ℕ) : ∀ l, l.length = n → l ≠ [] → Adm Ω l → Lt P l →
    ∀ x ∈ P, ‖x‖ ≤ 1 → G2 Ω ι x l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have pos : ∀ y l, (l.length + 1 = n) → Adm Ω ((true, y) :: l) → Lt P ((true, y) :: l) →
      ∀ x ∈ P, ‖x‖ ≤ 1 → G2 Ω ι x ((true, y) :: l) := by
    intro y l hn hadm hl x hx hx1
    have hy := hl (true, y) (by simp)
    have g0 := gg0 (Ω := Ω) (ι := ι) (y := y) l [] (by
      intro p' a s hs
      rw [List.nil_append] at hs
      have hlen : p'.length < l.length := by rw [hs]; simp
      have hpre : (true, y) :: l = ((true, y) :: p') ++ (a :: s) := by rw [hs]; rfl
      have hlp : Lt P ((true, y) :: p') := fun b hb => hl b (by rw [hpre]; exact List.mem_append_left _ hb)
      have hap : Adm Ω ((true, y) :: p') := by
        have := hadm; rw [hpre] at this; exact List.IsChain.left_of_append this
      cases ha : a.1
      · simp only [Bool.false_eq_true, if_false]
        have e1 : ∀ j (u : UG (K j)), Ex (es (ι j)) (ev (ι j u) ((true, y) :: p') * star (ι j u)) =
            Ex (es (ι j)) (y * ev (ι j u) p') := by
          intro j u
          have hu := io_uc (ι j) (h.mem j) u
          have a1 : ev (ι j u) ((true, y) :: p') * star (ι j u) =
              ι j u * (y * ev (ι j u) p' * star (ι j u)) := by
            simp only [ev, sg, if_true, mul_assoc]
          rw [a1, Ex_com (h.mu j) (es_span _ _), mul_assoc, hu.l, mul_one]
        simp only [e1]
        by_cases hp : p' = []
        · subst hp
          have a2 : tr Ω y = 0 := by
            have := hadm
            rw [hs] at this
            have h2 := (List.isChain_cons_cons.mp this).1
            exact h2 (by simp [ha])
          simpa [ev] using ex0 h hy.1 a2
        · exact (ih p'.length (by omega) p' rfl hp (List.IsChain.tail hap)
            (fun b hb => hlp b (by simp [hb])) y hy.1 hy.2).l1
      · simp only [if_true]
        have := (ih (p'.length + 1) (by omega) ((true, y) :: p') (by simp) (by simp) hap hlp 1 (one_mem _)
          ContinuousLinearMap.norm_id_le).l1
        simpa only [one_mul] using this)
    have d0 := ((dq0 h (star_mem hx) (by rwa [norm_star])).sqrt.sqrt).const_mul
      (((true, y) :: l).length : ℝ)
    rw [Real.sqrt_zero, Real.sqrt_zero, mul_zero] at d0
    have t := g0.add d0
    rw [add_zero] at t
    refine squeeze_zero (fun j => integral_nonneg fun u => by positivity) (fun j => ?_) t
    have := step h.tc (ι j) (h.mem j) (h.pos j) hx hx1 hl
    simpa [ev, sg] using this
  intro l hn hne hadm hl x hx hx1
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s, y⟩ := a
  cases s
  · refine flip2 x _ ?_
    have hadm' : Adm Ω (((false, y) :: l).map fun a => (!a.1, a.2)) := by
      unfold Adm
      rw [List.isChain_map]
      refine List.IsChain.imp ?_ hadm
      intro a b hab hne'
      exact hab (by simpa using hne')
    have hl' : Lt P (((false, y) :: l).map fun a => (!a.1, a.2)) := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact hl c hc
    rw [List.map_cons] at hadm' hl' ⊢
    exact pos y _ (by simpa using hn) hadm' hl' x hx hx1
  · exact pos y l (by simpa using hn) hadm hl x hx hx1

private def cj (u : E →L[ℂ] E) (a : Bool × (E →L[ℂ] E)) : E →L[ℂ] E :=
  if a.1 then u * a.2 * star u else a.2

private def vv (u : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) : E →L[ℂ] E := (l.map (cj u)).prod

private lemma vv_cons (u : E →L[ℂ] E) (a l) : vv u (a :: l) = cj u a * vv u l := by simp [vv]

private def cw : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E) × List (Bool × (E →L[ℂ] E))
  | [] => (1, [])
  | (false, x) :: l => (x * (cw l).1, (cw l).2)
  | (true, y) :: l => (1, (true, y) :: (false, (cw l).1) :: (cw l).2)

private lemma vv_cw (u : E →L[ℂ] E) (l) : vv u l = (cw l).1 * ev u (cw l).2 := by
  induction l with
  | nil => simp [vv, cw, ev]
  | cons a l ih =>
    obtain ⟨s, x⟩ := a
    rw [vv_cons, ih]
    cases s <;> simp [cw, cj, ev, sg, mul_assoc]

private lemma cw_lt {l} (hl : Lt P l) : ((cw l).1 ∈ P ∧ ‖(cw l).1‖ ≤ 1) ∧ Lt P (cw l).2 := by
  induction l with
  | nil => exact ⟨⟨one_mem _, ContinuousLinearMap.norm_id_le⟩, fun b hb => by simp [cw] at hb⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨h1, h2⟩ := ih fun b hb => hl b (by simp [hb])
    obtain ⟨s, x⟩ := a
    cases s
    · exact ⟨⟨mul_mem ha.1 h1.1, mul_le1 ha.2 h1.2⟩, h2⟩
    · refine ⟨⟨one_mem _, ContinuousLinearMap.norm_id_le⟩, fun b hb => ?_⟩
      simp only [cw, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      exacts [ha, h1, h2 b hb]

private lemma cw_adm {l : List (Bool × (E →L[ℂ] E))} (hc : l.IsChain fun a b => a.1 ≠ b.1)
    (h0 : ∀ a ∈ l, tr Ω a.2 = 0) :
    Adm Ω (cw l).2 ∧ ((∃ x m, l = (false, x) :: m) → tr Ω (cw l).1 = 0) ∧
      ((∀ x m, l ≠ (false, x) :: m) → (cw l).1 = 1) ∧ (l = [] → (cw l).2 = []) := by
  induction l with
  | nil => exact ⟨List.IsChain.nil, by simp, fun _ => rfl, fun _ => rfl⟩
  | cons a l ih =>
    have ha := h0 a (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := ih (List.IsChain.tail hc) fun b hb => h0 b (by simp [hb])
    obtain ⟨s, x⟩ := a
    cases s
    · refine ⟨h1, fun _ => ?_, fun h => absurd rfl (h x l), by simp⟩
      have : (cw l).1 = 1 := by
        refine h3 fun y m hm => ?_
        rw [hm] at hc
        exact (List.isChain_cons_cons.mp hc).1 rfl
      change tr Ω (x * (cw l).1) = 0
      rw [this, mul_one]; exact ha
    · refine ⟨?_, by simp, fun _ => rfl, by simp⟩
      change List.IsChain _ ((true, x) :: (false, (cw l).1) :: (cw l).2)
      refine List.isChain_cons_cons.mpr ⟨fun _ => ha, ?_⟩
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b m =>
        have h5 : tr Ω (cw (b :: m)).1 = 0 := by
          refine h2 ⟨b.2, m, ?_⟩
          have := (List.isChain_cons_cons.mp hc).1
          obtain ⟨t, y⟩ := b
          cases t
          · rfl
          · exact absurd rfl this
        unfold Adm at h1
        cases hq : (cw (b :: m)).2 with
        | nil => exact List.isChain_singleton _
        | cons c q => exact List.isChain_cons_cons.mpr ⟨fun _ => h5, hq ▸ h1⟩

private lemma vv_good (h : Sq P Ω K ι) {l : List (Bool × (E →L[ℂ] E))} (hne : l ≠ [])
    (hc : l.IsChain fun a b => a.1 ≠ b.1) (h0 : ∀ a ∈ l, tr Ω a.2 = 0) (hl : Lt P l) :
    Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (vv (ι j u) l)) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0) := by
  simp only [vv_cw]
  obtain ⟨⟨m1, m2⟩, m3⟩ := cw_lt hl
  obtain ⟨a1, a2, -, -⟩ := cw_adm hc h0
  by_cases hq : (cw l).2 = []
  · have h1 : tr Ω (cw l).1 = 0 := by
      refine a2 ?_
      obtain ⟨⟨s, x⟩, m, rfl⟩ := List.exists_cons_of_ne_nil hne
      cases s
      · exact ⟨x, m, rfl⟩
      · simp [cw] at hq
    have h2 := (ex0 h m1 h1).pow 2
    simpa [hq, ev] using h2
  · exact main_ind h _ _ rfl hq a1 m3 _ m1 m2

private lemma cj_mem {u : E →L[ℂ] E} (hu : Uc P u) {a : Bool × (E →L[ℂ] E)} (ha : a.2 ∈ P) : cj u a ∈ P := by
  unfold cj; split_ifs
  exacts [mul_mem (mul_mem hu.mem ha) (star_mem hu.mem), ha]

private lemma cj_le {u : E →L[ℂ] E} (hu : Uc P u) (a : Bool × (E →L[ℂ] E)) : ‖cj u a‖ ≤ ‖a.2‖ := by
  unfold cj; split_ifs
  · calc _ ≤ ‖u‖ * ‖a.2‖ * ‖star u‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖a.2‖ * 1 := by
        have := hu.nle
        rw [norm_star]; gcongr
      _ = _ := by ring
  · exact le_rfl

private lemma cj_n2 (hT : Tc P Ω) {u : E →L[ℂ] E} (hu : Uc P u) {a : Bool × (E →L[ℂ] E)} (ha : a.2 ∈ P) :
    ‖(cj u a) Ω‖ ≤ ‖a.2 Ω‖ := by
  unfold cj; split_ifs
  · rw [mul_assoc]
    refine (nml _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.nle).trans ?_)
    exact (nmr hT ha (star_mem hu.mem)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_star]; exact hu.nle))
  · exact le_rfl

private lemma vv_mem {u : E →L[ℂ] E} (hu : Uc P u) {l : List (Bool × (E →L[ℂ] E))} (hl : ∀ a ∈ l, a.2 ∈ P) :
    vv u l ∈ P := by
  induction l with
  | nil => simpa [vv] using one_mem P
  | cons a l ih =>
    rw [vv_cons]
    exact mul_mem (cj_mem hu (hl a (by simp))) (ih fun b hb => hl b (by simp [hb]))

private lemma vv_bdd (l : List (Bool × (E →L[ℂ] E))) : ∃ M : ℝ, 0 < M ∧ ∀ u, Uc P u → ‖vv u l‖ ≤ M := by
  induction l with
  | nil => exact ⟨1, one_pos, fun u _ => (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E) : ‖(1 : E →L[ℂ] E)‖ ≤ 1)⟩
  | cons a l ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨(1 + ‖a.2‖) * M, by positivity, fun u hu => ?_⟩
    rw [vv_cons]
    refine (norm_mul_le _ _).trans (mul_le_mul ((cj_le hu a).trans (by linarith)) (h u hu) (norm_nonneg _) (by positivity))

private lemma cj_sub (u : E →L[ℂ] E) (s : Bool) (x y : E →L[ℂ] E) :
    cj u (s, x) - cj u (s, y) = cj u (s, x - y) := by
  unfold cj; cases s <;> simp [mul_sub, sub_mul]

private lemma approx (hT : Tc P Ω) {t : Type*} (d : t → (E →L[ℂ] E)) (hd : ∀ i, d i ∈ P)
    (hden : ∀ x ∈ P, tr Ω x = 0 → ∀ ε : ℝ, 0 < ε → ∃ i, ‖(x - d i) Ω‖ < ε)
    (l : List (Bool × (E →L[ℂ] E))) (hl : ∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ w : List (Bool × t), w.map Prod.fst = l.map Prod.fst ∧
      ∀ u, Uc P u → ‖(vv u l - vv u (w.map fun a => (a.1, d a.2))) Ω‖ ≤ ε := by
  induction l with
  | nil => exact fun ε hε => ⟨[], rfl, fun u _ => by simpa using hε.le⟩
  | cons a l ih =>
    intro ε hε
    have ha := hl a (by simp)
    have hl' : ∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0 := fun b hb => hl b (by simp [hb])
    have hp : 0 < 1 + ‖a.2‖ := by positivity
    obtain ⟨w, hw, h1⟩ := ih hl' (ε / 2 / (1 + ‖a.2‖)) (by positivity)
    obtain ⟨M, hM, h2⟩ := vv_bdd (P := P) (w.map fun a => (a.1, d a.2))
    obtain ⟨i, hi⟩ := hden a.2 ha.1 ha.2 (ε / 2 / M) (by positivity)
    refine ⟨(a.1, i) :: w, by simp [hw], fun u hu => ?_⟩
    rw [List.map_cons, vv_cons, vv_cons]
    set A := vv u l
    set B := vv u (w.map fun a => (a.1, d a.2)) with hB
    have hBm : B ∈ P := vv_mem hu fun b hb => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact hd _
    have hs : a.2 - d i ∈ P := sub_mem ha.1 (hd i)
    have e1 : cj u a * A - cj u (a.1, d i) * B = cj u a * (A - B) + cj u (a.1, a.2 - d i) * B := by
      rw [← cj_sub, mul_sub, sub_mul]; abel
    rw [e1, add_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(cj u a * (A - B)) Ω‖ ≤ ε / 2 := by
      refine (nml _ _).trans ?_
      calc _ ≤ (1 + ‖a.2‖) * (ε / 2 / (1 + ‖a.2‖)) :=
            mul_le_mul ((cj_le hu a).trans (by linarith)) (h1 u hu) (norm_nonneg _) hp.le
        _ = _ := by field_simp
    have t2 : ‖(cj u (a.1, a.2 - d i) * B) Ω‖ ≤ ε / 2 := by
      refine (nmr hT (cj_mem hu hs) hBm).trans ?_
      calc _ ≤ (ε / 2 / M) * M :=
            mul_le_mul ((cj_n2 hT hu hs).trans hi.le) (h2 u hu) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    linarith

private def hat (x : E →L[ℂ] E) : E →L[ℂ] E := ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x

private lemma hat_le (x : E →L[ℂ] E) : ‖hat x‖ ≤ 1 := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  rw [hat, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  linarith

private lemma vv_hat (l : List (Bool × (E →L[ℂ] E))) :
    ∃ c : ℂ, ∀ u, vv u l = c • vv u (l.map fun a => (a.1, hat a.2)) := by
  induction l with
  | nil => exact ⟨1, fun u => by simp⟩
  | cons a l ih =>
    obtain ⟨c, hc⟩ := ih
    have hp : ((1 + ‖a.2‖ : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + ‖a.2‖ := by positivity
      exact_mod_cast this.ne'
    refine ⟨((1 + ‖a.2‖ : ℝ) : ℂ) * c, fun u => ?_⟩
    rw [List.map_cons, vv_cons, vv_cons, hc u]
    have : cj u a = ((1 + ‖a.2‖ : ℝ) : ℂ) • cj u (a.1, hat a.2) := by
      unfold cj hat
      split_ifs
      · simp only [mul_smul_comm, smul_mul_assoc]
        rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
      · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    rw [this, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma pick (h : Sq P Ω K ι) (f : ℕ → List (Bool × (E →L[ℂ] E)))
    (hf : ∀ n, f n ≠ [] → ((f n).IsChain fun a b => a.1 ≠ b.1) →
      Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (vv (ι j u) (f n))) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0))
    (n : ℕ) : ∃ (j : ℕ) (u : UG (K j)), ∀ i ≤ n, f i ≠ [] → ((f i).IsChain fun a b => a.1 ≠ b.1) →
      ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 < 1 / ((n : ℝ) + 1) := by
  classical
  let G : ℕ → ∀ j, UG (K j) → ℝ := fun i j u =>
    if f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1) then ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 else 0
  have hG0 : ∀ i j u, 0 ≤ G i j u := fun i j u => by
    simp only [G]; split_ifs <;> positivity
  have hGc : ∀ i j, Continuous (G i j) := fun i j => by
    by_cases hi : f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1)
    · simp only [G, if_pos hi, vv_cw]
      exact (nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) _)))).pow 2
    · simp only [G, if_neg hi]; exact continuous_const
  have h1 : Tendsto (fun j => ∑ i ∈ Finset.range (n + 1), ∫ u, G i j u ∂(mu (K j))) atTop (𝓝 0) := by
    have : Tendsto (fun j => ∑ i ∈ Finset.range (n + 1), ∫ u, G i j u ∂(mu (K j))) atTop
        (𝓝 (∑ i ∈ Finset.range (n + 1), 0)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1)
      · simp only [G, if_pos hi]; exact hf i hi.1 hi.2
      · simp only [G, if_neg hi, integral_zero]; exact tendsto_const_nhds
    simpa using this
  obtain ⟨j, hj⟩ := (h1.eventually_lt_const (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)).exists
  rw [← integral_finsetSum _ fun i _ => itg (hGc i j)] at hj
  obtain ⟨u, hu⟩ := exists_le_integral (μ := mu (K j))
    (f := fun u => ∑ i ∈ Finset.range (n + 1), G i j u)
    (integrable_finsetSum _ fun i _ => itg (hGc i j))
  refine ⟨j, u, fun i hi hne hc => ?_⟩
  have h2 : G i j u ≤ ∑ i ∈ Finset.range (n + 1), G i j u :=
    Finset.single_le_sum (f := fun i => G i j u) (fun i _ => hG0 i j u) (Finset.mem_range.mpr (by omega))
  have h3 : G i j u = ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 := by
    simp only [G]; rw [if_pos ⟨hne, hc⟩]
  rw [← h3]
  exact (h2.trans hu).trans_lt hj

private lemma exists_seq [TopologicalSpace.SeparableSpace E] (h : Sq P Ω K ι) :
    ∃ v : ℕ → (E →L[ℂ] E), (∀ n, ∃ j, ∃ u : UG (K j), v n = ι j u) ∧
      ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
        (∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0) → Tendsto (fun n => tr Ω (vv (v n) l)) atTop (𝓝 0) := by
  have hT := h.tc
  let s : Set E := {ξ | ∃ x ∈ P, tr Ω x = 0 ∧ x Ω = ξ}
  obtain ⟨t, hts, htc, htd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace s).exists_countable_dense_subset
  have : Countable t := htc.to_subtype
  have hd0 : ∀ i : t, ∃ x ∈ P, tr Ω x = 0 ∧ x Ω = i := fun i => hts i.2
  choose d hdP hd0 hdi using hd0
  have hden : ∀ x ∈ P, tr Ω x = 0 → ∀ ε : ℝ, 0 < ε → ∃ i, ‖(x - d i) Ω‖ < ε := by
    intro x hx hx0 ε hε
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (htd ⟨x, hx, hx0, rfl⟩) ε hε
    refine ⟨⟨y, hy⟩, ?_⟩
    rwa [sub_apply, hdi, ← dist_eq_norm]
  obtain ⟨g, hg⟩ := exists_surjective_nat (List (Bool × t))
  let f : ℕ → List (Bool × (E →L[ℂ] E)) := fun n => (g n).map fun a => (a.1, hat (d a.2))
  have hf := pick h f fun n hne hc => vv_good h hne hc
    (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp [hat, hd0])
    (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨P.smul_mem (hdP _) _, hat_le _⟩)
  choose j u hu using hf
  refine ⟨fun n => ι (j n) (u n), fun n => ⟨j n, u n, rfl⟩, fun l hne hc hl => ?_⟩
  have uc : ∀ n, Uc P (ι (j n) (u n)) := fun n => io_uc _ (h.mem _) _
  have key : ∀ w : List (Bool × t), w ≠ [] → w.IsChain (fun a b => a.1 ≠ b.1) →
      Tendsto (fun n => tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2)))) atTop (𝓝 0) := by
    intro w hw hwc
    obtain ⟨c, hc⟩ := vv_hat (w.map fun a => (a.1, d a.2))
    obtain ⟨i, rfl⟩ := hg w
    simp only [hc, List.map_map]
    have e1 : ((g i).map ((fun a : Bool × (E →L[ℂ] E) => (a.1, hat a.2)) ∘ fun a => (a.1, d a.2))) = f i := rfl
    rw [e1]
    simp only [map_smul, smul_eq_mul]
    rw [← mul_zero c]
    refine Tendsto.const_mul c ?_
    have t0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ t0
    filter_upwards [eventually_ge_atTop i] with n hn
    refine (tr_le_Ex hT (h.mu (j n)) (vv_mem (uc n) fun a ha => ?_)).trans
      (Real.le_sqrt_of_sq_le (hu n i hn (by simpa [f] using hw) ?_).le)
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact P.smul_mem (hdP _) _
    · simp only [f]; rw [List.isChain_map]; exact hwc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw, hwa⟩ := approx hT d hdP hden l hl (ε / 2) (by positivity)
  have hwne : w ≠ [] := by
    rintro rfl
    apply hne
    have := congrArg List.length hw
    simpa using this.symm
  have hwc : w.IsChain (fun a b => a.1 ≠ b.1) := by
    have h1 : (l.map Prod.fst).IsChain (fun a b => a ≠ b) := (List.isChain_map Prod.fst).mpr hc
    rw [← hw] at h1
    exact (List.isChain_map Prod.fst).mp h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (key w hwne hwc) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 := (tr_le1 hT _).trans (hwa _ (uc n))
  rw [map_sub] at h2
  have h3 := norm_add_le (tr Ω (vv (ι (j n) (u n)) l) - tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2))))
    (tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2))))
  rw [sub_add_cancel] at h3
  linarith

private theorem fin [TopologicalSpace.SeparableSpace E] (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ cofinite)
    (P R : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P) (hRP : R ≤ P) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hR : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R)
    (hirr : ∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ z : ℂ, x = z • (1 : E →L[ℂ] E)) :
    ∃ u : lp (fun _ : ℕ => E →L[ℂ] E) ⊤, (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) ∧
    ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ R) ∧ (a.1 = false → a.2 ∈ P) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      Tendsto (fun n => ⟪(l.map (fun a => if a.1 then u n * a.2 * star (u n) else a.2)).prod Ω, Ω⟫_ℂ)
        (ω : Filter ℕ) (nhds 0) := by
  have cn : ∀ x : E →L[ℂ] E, ⟪x Ω, Ω⟫_ℂ = (starRingEnd ℂ) (tr Ω x) := fun x => (inner_conj_symm _ _).symm
  have hFR : ∀ j, F j ≤ R := by
    intro j x hx
    change x ∈ (R : Set (E →L[ℂ] E))
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  choose k hk g using fun j => hFm (j + 1)
  let g' := fun j => (g j).some
  let ι : ∀ j, Matrix (Fin (k j)) (Fin (k j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E) := fun j =>
    (F (j + 1)).subtype.comp ((g' j).symm : Matrix (Fin (k j)) (Fin (k j)) ℂ →⋆ₐ[ℂ] F (j + 1))
  have hιm : ∀ j A, ι j A ∈ F (j + 1) := fun j A => ((g' j).symm A).2
  have hιs : ∀ j x, x ∈ F (j + 1) → ∃ B, x = ι j B := fun j x hx =>
    ⟨g' j ⟨x, hx⟩, by
      change x = ((g' j).symm (g' j ⟨x, hx⟩) : E →L[ℂ] E)
      rw [StarAlgEquiv.symm_apply_apply]⟩
  have hS : Sq P Ω k ι :=
    { tc := ⟨hΩ, fun x hx y hy => by
        have := htr x hx y hy
        rw [cn, cn] at this
        exact (starRingEnd ℂ).injective this⟩
      bic := hP
      mem := fun j A => hRP (hFR _ (hιm j A))
      mono := fun i j hij A => hιs j _ (hF (by omega) (hιm i A))
      big := fun j => (Nat.le_succ j).trans (hk j)
      pos := fun j => (Nat.succ_pos j).trans_le (hk j)
      irr := fun x hx hc => hirr x hx fun y hy => by
        have hy' : y ∈ Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) := by rw [hR]; exact hy
        refine (hy' x fun m hm => ?_).symm
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
        obtain ⟨B, rfl⟩ := hιs j m (hF (Nat.le_succ j) hj)
        exact hc j B }
  obtain ⟨v, hv, hlim⟩ := exists_seq hS
  have uc : ∀ n, Uc P (v n) := fun n => by
    obtain ⟨j, u, hu⟩ := hv n
    rw [hu]; exact io_uc _ (hS.mem _) _
  refine ⟨⟨v, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact (uc n).nle⟩⟩, fun n => ⟨?_, (uc n).l, (uc n).r⟩, ?_⟩
  · obtain ⟨j, u, hu⟩ := hv n
    change v n ∈ R
    rw [hu]; exact hFR _ (hιm _ _)
  · intro l hne hc hl
    have h1 := hlim l hne hc fun a ha => by
      obtain ⟨a1, a2, a3⟩ := hl a ha
      refine ⟨?_, ?_⟩
      · cases hb : a.1
        exacts [a2 hb, hRP (a1 hb)]
      · rw [cn] at a3
        exact (map_eq_zero _).mp a3
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    rw [map_zero] at h2
    refine (h2.mono_left (hω.trans_eq Nat.cofinite_eq_atTop)).congr fun n => ?_
    exact (cn _).symm

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

theorem FreeTransfer.step2 : FreeTransfer.Claim2 := by
  intro E _ _ _ _ ω hω O P R F Ω hΩ htr _ hP hRP hF hFm hR hirr
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2.fin ω hω P R F Ω hΩ htr hP hRP hF hFm hR hirr

end

namespace FreeWords

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Filter

noncomputable section

private def Claim1 : Prop :=
  ∀ (E U : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (ω : Ultrafilter ℕ),
    (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U) (c : O → Q), (∀ a n, c a n = a) →
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) →
    ∀ (P R : StarSubalgebra ℂ O) (Ω : E) (u : Q),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → R ≤ P →
    Set.centralizer (Set.centralizer (P : Set O)) = P →
    Set.centralizer (Set.centralizer (R : Set O)) = R →
    (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B),
    let T := B →L[ℂ] B
    ∃ (M D A : StarSubalgebra ℂ T) (V : E →ₗᵢ[ℂ] B) (W : B →ₗᵢ[ℂ] U)
      (π : P ≃⋆ₐ[ℂ] A) (σ : R ≃⋆ₐ[ℂ] D),
    let p := fun (a : Q) (b : T) => ∀ ξ, ρ a (W ξ) = W (b ξ)
    (∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
    Dense {ξ | ∃ x ∈ M, ξ = x (V Ω)} ∧ Set.centralizer (Set.centralizer (M : Set T)) = M ∧
    A ≤ M ∧ D ≤ M ∧ Set.centralizer (Set.centralizer (A : Set T)) = A ∧
    (∀ ξ, W (V ξ) = J ξ) ∧ (∀ (x : P) ξ, (π x).1 (V ξ) = V (x.1 ξ)) ∧
    (∀ x : P, p (c x.1) (π x).1) ∧
    (∀ x : R, p (u * c x.1 * star u) (σ x).1) ∧
    (∀ s : Set R, Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = R →
      Set.centralizer (Set.centralizer ((fun x => (σ x).1) '' s : Set T)) = D) ∧
    ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ a : Q, (∀ n, a n ∈ P ∧ ‖a n‖ ≤ ‖x‖ + ε) ∧
      p a x ∧ p (star a) (star x)

private def Claim2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
    let O := E →L[ℂ] E
    ∀ (M L : StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ M, ξ = x Ω} →
    Set.centralizer (Set.centralizer (M : Set O)) = M →
    Set.centralizer (Set.centralizer (L : Set O)) = L → L ≤ M →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B)
      (W : B →ₗᵢ[ℂ] E) (ζ : B) (g : L →⋆ₐ[ℂ] (B →L[ℂ] B)),
    W ζ = Ω ∧ (∀ a, ‖g a‖ = ‖a‖) ∧ (∀ a ξ, a.1 (W ξ) = W (g a ξ)) ∧
    DenseRange (fun a : L => g a ζ) ∧
    ∀ (N : StarSubalgebra ℂ O) (hNL : N ≤ L) (s : Set N),
      Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = N →
      Set.centralizer (Set.centralizer ((fun x : N => g ⟨x.1, hNL x.2⟩) '' s)) =
        Set.range (fun x : N => g ⟨x.1, hNL x.2⟩)

theorem combine : Claim1 → Claim2 → FreeTransfer.Claim3 := by
  intro h1 h2 E U _ _ _ _ _ _ ω hω
  dsimp only
  intro ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hR hu
  obtain ⟨K, _, _, _, M, D₀, A₀, V₀, W₀, π₀, σ₀, htr₀, hcyc₀, hM, hAM, hDM,
    hA₀, hWV₀, hπV, hπ₀, hσ₀, hnormal₀, hMP⟩ :=
    h1 E U ω hω ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hR hu
  let O := K →L[ℂ] K
  let s : Set O := (D₀ : Set O) ∪ A₀
  have hstar : star s ⊆ s := by
    intro x hx
    change star x ∈ s at hx
    rcases hx with hx | hx
    · apply Or.inl
      change x ∈ D₀
      rw [← star_star x]
      exact star_mem hx
    · apply Or.inr
      change x ∈ A₀
      rw [← star_star x]
      exact star_mem hx
  let L₀ := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ s : Set O)
  have hLs : (L₀ : Set O) = Set.centralizer (Set.centralizer s) := by
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.mpr hstar]
  have hL₀ : Set.centralizer (Set.centralizer (L₀ : Set O)) = L₀ := by
    rw [hLs, Set.centralizer_centralizer_centralizer]
  have hAL : A₀ ≤ L₀ := by
    intro x hx
    change x ∈ (L₀ : Set O)
    rw [hLs]
    exact Set.subset_centralizer_centralizer (Or.inr hx)
  have hDL : D₀ ≤ L₀ := by
    intro x hx
    change x ∈ (L₀ : Set O)
    rw [hLs]
    exact Set.subset_centralizer_centralizer (Or.inl hx)
  have hLM : L₀ ≤ M := by
    change (L₀ : Set O) ⊆ M
    rw [hLs, ← hM]
    exact Set.centralizer_subset (Set.centralizer_subset (Set.union_subset hDM hAM))
  have hD₀ : Set.centralizer (Set.centralizer (D₀ : Set O)) = D₀ := by
    have ha : Subtype.val '' (Set.univ : Set R) = (R : Set (E →L[ℂ] E)) := by
      rw [Set.image_univ]
      exact Subtype.range_coe_subtype
    have hb : (fun x : R => (σ₀ x).1) '' (Set.univ : Set R) = (D₀ : Set O) := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (σ₀ y).2
      · intro hx
        exact ⟨σ₀.symm ⟨x, hx⟩, Set.mem_univ _, congrArg Subtype.val (σ₀.apply_symm_apply _)⟩
    have hh := hnormal₀ Set.univ (by rwa [ha])
    rwa [hb] at hh
  have hΩ₀ : ‖V₀ Ω‖ = 1 := by rw [V₀.norm_map, hΩ]
  obtain ⟨B, _, _, _, W₁, ζ, g, hζ, hgn, hact, hcyc', hnormal⟩ :=
    h2 K M L₀ (V₀ Ω) hΩ₀ htr₀ hcyc₀ hM hL₀ hLM
  have hg : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hgn (x - y), map_sub, h, sub_self, norm_zero]
  let incl := fun (N : StarSubalgebra ℂ O) (hN : N ≤ L₀) => N.subtype.codRestrict L₀ (fun x => hN x.2)
  let gA := g.comp (incl A₀ hAL)
  let gD := g.comp (incl D₀ hDL)
  let A := gA.range
  let D := gD.range
  let L := g.range
  let πmap := gA.comp π₀.toStarAlgHom
  let σmap := gD.comp σ₀.toStarAlgHom
  have hπinj : Function.Injective πmap := fun _ _ h =>
    π₀.injective (Subtype.ext (congrArg (fun a : L₀ => (a : O)) (hg h)))
  have hσinj : Function.Injective σmap := fun _ _ h =>
    σ₀.injective (Subtype.ext (congrArg (fun a : L₀ => (a : O)) (hg h)))
  have hπmem (x : P) : πmap x ∈ A := ⟨π₀ x, rfl⟩
  have hσmem (x : R) : σmap x ∈ D := ⟨σ₀ x, rfl⟩
  let π' := πmap.codRestrict A hπmem
  let σ' := σmap.codRestrict D hσmem
  have hπsurj : Function.Surjective π' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨π₀.symm x, Subtype.ext (congrArg gA (π₀.apply_symm_apply x))⟩
  have hσsurj : Function.Surjective σ' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨σ₀.symm x, Subtype.ext (congrArg gD (σ₀.apply_symm_apply x))⟩
  let π := StarAlgEquiv.ofBijective π' ⟨fun _ _ h => hπinj (congrArg Subtype.val h), hπsurj⟩
  let σ := StarAlgEquiv.ofBijective σ' ⟨fun _ _ h => hσinj (congrArg Subtype.val h), hσsurj⟩
  have hVL (x : P) : W₁ (πmap x ζ) = V₀ (x.1 Ω) := by
    change W₁ (g (incl A₀ hAL (π₀ x)) ζ) = V₀ (x.1 Ω)
    rw [← hact, hζ]
    exact hπV x Ω
  have hVr (ξ : E) : V₀ ξ ∈ Set.range W₁ := by
    have hclosed := W₁.isometry.isUniformInducing.isComplete_range.isClosed
    have hclosed' : IsClosed (V₀ ⁻¹' Set.range W₁) := hclosed.preimage V₀.isometry.continuous
    have hsub : {ξ | ∃ x ∈ P, ξ = x Ω} ⊆ V₀ ⁻¹' Set.range W₁ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨πmap ⟨x, hx⟩ ζ, hVL ⟨x, hx⟩⟩
    exact (hclosed'.closure_subset_iff.mpr hsub) (hcyc ξ)
  let V₁ : E →ₗᵢ[ℂ] LinearMap.range W₁.toLinearMap :=
    { toLinearMap := V₀.toLinearMap.codRestrict _ hVr
      norm_map' := V₀.norm_map }
  let V := W₁.equivRange.symm.toLinearIsometry.comp V₁
  have hV (ξ : E) : W₁ (V ξ) = V₀ ξ :=
    congrArg Subtype.val (W₁.equivRange.apply_symm_apply (V₁ ξ))
  have hVζ : V Ω = ζ := W₁.injective ((hV Ω).trans hζ.symm)
  let W := W₀.comp W₁
  have hWA (x : A₀) (ξ : B) : x.1 (W₁ ξ) = W₁ (gA x ξ) := hact (incl A₀ hAL x) ξ
  have hWD (x : D₀) (ξ : B) : x.1 (W₁ ξ) = W₁ (gD x ξ) := hact (incl D₀ hDL x) ξ
  refine ⟨B, ‹_›, ‹_›, ‹_›, L, D, A, V, W, π, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⟪(g x * g y) (V Ω), V Ω⟫_ℂ = ⟪(g y * g x) (V Ω), V Ω⟫_ℂ
    rw [← map_mul, ← map_mul]
    rw [← W₁.inner_map_map, ← W₁.inner_map_map, ← hact, ← hact, hV]
    exact htr₀ _ (hLM x.2) _ (hLM y.2)
  · rw [hVζ]
    apply Dense.mono _ hcyc'
    rintro ξ ⟨a, ha⟩
    exact ⟨g a, ⟨a, rfl⟩, ha.symm⟩
  · let t : Set L₀ := {x | x.1 ∈ s}
    have ht : Subtype.val '' t = s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        rcases hx with hx | hx
        · exact ⟨⟨x, hDL hx⟩, Or.inl hx, rfl⟩
        · exact ⟨⟨x, hAL hx⟩, Or.inr hx, rfl⟩
    have hgt : g '' t = (D : Set (B →L[ℂ] B)) ∪ A := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hy | hy
        · exact Or.inl ⟨⟨y.1, hy⟩, rfl⟩
        · exact Or.inr ⟨⟨y.1, hy⟩, rfl⟩
      · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
        · exact ⟨incl D₀ hDL y, Or.inl y.2, rfl⟩
        · exact ⟨incl A₀ hAL y, Or.inr y.2, rfl⟩
    have hh := hnormal L₀ le_rfl t (by rw [ht, hLs])
    change Set.centralizer (Set.centralizer (g '' t)) = (L : Set (B →L[ℂ] B)) at hh
    rwa [hgt] at hh
  · have hs : Subtype.val '' (Set.univ : Set A₀) = (A₀ : Set O) := by
      rw [Set.image_univ]
      exact Subtype.range_coe_subtype
    have hh := hnormal A₀ hAL Set.univ (by rwa [hs])
    rw [Set.image_univ] at hh
    exact hh
  · intro ξ
    exact (congrArg W₀ (hV ξ)).trans (hWV₀ ξ)
  · intro x ξ
    change ρ (c x.1) (W₀ (W₁ ξ)) = W₀ (W₁ (gA (π₀ x) ξ))
    rw [hπ₀, hWA]
  · intro x ξ
    change ρ (u * c x.1 * star u) (W₀ (W₁ ξ)) = W₀ (W₁ (gD (σ₀ x) ξ))
    rw [hσ₀, hWD]
  · intro t ht
    let t' : Set D₀ := σ₀ '' t
    have ht' : Subtype.val '' t' = (fun x : R => (σ₀ x).1) '' t := by
      rw [Set.image_image]
    have hh := hnormal D₀ hDL t' (by rw [ht', hnormal₀ t ht])
    change Set.centralizer (Set.centralizer (gD '' t')) = (D : Set (B →L[ℂ] B)) at hh
    rwa [Set.image_image] at hh
  · rintro _ ⟨x, rfl⟩ ε hε
    have hn : ‖x.1‖ = ‖g x‖ := by
      exact (hgn x).symm
    obtain ⟨a, ha, ha₁, ha₂⟩ := hMP x.1 (hLM x.2) ε hε
    refine ⟨a, fun n => ⟨(ha n).1, hn ▸ (ha n).2⟩, ?_, ?_⟩
    · intro ξ
      change ρ a (W₀ (W₁ ξ)) = W₀ (W₁ (g x ξ))
      rw [ha₁, hact]
    · intro ξ
      change ρ (star a) (W₀ (W₁ ξ)) = W₀ (W₁ (star (g x) ξ))
      rw [ha₂, ← map_star]
      exact congrArg W₀ (hact (star x) ξ)

end

end FreeWords

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

open scoped InnerProductSpace ENNReal ComplexOrder Topology
open ContinuousLinearMap Filter

noncomputable section

variable {E B U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

private def orbit (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : S →ₗ[ℂ] E where
  toFun x := x.1 Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orbit_invariant (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (x : S) (ξ : (orbit S Ω).range.topologicalClosure) :
    x.1 ξ.1 ∈ (orbit S Ω).range.topologicalClosure := by
  refine (isClosed_closure.preimage x.1.continuous).closure_subset_iff.mpr ?_ ξ.2
  rintro _ ⟨y, rfl⟩
  exact subset_closure ⟨x * y, rfl⟩

private def restriction (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) :
    S →⋆ₐ[ℂ] ((orbit S Ω).range.topologicalClosure →L[ℂ] (orbit S Ω).range.topologicalClosure) where
  toFun x := x.1.restrict (fun ξ hξ => orbit_invariant S Ω x ⟨ξ, hξ⟩)
  map_one' := by ext ξ; rfl
  map_mul' _ _ := by ext ξ; rfl
  map_zero' := by ext ξ; rfl
  map_add' _ _ := by ext ξ; rfl
  commutes' c := by ext ξ; rfl
  map_star' x := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro ξ η
    change ⟪star x.1 ξ.1, η.1⟫_ℂ = ⟪ξ.1, x.1 η.1⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_left]

private def compression (W : B →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) : B →L[ℂ] B :=
  W.toContinuousLinearMap.adjoint.comp (X.comp W.toContinuousLinearMap)

private theorem adjoint_action (W : B →ₗᵢ[ℂ] E) (x : E →L[ℂ] E) (y : B →L[ℂ] B)
    (h : ∀ ξ, star x (W ξ) = W (star y ξ)) (ξ : E) :
    W.toContinuousLinearMap.adjoint (x ξ) = y (W.toContinuousLinearMap.adjoint ξ) := by
  let I := W.toContinuousLinearMap
  have he : (star x).comp I = I.comp (star y) := by ext z; exact h z
  have he' : I.adjoint.comp x = y.comp I.adjoint := by
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using congrArg adjoint he
  exact DFunLike.congr_fun he' ξ

private theorem separating (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hden : DenseRange (orbit M Ω)) {x : E →L[ℂ] E} (hx : x ∈ M) (h : x Ω = 0) : x = 0 := by
  have ht {z : E →L[ℂ] E} (hz : z ∈ M) : ‖star z Ω‖ = ‖z Ω‖ := by
    have he := htr (star z) (star_mem hz) z hz
    have hv (a : E →L[ℂ] E) : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := by
      change ⟪star a (a Ω), Ω⟫_ℂ = _
      rw [star_eq_adjoint, adjoint_inner_left]
    have he' : ⟪star z Ω, star z Ω⟫_ℂ = ⟪z Ω, z Ω⟫_ℂ := by
      calc
        _ = ⟪(star (star z) * star z) Ω, Ω⟫_ℂ := (hv (star z)).symm
        _ = ⟪(star z * z) Ω, Ω⟫_ℂ := by rw [star_star]; exact he.symm
        _ = _ := hv z
    have hh : ‖star z Ω‖ ^ 2 = ‖z Ω‖ ^ 2 := by
      simp only [inner_self_eq_norm_sq_to_K] at he'
      exact_mod_cast he'
    nlinarith [norm_nonneg (star z Ω), norm_nonneg (z Ω)]
  have hs : star x Ω = 0 := by
    apply norm_eq_zero.mp
    rw [ht hx, h, norm_zero]
  ext ξ
  change x ξ = 0
  refine hden.induction_on ξ (isClosed_eq x.continuous continuous_const) fun y => ?_
  change (x * y.1) Ω = 0
  apply norm_eq_zero.mp
  rw [← ht (M.mul_mem hx y.2), star_mul]
  change ‖star y.1 (star x Ω)‖ = 0
  rw [hs, map_zero, norm_zero]

private theorem commutant_cyclic (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (h : ∀ x ∈ M, x Ω = 0 → x = 0)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω) := by
  let N := StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (M : Set (E →L[ℂ] E)) := by
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
  let K := (orbit N Ω).range.topologicalClosure
  letI : CompleteSpace K := (orbit N Ω).range.isClosed_topologicalClosure.completeSpace_coe
  let W : K →ₗᵢ[ℂ] E := K.subtypeₗᵢ
  let Wc := W.toContinuousLinearMap
  let p := Wc.comp Wc.adjoint
  have hW (ζ : K) : Wc.adjoint (W ζ) = ζ := DFunLike.congr_fun W.adjoint_comp_self ζ
  have hpN : p ∈ M := by
    change p ∈ (M : Set (E →L[ℂ] E))
    rw [← hM, ← hN]
    intro x hx
    let y := restriction N Ω ⟨x, hx⟩
    have hx₁ (ζ : K) : x (W ζ) = W (y ζ) := rfl
    have hx₂ (ζ : K) : star x (W ζ) = W (star y ζ) := by
      rw [← map_star]
      rfl
    ext ξ
    change x (W (Wc.adjoint ξ)) = W (Wc.adjoint (x ξ))
    rw [adjoint_action W x y hx₂, hx₁]
  have hΩ : Ω ∈ K := subset_closure ⟨1, rfl⟩
  have hpΩ : p Ω = Ω := congrArg W (hW ⟨Ω, hΩ⟩)
  have he := h (1 - p) (M.sub_mem M.one_mem hpN) (by change Ω - p Ω = 0; rw [hpΩ, sub_self])
  have hp : p = 1 := (sub_eq_zero.mp he).symm
  intro ξ
  have hx : p ξ = ξ := DFunLike.congr_fun hp ξ
  have hmem : p ξ ∈ K := (Wc.adjoint ξ).2
  rwa [hx] at hmem

private theorem dense_from_commutant {M N : StarSubalgebra ℂ (E →L[ℂ] E)} (hNM : N ≤ M) (Ω : E)
    (hM : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω)) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (N : Set (E →L[ℂ] E))) Ω) := by
  refine hM.mono ?_
  rintro ξ ⟨x, rfl⟩
  exact ⟨⟨x.1, StarSubalgebra.centralizer_le ℂ _ _ hNM x.2⟩, rfl⟩

private theorem coe_cent (S : StarSubalgebra ℂ (E →L[ℂ] E)) :
    ((StarSubalgebra.centralizer ℂ (S : Set (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E)) :
      Set (E →L[ℂ] E)) = Set.centralizer (S : Set (E →L[ℂ] E)) := by
  rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]

private theorem inner_star (a : E →L[ℂ] E) (ξ η : E) : ⟪star a ξ, η⟫_ℂ = ⟪ξ, a η⟫_ℂ := by
  rw [star_eq_adjoint, adjoint_inner_left]

private theorem inner_star' (a : E →L[ℂ] E) (ξ η : E) : ⟪ξ, star a η⟫_ℂ = ⟪a ξ, η⟫_ℂ := by
  rw [star_eq_adjoint, adjoint_inner_right]

section Density
open Complex

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def diagOp (n : ℕ) (X : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (fun i => X (w i))
      map_add' := fun w₁ w₂ => by ext i; simp
      map_smul' := fun c w => by ext i; simp }
    ‖X‖
    (fun w => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ ^ 2 ≤ (‖X‖ * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle := X.le_opNorm (w i)
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [norm_nonneg (X (w i)), mul_nonneg (norm_nonneg X) (norm_nonneg (w i))]) hle
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖X‖ * ‖w‖ := mul_nonneg (norm_nonneg X) (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith)

private lemma diagOp_mul (n : ℕ) (X Y : K →L[ℂ] K) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) : diagOp n (1 : K →L[ℂ] K) = 1 := by
  ext w i; rfl

private lemma diagOp_adjoint (n : ℕ) (X : K →L[ℂ] K) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma von_neumann_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z ∈ M, ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin m => K)) := {w | ∃ X ∈ M, w = diagOp m X v_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin m => K)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let P_L : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) := L_sub.starProjection
  have hL_inv : ∀ X ∈ M, ∀ z ∈ L_sub, diagOp m X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp m X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp m X (diagOp m Y v_vec) ∈ L_sub
      have hmul : diagOp m X (diagOp m Y v_vec) = diagOp m (X * Y) v_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, M.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp m X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp m X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hP_comm : ∀ X ∈ M, Commute P_L (diagOp m X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp m X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp m (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp m X) w = diagOp m (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp m X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp m X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp m (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := P_L w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : P_L (diagOp m X q) = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hPq0 : P_L q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hPp : P_L p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hPXp : P_L (diagOp m X p) = diagOp m X p := Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change P_L (diagOp m X w) = diagOp m X (P_L w)
    rw [hw, map_add, map_add, map_add, hPXp, hXq0, add_zero, hPp, hPq0, add_zero]
  let incl : Fin m → (K →L[ℂ] PiLp 2 (fun _ : Fin m => K)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have h1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin m → (PiLp 2 (fun _ : Fin m => K) →L[ℂ] K) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have h1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have h2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let P_ij : Fin m → Fin m → (K →L[ℂ] K) := fun i j => (proj i).comp (P_L.comp (incl j))
  have hP_ij_cent : ∀ i j, P_ij i j ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro i j X hX
    ext x
    have h1 : diagOp m X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        incl, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp m X (P_L (incl j x))) = X (proj i (P_L (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) =>
      f (incl j x)) (hP_comm X hX).eq
    change X (proj i (P_L (incl j x))) = proj i (P_L (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  have hP_entry : ∀ w i, P_L w i = ∑ j : Fin m, P_ij i j (w j) := by
    intro w i
    have hw_sum : w = ∑ j : Fin m, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => K) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hPQ_comm : P_L (diagOp m Q v_vec) = diagOp m Q (P_L v_vec) := by
    ext i
    rw [hP_entry (diagOp m Q v_vec) i]
    change ∑ j : Fin m, P_ij i j (Q (v j)) = Q (P_L v_vec i)
    rw [hP_entry v_vec i, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm := hQ (P_ij i j) (hP_ij_cent i j)
    exact congrArg (fun f : K →L[ℂ] K => f (v j)) hcomm
  have hv_mem : v_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, by simp [diagOp_one]⟩)
  have hQv_mem : diagOp m Q v_vec ∈ L_sub := by
    rw [← Submodule.starProjection_eq_self_iff]
    rw [hPQ_comm, Submodule.starProjection_eq_self_iff.mpr hv_mem]
  
  have hspan_eq : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin m => K))) = L_gen := by
    apply le_antisymm
    · intro w hw
      refine Submodule.span_induction (fun z hz => hz) ⟨0, M.zero_mem, by ext i; simp [diagOp]⟩ ?_ ?_ hw
      · rintro _ _ _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨X + Y, M.add_mem hX hY, by ext i; simp [diagOp]⟩
      · rintro c _ _ ⟨X, hX, rfl⟩
        exact ⟨c • X, M.smul_mem hX c, by ext i; simp [diagOp]⟩
    · exact Submodule.subset_span
  have hQv_cl : diagOp m Q v_vec ∈ closure L_gen := by
    change diagOp m Q v_vec ∈ closure (Submodule.span ℂ L_gen : Set _) at hQv_mem
    rwa [hspan_eq] at hQv_mem
  rw [Metric.mem_closure_iff] at hQv_cl
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hdist⟩ := hQv_cl δ hδ
  refine ⟨Z, hZ, fun i => ?_⟩
  have hle : ‖Z (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m Z v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖Z (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m Z v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖Z (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist

private lemma selfAdjoint_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (hQsa : IsSelfAdjoint Q)
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ M, IsSelfAdjoint X ∧ ∀ i : Fin m, ‖X (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_sa : Set (PiLp 2 (fun _ : Fin m => K)) :=
    {w | ∃ X ∈ M, IsSelfAdjoint X ∧ w = diagOp m X v_vec}
  have hL_conv : Convex ℝ (closure L_sa) := by
    have hc : Convex ℝ L_sa := by
      rintro _ ⟨X, hX, hXsa, rfl⟩ _ ⟨Y, hY, hYsa, rfl⟩ a b _ _ _
      refine ⟨(a : ℂ) • X + (b : ℂ) • Y, M.add_mem (M.smul_mem hX _) (M.smul_mem hY _), ?_, ?_⟩
      · change star ((a : ℂ) • X + (b : ℂ) • Y) = (a : ℂ) • X + (b : ℂ) • Y
        rw [star_add, star_smul, star_smul, hXsa.star_eq, hYsa.star_eq]; simp
      · ext i; simp [diagOp, Complex.real_smul]
    exact hc.closure
  have hQv_mem : diagOp m Q v_vec ∈ closure L_sa := by
    by_contra hnot
    obtain ⟨f, u, hfu, hfQ⟩ :=
      geometric_hahn_banach_closed_point hL_conv isClosed_closure hnot
    have hf0 : ∀ z ∈ L_sa, f z = 0 := by
      intro z hz
      by_contra hfz
      have hscale : ∀ t : ℝ, t • z ∈ L_sa := by
        intro t
        rcases hz with ⟨X, hX, hXsa, rfl⟩
        refine ⟨(t : ℂ) • X, M.smul_mem hX _, ?_, by ext i; simp [diagOp, Complex.real_smul]⟩
        change star ((t : ℂ) • X) = (t : ℂ) • X
        rw [star_smul, hXsa.star_eq]; simp
      set t : ℝ := (u + 1) / f z
      have h1 := hfu (t • z) (subset_closure (hscale t))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at h1
      linarith
    have h0_mem : (0 : PiLp 2 (fun _ : Fin m => K)) ∈ L_sa :=
      ⟨0, M.zero_mem, IsSelfAdjoint.zero _, by ext i; simp [diagOp]⟩
    have hu_pos : 0 < u := by have := hfu 0 (subset_closure h0_mem); rwa [map_zero] at this
    have hfQ_pos : 0 < f (diagOp m Q v_vec) := lt_trans hu_pos hfQ
    
    let fC : StrongDual ℂ (PiLp 2 (fun _ : Fin m => K)) :=
      LinearMap.mkContinuous
        { toFun := fun z => ((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)
          map_add' := fun z₁ z₂ => by simp [map_add]; ring
          map_smul' := fun c z => by
            have hI : Complex.I • (Complex.I • z) = -z := by
              rw [smul_smul, Complex.I_mul_I, neg_one_smul]
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            have hreal : ∀ (r : ℝ) (x : PiLp 2 (fun _ : Fin m => K)), (r : ℂ) • x = r • x :=
              fun r x => by rw [← Complex.coe_algebraMap, algebraMap_smul]
            have hcz : c • z = c.re • z + c.im • (Complex.I • z) := by
              conv_lhs => rw [hc]
              rw [add_smul, mul_smul, hreal, hreal]
            have hIcz : Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
              rw [hcz, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, hI, smul_neg,
                sub_eq_add_neg]
            change ((f (c • z) : ℝ) : ℂ) - Complex.I * ((f (Complex.I • (c • z)) : ℝ) : ℂ) =
              c * (((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ))
            rw [hIcz, hcz, map_add, map_sub,
              f.map_smul c.re z, f.map_smul c.im (Complex.I • z),
              f.map_smul c.re (Complex.I • z), f.map_smul c.im z]
            simp only [smul_eq_mul]
            apply Complex.ext <;> simp <;> ring }
        (2 * ‖f‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ‖((f z : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            simpa using f.le_opNorm z
          have h2 : ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
            have := f.le_opNorm (Complex.I • z)
            simpa [norm_smul] using this
          calc ‖((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖
              ≤ ‖((f z : ℝ) : ℂ)‖ + ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖f‖ * ‖z‖ + ‖f‖ * ‖z‖ := add_le_add h1 h2
            _ = 2 * ‖f‖ * ‖z‖ := by ring)
    set w : PiLp 2 (fun _ : Fin m => K) := (InnerProductSpace.toDual ℂ _).symm fC
    have hf_re : ∀ z, f z = (⟪w, z⟫_ℂ).re := by
      intro z
      have h1 : ⟪w, z⟫_ℂ = fC z := InnerProductSpace.toDual_symm_apply
      rw [h1]
      simp [fC]
    
    have hZ_zero : ∀ Z ∈ M,
        (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re = 0 := by
      intro Z hZ
      have hZsa : IsSelfAdjoint (Z + star Z) := by
        change star (Z + star Z) = Z + star Z
        rw [star_add, star_star, add_comm]
      have hZstar : star Z ∈ M := star_mem (s := M) hZ
      have h0 := hf0 (diagOp m (Z + star Z) v_vec) ⟨Z + star Z, M.add_mem hZ hZstar, hZsa, rfl⟩
      rw [hf_re, PiLp.inner_apply] at h0
      have hsum : ∑ i : Fin m, ⟪w i, (Z + star Z) (v i)⟫_ℂ =
          ∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [add_apply, inner_add_right]
        congr 1
        exact adjoint_inner_right Z (w i) (v i)
      rw [← hsum]; exact h0
    
    let vw : Fin (m + m) → K := fun j =>
      if hj : j.val < m then v ⟨j.val, hj⟩ else w ⟨j.val - m, by omega⟩
    have hQ_zero : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re = 0 := by
      by_contra hne
      set ε : ℝ := |(∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re|
      have hε : 0 < ε := abs_pos.mpr hne
      set M_norm : ℝ := 1 + ∑ i : Fin m, (‖w i‖ + ‖v i‖)
      have hMn : 0 < M_norm := by
        have : 0 ≤ ∑ i : Fin m, (‖w i‖ + ‖v i‖) :=
          Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      obtain ⟨Z, hZ, hZapprox⟩ := von_neumann_sot_dense M hQ vw (div_pos hε hMn)
      have hZv : ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨i.val, by omega⟩
        simpa [vw, i.isLt] using this
      have hZw : ∀ i : Fin m, ‖Z (w i) - Q (w i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨m + i.val, by omega⟩
        have hnotlt : ¬ (m + i.val < m) := by omega
        simpa [vw, hnotlt] using this
      have hdiff : |(∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re -
          (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re| < ε := by
        have hsub : (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)) -
            (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)) =
            ∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [inner_sub_right, inner_sub_left]; ring
        rw [← Complex.sub_re, hsub]
        have hle1 : |(∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)).re| ≤
            ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hle2 : ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ ≤
            (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have ha : ‖⟪w i, Z (v i) - Q (v i)⟫_ℂ‖ ≤ ‖w i‖ * (ε / M_norm) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hZv i).le (norm_nonneg _))
          have hb : ‖⟪Z (w i) - Q (w i), v i⟫_ℂ‖ ≤ ‖v i‖ * (ε / M_norm) := by
            have := (norm_inner_le_norm (𝕜 := ℂ) (Z (w i) - Q (w i)) (v i)).trans
              (mul_le_mul_of_nonneg_right (hZw i).le (norm_nonneg _))
            linarith
          exact (norm_add_le _ _).trans (by linarith)
        have hlt3 : (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hMn]
          have : ∑ i : Fin m, (‖w i‖ + ‖v i‖) < M_norm := by dsimp only [M_norm]; linarith
          nlinarith
        linarith
      rw [hZ_zero Z hZ, zero_sub, abs_neg] at hdiff
      exact lt_irrefl ε hdiff
    have hQ_double : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re =
        2 * f (diagOp m Q v_vec) := by
      rw [hf_re, PiLp.inner_apply]
      have hsum : ∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ) =
          (2 : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hsym : ⟪Q (w i), v i⟫_ℂ = ⟪w i, Q (v i)⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint Q = Q := hQsa
          rw [← adjoint_inner_right, hsa]
        rw [hsym]; ring
      rw [hsum]
      change (((2 : ℝ) : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ).re = _
      rw [Complex.re_ofReal_mul]
      rfl
    linarith
  rw [Metric.mem_closure_iff] at hQv_mem
  obtain ⟨_, ⟨X, hX, hXsa, rfl⟩, hdist⟩ := hQv_mem δ hδ
  refine ⟨X, hX, hXsa, fun i => ?_⟩
  have hle : ‖X (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m X v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖X (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m X v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖X (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist

end Density

private theorem unit_one_add (a : E →L[ℂ] E) : IsUnit (1 + star a * a) := by
  have h : (1 : E →L[ℂ] E) ≤ 1 + star a * a := le_add_of_nonneg_right (star_mul_self_nonneg a)
  exact CStarAlgebra.isUnit_of_le 1 h

private theorem two_norm_le (a : E →L[ℂ] E) (ζ : E) :
    2 * ‖a ζ‖ ≤ ‖(1 + star a * a) ζ‖ := by
  change 2 * ‖a ζ‖ ≤ ‖ζ + star a (a ζ)‖
  have h1 := norm_add_sq (𝕜 := ℂ) ζ (star a (a ζ))
  have h2 := norm_sub_sq (𝕜 := ℂ) ζ (star a (a ζ))
  rw [inner_star', inner_self_eq_norm_sq] at h1 h2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖ζ - star a (a ζ)‖]

private theorem double_norm_le (a : E →L[ℂ] E) (ζ : E) :
    ‖star a (a ζ)‖ ≤ ‖(1 + star a * a) ζ‖ := by
  change _ ≤ ‖ζ + star a (a ζ)‖
  have h1 := norm_add_sq (𝕜 := ℂ) ζ (star a (a ζ))
  rw [inner_star', inner_self_eq_norm_sq] at h1
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖ζ‖, sq_nonneg ‖a ζ‖]

private theorem surj_unit {x : E →L[ℂ] E} (h : IsUnit x) (ξ : E) : ∃ ζ, x ζ = ξ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹.1 ξ, DFunLike.congr_fun u.mul_inv ξ⟩

private theorem contr_of_rel {a c : E →L[ℂ] E} (h : c * (1 + star a * a) = (2 : ℂ) • a) :
    ‖c‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro ξ
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add a) ξ
  have h' : c ((1 + star a * a) ζ) = (2 : ℂ) • a ζ := DFunLike.congr_fun h ζ
  rw [h', one_mul, norm_smul]
  simpa using two_norm_le a ζ

private theorem cb_bound {a c : E →L[ℂ] E} (h : c * (1 + star a * a) = (2 : ℂ) • a) (η : E) :
    ‖c (star a η)‖ ≤ 2 * ‖η‖ := by
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add (star a)) η
  have h' : c ((1 + star a * a) (star a ζ)) = (2 : ℂ) • a (star a ζ) :=
    DFunLike.congr_fun h (star a ζ)
  have he : star a ((1 + star (star a) * star a) ζ) = (1 + star a * a) (star a ζ) := by
    rw [star_star]
    change star a (ζ + a (star a ζ)) = star a ζ + star a (a (star a ζ))
    rw [map_add]
  rw [he, h', norm_smul]
  have := double_norm_le (star a) ζ
  rw [star_star] at this ⊢
  simpa using this

private theorem inv_mem (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    (u : (E →L[ℂ] E)ˣ) (hu : u.1 ∈ N) : (u⁻¹).1 ∈ N := by
  change (u⁻¹).1 ∈ (N : Set (E →L[ℂ] E))
  rw [← hN]
  intro z hz
  have h : Commute z u.1 := (hz _ hu).symm
  exact h.units_inv_right

private theorem exists_rational (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    {a : E →L[ℂ] E} (ha : a ∈ N) : ∃ c ∈ N, c * (1 + star a * a) = (2 : ℂ) • a := by
  obtain ⟨u, hu⟩ := unit_one_add a
  have hm : u.1 ∈ N := hu ▸ add_mem (one_mem N) (mul_mem (star_mem ha) ha)
  refine ⟨(2 : ℂ) • (a * (u⁻¹).1), N.smul_mem (N.mul_mem ha (inv_mem N hN u hm)) _, ?_⟩
  rw [← hu, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

private theorem rational_diff {b c y x : E →L[ℂ] E}
    (h : c * (1 + star b * b) = (2 : ℂ) • b) (hx : x * (1 + star y * y) = (2 : ℂ) • y) (ζ : E) :
    ‖c ((1 + star y * y) ζ) - x ((1 + star y * y) ζ)‖ ≤
      4 * ‖b ζ - y ζ‖ + ‖star b (y ζ) - star y (y ζ)‖ := by
  have h' : c (ζ + star b (b ζ)) = (2 : ℂ) • b ζ := DFunLike.congr_fun h ζ
  have hx' : x ((1 + star y * y) ζ) = (2 : ℂ) • y ζ := DFunLike.congr_fun hx ζ
  have he : c ((1 + star y * y) ζ) - x ((1 + star y * y) ζ) =
      (2 : ℂ) • (b ζ - y ζ) - c (star b (y ζ) - star y (y ζ)) - c (star b (b ζ - y ζ)) := by
    rw [hx']
    change c (ζ + star y (y ζ)) - _ = _
    rw [smul_sub, ← h']
    simp only [map_add, map_sub]
    abel
  rw [he]
  have h1 : ‖(2 : ℂ) • (b ζ - y ζ)‖ = 2 * ‖b ζ - y ζ‖ := by rw [norm_smul]; simp
  have h2 : ‖c (star b (y ζ) - star y (y ζ))‖ ≤ ‖star b (y ζ) - star y (y ζ)‖ := by
    simpa using c.le_of_opNorm_le (contr_of_rel h) (star b (y ζ) - star y (y ζ))
  have h3 := cb_bound h (b ζ - y ζ)
  have h4 := norm_sub_le ((2 : ℂ) • (b ζ - y ζ) - c (star b (y ζ) - star y (y ζ)))
    (c (star b (b ζ - y ζ)))
  have h5 := norm_sub_le ((2 : ℂ) • (b ζ - y ζ)) (c (star b (y ζ) - star y (y ζ)))
  linarith

private theorem exists_inverse_rational (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    {x : E →L[ℂ] E} (hx : x ∈ N) (hn : ‖x‖ ≤ 1) :
    ∃ y ∈ N, x * (1 + star y * y) = (2 : ℂ) • y := by
  let q := 1 - star x * x
  have hq : 0 ≤ q := by
    have h1 : star x * x ≤ algebraMap ℝ (E →L[ℂ] E) (‖x‖ ^ 2) :=
      CStarAlgebra.star_mul_le_algebraMap_norm_sq
    have h2 : algebraMap ℝ (E →L[ℂ] E) (‖x‖ ^ 2) ≤ algebraMap ℝ (E →L[ℂ] E) 1 :=
      algebraMap_mono _ (by nlinarith [norm_nonneg x])
    rw [map_one] at h2
    exact sub_nonneg.mpr (h1.trans h2)
  let r := CFC.sqrt q
  have hr : r * r = q := by simpa only [pow_two] using CFC.sq_sqrt q hq
  have hr0 : 0 ≤ r := CFC.sqrt_nonneg q
  have hrs : star r = r := hr0.star_eq
  have hqN : q ∈ N := sub_mem (one_mem N) (mul_mem (star_mem hx) hx)
  have hrN : r ∈ N := by
    change r ∈ (N : Set (E →L[ℂ] E))
    rw [← hN]
    intro z hz
    have hh : Commute q z := hz _ hqN
    have : Commute (CFC.sqrt q) z := by
      rw [CFC.sqrt_eq_cfc]
      exact hh.cfc_nnreal _
    exact this.symm
  have hu : IsUnit (1 + r) := CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hr0)
  obtain ⟨u, hu⟩ := hu
  have huN : u.1 ∈ N := hu ▸ N.add_mem N.one_mem hrN
  have hus : star (u⁻¹).1 = (u⁻¹).1 := by
    have : star u = u := Units.ext (by rw [Units.coe_star, hu, star_add, star_one, hrs])
    rw [← Units.coe_star, star_inv, this]
  let t := (u⁻¹).1
  have ht1 : t * (1 + r) = 1 := hu ▸ u.inv_mul
  have ht2 : (1 + r) * t = 1 := hu ▸ u.mul_inv
  refine ⟨x * t, N.mul_mem hx (inv_mem N hN u huN), ?_⟩
  have hxx : star x * x = (1 + r) * (1 - r) := by
    have : star x * x = 1 - r * r := by rw [hr]; simp only [q]; abel
    rw [this]; noncomm_ring
  have hxx' : star x * x = (1 - r) * (1 + r) := by rw [hxx]; noncomm_ring
  have hyy : star (x * t) * (x * t) = t * (1 - r) := by
    rw [star_mul, show star t = t from hus]
    calc t * star x * (x * t) = t * (star x * x) * t := by noncomm_ring
      _ = t * (1 - r) * ((1 + r) * t) := by rw [hxx']; noncomm_ring
      _ = _ := by rw [ht2, mul_one]
  have : 1 + t * (1 - r) = (2 : ℂ) • t := by
    calc 1 + t * (1 - r) = t * (1 + r) + t * (1 - r) := by rw [ht1]
      _ = _ := by rw [two_smul]; noncomm_ring
  rw [hyy, this, mul_smul_comm]

private theorem strong_star_approx (M : StarSubalgebra ℂ (E →L[ℂ] E)) {y : E →L[ℂ] E}
    (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) (ζ ξ : E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ M, ‖b ζ - y ζ‖ < δ ∧ ‖star b ξ - star y ξ‖ < δ := by
  let N := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) := by
    rw [coe_cent, coe_cent]
  have hyN : y ∈ N := by change y ∈ (N : Set _); rwa [hN]
  let h := (2⁻¹ : ℂ) • (y + star y)
  let g := (2⁻¹ * Complex.I : ℂ) • (star y - y)
  have hhN : h ∈ N := N.smul_mem (add_mem hyN (star_mem hyN)) _
  have hgN : g ∈ N := N.smul_mem (sub_mem (star_mem hyN) hyN) _
  have hhs : IsSelfAdjoint h := by
    change star h = h
    simp only [h, star_smul, star_add, star_star]
    rw [add_comm]; simp
  have hgs : IsSelfAdjoint g := by
    change star g = g
    simp only [g, star_smul, star_sub, star_star, star_mul]
    rw [← neg_sub (star y) y, smul_neg, ← neg_smul]
    congr 1; simp [mul_comm]
  have hyd : y = h + Complex.I • g := by
    simp only [h, g, smul_smul]
    rw [show Complex.I * (2⁻¹ * Complex.I) = -2⁻¹ by
      rw [mul_left_comm, Complex.I_mul_I]; ring]
    module
  have hysd : star y = h - Complex.I • g := by
    have h1 : star (Complex.I • g) = -(Complex.I • g) := by
      rw [star_smul, hgs.star_eq]; simp
    have h2 := congrArg star hyd
    rwa [star_add, h1, hhs.star_eq, ← sub_eq_add_neg] at h2
  obtain ⟨h', hh'M, hh's, hh'⟩ := selfAdjoint_sot_dense M (hN ▸ (show h ∈ (N : Set _) from hhN)) hhs ![ζ, ξ] (half_pos hδ)
  obtain ⟨g', hg'M, hg's, hg'⟩ := selfAdjoint_sot_dense M (hN ▸ (show g ∈ (N : Set _) from hgN)) hgs ![ζ, ξ] (half_pos hδ)
  have h0 := hh' 0; have h1 := hh' 1; have g0 := hg' 0; have g1 := hg' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 g0 g1
  have hbs : star (h' + Complex.I • g') = h' - Complex.I • g' := by
    rw [star_add, star_smul, hh's.star_eq, hg's.star_eq]; simp [sub_eq_add_neg]
  refine ⟨h' + Complex.I • g', M.add_mem hh'M (M.smul_mem hg'M _), ?_, ?_⟩
  · have : (h' + Complex.I • g') ζ - y ζ = (h' ζ - h ζ) + Complex.I • (g' ζ - g ζ) := by
      rw [hyd]
      change h' ζ + Complex.I • g' ζ - (h ζ + Complex.I • g ζ) = _
      module
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]; linarith
  · have : star (h' + Complex.I • g') ξ - star y ξ = (h' ξ - h ξ) - Complex.I • (g' ξ - g ξ) := by
      rw [hbs, hysd]
      change h' ξ - Complex.I • g' ξ - (h ξ - Complex.I • g ξ) = _
      module
    rw [this]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]; linarith

private theorem rational_approx (M : StarSubalgebra ℂ (E →L[ℂ] E)) {x : E →L[ℂ] E}
    (hx : x ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) (hn : ‖x‖ ≤ 1) (Ω : E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ M, ∀ c : E →L[ℂ] E, c * (1 + star b * b) = (2 : ℂ) • b → ‖c Ω - x Ω‖ < δ := by
  let N := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) := by
    rw [coe_cent, coe_cent]
  have hNN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N := by
    rw [hN, Set.centralizer_centralizer_centralizer]
  obtain ⟨y, hyN, hxy⟩ := exists_inverse_rational N hNN (by change x ∈ (N : Set _); rwa [hN]) hn
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add y) Ω
  obtain ⟨b, hb, h1, h2⟩ := strong_star_approx M (hN ▸ (show y ∈ (N : Set _) from hyN)) ζ (y ζ)
    (show 0 < δ / 5 by positivity)
  refine ⟨b, hb, fun c hc => ?_⟩
  have := rational_diff hc hxy ζ
  linarith

private theorem trace_bicommutant (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {x y : E →L[ℂ] E}
    (hx : x ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))))
    (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) :
    ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ := by
  have key {y : E →L[ℂ] E} (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))))
      (x : E →L[ℂ] E) (h : ∀ z ∈ M, ⟪(x * z) Ω, Ω⟫_ℂ = ⟪(z * x) Ω, Ω⟫_ℂ) :
      ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ := by
    have hz (n : ℕ) : ∃ z ∈ M, ∀ i : Fin 2, ‖z ((![Ω, x Ω] : Fin 2 → E) i) - y ((![Ω, x Ω] : Fin 2 → E) i)‖ < 1 / ((n : ℝ) + 1) :=
      von_neumann_sot_dense M hy _ (by positivity)
    choose z hzM hz using hz
    have hl (i : Fin 2) : Tendsto (fun n => z n ((![Ω, x Ω] : Fin 2 → E) i)) atTop (𝓝 (y ((![Ω, x Ω] : Fin 2 → E) i))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hz n i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Tendsto (fun n => z n Ω) atTop (𝓝 (y Ω)) := hl 0
    have h1 : Tendsto (fun n => z n (x Ω)) atTop (𝓝 (y (x Ω))) := hl 1
    have a0 : Tendsto (fun n => ⟪x (z n Ω), Ω⟫_ℂ) atTop (𝓝 ⟪x (y Ω), Ω⟫_ℂ) :=
      ((x.continuous.tendsto _).comp h0).inner tendsto_const_nhds
    have a1 : Tendsto (fun n => ⟪z n (x Ω), Ω⟫_ℂ) atTop (𝓝 ⟪y (x Ω), Ω⟫_ℂ) :=
      h1.inner tendsto_const_nhds
    exact tendsto_nhds_unique (a0.congr fun n => h (z n) (hzM n)) a1
  exact key hy x fun z hz => (key hx z fun w hw => htr z hz w hw).symm

private theorem norm_commuting (V : B →L[ℂ] E) (T : B →L[ℂ] B)
    (h : Commute (V.adjoint.comp V) T) (ξ : B) : ‖V (T ξ)‖ ≤ ‖T‖ * ‖V ξ‖ := by
  let A := V.adjoint.comp V
  have hpos : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self V)
  let R := CFC.sqrt A
  have hR : R * R = A := by simpa only [pow_two] using CFC.sq_sqrt A hpos
  have hRs : star R = R := (CFC.sqrt_nonneg A).star_eq
  have hRT : Commute R T := by
    have hh : Commute A T := h
    change Commute (CFC.sqrt A) T
    rw [CFC.sqrt_eq_cfc]
    exact hh.cfc_nnreal _
  have hnorm (z : B) : ‖V z‖ = ‖R z‖ := by
    have he : ⟪A z, z⟫_ℂ = ⟪V z, V z⟫_ℂ := adjoint_inner_left V z (V z)
    have he' : ⟪A z, z⟫_ℂ = ⟪R z, R z⟫_ℂ := by
      rw [← hR]
      change ⟪R (R z), z⟫_ℂ = ⟪R z, R z⟫_ℂ
      have ha : R.adjoint = R := hRs
      simpa only [ha] using adjoint_inner_left R z (R z)
    have hsq : ‖V z‖ ^ 2 = ‖R z‖ ^ 2 := by
      have heq := he.symm.trans he'
      simp only [inner_self_eq_norm_sq_to_K] at heq
      exact_mod_cast heq
    nlinarith [norm_nonneg (V z), norm_nonneg (R z)]
  have hRTξ : R (T ξ) = T (R ξ) := DFunLike.congr_fun hRT.eq ξ
  rw [hnorm (T ξ), hnorm ξ, hRTξ]
  exact T.le_opNorm _

private theorem normal_transport (R : StarSubalgebra ℂ (E →L[ℂ] E)) (σ : R →⋆ₐ[ℂ] (B →L[ℂ] B))
    (T₀ : E →L[ℂ] B) (hT : ∀ (x : R) ξ, T₀ (x.1 ξ) = σ x (T₀ ξ)) (Ω : E)
    (hΩ : T₀.adjoint (T₀ Ω) = Ω)
    (hE : DenseRange (orbit (StarSubalgebra.centralizer ℂ (R : Set (E →L[ℂ] E))) Ω))
    (C : Set (B →L[ℂ] B)) (hC : ∀ y ∈ C, ∀ x : R, σ x * y = y * σ x)
    (hB : Dense {ξ | ∃ y ∈ C, ξ = y (T₀ Ω)}) (s : Set R)
    (hs : Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) = R) :
    Set.centralizer (Set.centralizer ((fun x => σ x) '' s)) = Set.range (fun x : R => σ x) := by
  let N := StarSubalgebra.centralizer ℂ (R : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (R : Set (E →L[ℂ] E)) := by
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
  have hN' : (N : Set (E →L[ℂ] E)) = Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E)) := by
    rw [hN, ← hs, Set.centralizer_centralizer_centralizer]
  have hTa (x : R) (η : B) : T₀.adjoint (σ x η) = x.1 (T₀.adjoint η) := by
    apply ext_inner_right ℂ
    intro ξ
    rw [adjoint_inner_left, ← inner_star', ← map_star, ← hT, ← adjoint_inner_left]
    exact (inner_star' x.1 (T₀.adjoint η) ξ)
  ext S
  constructor
  · intro hS
    have hcom (Z : N) : Commute ((Z.1.comp T₀.adjoint).adjoint.comp (Z.1.comp T₀.adjoint)) S := by
      refine hS _ ?_
      rintro _ ⟨x, _, rfl⟩
      have hZ := fun ξ => DFunLike.congr_fun
        ((hN ▸ (show star Z.1 * Z.1 ∈ (N : Set (E →L[ℂ] E)) from mul_mem (star_mem Z.2) Z.2) :
          star Z.1 * Z.1 ∈ Set.centralizer (R : Set (E →L[ℂ] E))) x.1 x.2) ξ
      rw [adjoint_comp, adjoint_adjoint]
      ext η
      change σ x (T₀ (star Z.1 (Z.1 (T₀.adjoint η)))) = T₀ (star Z.1 (Z.1 (T₀.adjoint (σ x η))))
      rw [hTa, ← hT]
      exact congrArg T₀ (hZ (T₀.adjoint η))
    let F := (orbit N (T₀.adjoint (S (T₀ Ω)))).extendOfNorm (orbit N Ω)
    have hbound (Z : N) : ‖Z.1 (T₀.adjoint (S (T₀ Ω)))‖ ≤ ‖S‖ * ‖Z.1 Ω‖ := by
      have := norm_commuting (Z.1.comp T₀.adjoint) S (hcom Z) (T₀ Ω)
      change _ ≤ ‖S‖ * ‖Z.1 (T₀.adjoint (T₀ Ω))‖ at this
      rwa [hΩ] at this
    have hF (X : N) : F (X.1 Ω) = X.1 (T₀.adjoint (S (T₀ Ω))) :=
      LinearMap.extendOfNorm_eq hE ⟨‖S‖, hbound⟩ X
    have hFR : F ∈ R := by
      change F ∈ (R : Set _)
      rw [← hs, ← hN']
      intro X hX
      ext ξ
      refine hE.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
      change X (F (a.1 Ω)) = F ((X * a.1) Ω)
      rw [hF a, hF (⟨X * a.1, N.mul_mem hX a.2⟩ : N)]
      rfl
    refine ⟨⟨F, hFR⟩, ?_⟩
    have h1 : σ ⟨F, hFR⟩ (T₀ Ω) = S (T₀ Ω) := by
      rw [← hT]
      change T₀ (F ((1 : N).1 Ω)) = _
      rw [hF]
      have := DFunLike.congr_fun (hcom 1).eq (T₀ Ω)
      rw [adjoint_comp, adjoint_adjoint] at this
      change T₀ (star (1 : N).1 ((1 : N).1 (T₀.adjoint (S (T₀ Ω))))) =
        S (T₀ (star (1 : N).1 ((1 : N).1 (T₀.adjoint (T₀ Ω))))) at this
      rw [hΩ] at this
      simpa using this
    apply ContinuousLinearMap.ext
    intro ξ
    have hcl : IsClosed {ξ | σ ⟨F, hFR⟩ ξ = S ξ} :=
      isClosed_eq (σ ⟨F, hFR⟩).continuous S.continuous
    refine hcl.closure_subset_iff.mpr ?_ (hB ξ)
    rintro _ ⟨y, hy, rfl⟩
    have a := DFunLike.congr_fun (hC y hy ⟨F, hFR⟩) (T₀ Ω)
    have b := DFunLike.congr_fun (hS y (by rintro _ ⟨x, _, rfl⟩; exact hC y hy x)) (T₀ Ω)
    change σ ⟨F, hFR⟩ (y (T₀ Ω)) = S (y (T₀ Ω))
    change σ ⟨F, hFR⟩ (y (T₀ Ω)) = y (σ ⟨F, hFR⟩ (T₀ Ω)) at a
    change y (S (T₀ Ω)) = S (y (T₀ Ω)) at b
    rw [a, h1, b]
  · rintro ⟨x, rfl⟩ Y hY
    have key (y z : B →L[ℂ] B) (hy : y ∈ C) (hz : z ∈ C) :
        ⟪(Y * σ x - σ x * Y) (y (T₀ Ω)), z (T₀ Ω)⟫_ℂ = 0 := by
      let G : E →L[ℂ] E := (z.comp T₀).adjoint.comp (Y.comp (y.comp T₀))
      have hza (r : R) (η : B) : (z.comp T₀).adjoint (σ r η) = r.1 ((z.comp T₀).adjoint η) := by
        apply ext_inner_right ℂ
        intro ξ
        rw [adjoint_inner_left, ← inner_star' (E := B), ← map_star]
        have hh : σ (star r) (z (T₀ ξ)) = z (T₀ ((star r).1 ξ)) := by
          rw [hT]; exact DFunLike.congr_fun (hC z hz (star r)) (T₀ ξ)
        change ⟪η, σ (star r) (z (T₀ ξ))⟫_ℂ = _
        rw [hh]
        change ⟪η, (z.comp T₀) ((star r).1 ξ)⟫_ℂ = _
        rw [← adjoint_inner_left]
        exact inner_star' r.1 _ ξ
      have hyT (r : R) (ξ : E) : y (T₀ (r.1 ξ)) = σ r (y (T₀ ξ)) := by
        rw [hT]; exact (DFunLike.congr_fun (hC y hy r) (T₀ ξ)).symm
      have hG : G ∈ Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E)) := by
        rintro _ ⟨r, hr, rfl⟩
        ext ξ
        change r.1 ((z.comp T₀).adjoint (Y (y (T₀ ξ)))) = (z.comp T₀).adjoint (Y (y (T₀ (r.1 ξ))))
        rw [hyT, ← hza]
        exact congrArg _ (DFunLike.congr_fun (hY _ ⟨r, hr, rfl⟩) (y (T₀ ξ)))
      have hx : x.1 ∈ Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) := by
        rw [hs]; exact x.2
      have hh := DFunLike.congr_fun (hx G hG) Ω
      change (z.comp T₀).adjoint (Y (y (T₀ (x.1 Ω)))) = x.1 ((z.comp T₀).adjoint (Y (y (T₀ Ω)))) at hh
      rw [hyT, ← hza] at hh
      have h2 := congrArg (fun v => ⟪v, Ω⟫_ℂ) hh
      simp only [adjoint_inner_left] at h2
      change ⟪Y (σ x (y (T₀ Ω))) - σ x (Y (y (T₀ Ω))), z (T₀ Ω)⟫_ℂ = 0
      rw [inner_sub_left]
      exact sub_eq_zero.mpr h2
    have h0 : Y * σ x - σ x * Y = 0 := by
      ext ξ
      change (Y * σ x - σ x * Y) ξ = 0
      have hcl : IsClosed {ξ | (Y * σ x - σ x * Y) ξ = 0} :=
        isClosed_eq (Y * σ x - σ x * Y).continuous continuous_const
      refine hcl.closure_subset_iff.mpr ?_ (hB ξ)
      rintro _ ⟨y, hy, rfl⟩
      apply hB.eq_zero_of_inner_left (𝕜 := ℂ)
      rintro _ ⟨z, hz, rfl⟩
      exact key y z hy hz
    exact sub_eq_zero.mp h0

private instance opBounded : IsBoundedSMul ℂ (E →L[ℂ] E) := NormedSpace.toIsBoundedSMul

set_option synthInstance.maxHeartbeats 400000 in
private instance seqAction : DistribMulAction ℂ (lp (fun _ : ℕ => E →L[ℂ] E) ∞) := inferInstance

private instance seqSMul : SMul ℂ (lp (fun _ : ℕ => E →L[ℂ] E) ∞) := seqAction.toSMul

private theorem act_star (W : B →ₗᵢ[ℂ] U) (T : U →L[ℂ] U) :
    compression W (star T) = star (compression W T) := by
  simp only [compression, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private theorem limit_action (ω : Ultrafilter ℕ)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ))
    (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (x : E →L[ℂ] E) (ha : ∀ n, a n = x) (ξ : E) :
    ρ a (J ξ) = J (x ξ) := by
  have h1 (b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (y : E →L[ℂ] E) (hb : ∀ n, b n = y) (η : E) :
      ⟪ρ b (J ξ), J η⟫_ℂ = ⟪y ξ, η⟫_ℂ :=
    tendsto_nhds_unique ((hlim b ξ η).congr fun n => by rw [hb]) tendsto_const_nhds
  have h2 := h1 a x ha (x ξ)
  have h3 := h1 (star a * a) (star x * x) (fun n => by
    change star (a n) * a n = _; rw [ha]) ξ
  rw [map_mul, map_star] at h3
  change ⟪star (ρ a) (ρ a (J ξ)), J ξ⟫_ℂ = ⟪star x (x ξ), ξ⟫_ℂ at h3
  rw [inner_star, inner_star] at h3
  have h4 := norm_sub_sq (𝕜 := ℂ) (ρ a (J ξ)) (J (x ξ))
  rw [h2, J.norm_map, inner_self_eq_norm_sq] at h4
  have h5 := congrArg Complex.re h3
  have h6 : ‖ρ a (J ξ)‖ ^ 2 = ‖x ξ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact h5
  have h7 : ‖ρ a (J ξ) - J (x ξ)‖ ^ 2 = 0 := by rw [h4, h6]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h7))

private structure Model (ω : Ultrafilter ℕ)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (W : B →ₗᵢ[ℂ] U) (w : B) : Prop where
  hω : (ω : Filter ℕ) ≤ cofinite
  hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)
  htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ
  hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P
  hw : W w = J Ω
  hact : ∀ a, (∀ n, a n ∈ P) → ∀ ξ, ρ a (W ξ) = W (compression W (ρ a) ξ)
  hd : Dense {ξ | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ ξ = compression W (ρ a) w}

section ModelLemmas

variable {ω : Ultrafilter ℕ}
    {ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)} {J : E →ₗᵢ[ℂ] U}
    {P : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {W : B →ₗᵢ[ℂ] U} {w : B}

private theorem act_mul (m : Model ω ρ J P Ω W w) {a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞}
    (ha : ∀ n, a n ∈ P) (hb : ∀ n, b n ∈ P) :
    compression W (ρ (a * b)) = compression W (ρ a) * compression W (ρ b) := by
  ext ξ
  apply W.injective
  rw [← m.hact (a * b) (fun n => mul_mem (ha n) (hb n)), map_mul]
  change ρ a (ρ b (W ξ)) = W (compression W (ρ a) (compression W (ρ b) ξ))
  rw [m.hact b hb, m.hact a ha]

private theorem act_add (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (a + b)) = compression W (ρ a) + compression W (ρ b) := by
  rw [map_add]; ext ξ
  exact map_add W.toContinuousLinearMap.adjoint _ _

private theorem act_smul (z : ℂ) (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (z • a)) = z • compression W (ρ a) := by
  rw [map_smul]; ext ξ
  exact map_smul W.toContinuousLinearMap.adjoint _ _

private theorem act_one (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : compression W (ρ e) = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hcl : IsClosed {ξ | compression W (ρ e) ξ = ξ} :=
    isClosed_eq (compression W (ρ e)).continuous continuous_id
  refine hcl.closure_subset_iff.mpr ?_ (m.hd ξ)
  rintro _ ⟨a, ha, rfl⟩
  change (compression W (ρ e) * compression W (ρ a)) w = _
  rw [← act_mul m (fun n => (he n).symm ▸ one_mem P) ha]
  congr 3
  apply lp.ext; funext n
  change e n * a n = a n
  rw [he, one_mul]

private def seqAlg (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : StarSubalgebra ℂ (B →L[ℂ] B) where
  carrier := {y | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ compression W (ρ a) = y}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, fun n => mul_mem (ha n) (hb n), act_mul m ha hb⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => add_mem (ha n) (hb n), act_add a b⟩
  algebraMap_mem' z := ⟨z • e, fun n => P.smul_mem ((he n).symm ▸ one_mem P) z, by
    rw [act_smul, act_one m e he, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, fun n => star_mem (ha n), by rw [map_star, act_star]⟩

private theorem mem_seqAlg (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {y : B →L[ℂ] B} : y ∈ seqAlg m e he ↔
      ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ compression W (ρ a) = y := Iff.rfl

private theorem norm_limit (m : Model ω ρ J P Ω W w) (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (ha : ∀ n, a n ∈ P) :
    Tendsto (fun n => ‖a n Ω‖) (ω : Filter ℕ) (𝓝 ‖compression W (ρ a) w‖) := by
  have h := (Complex.continuous_re.tendsto _).comp (m.hlim (star a * a) Ω Ω)
  rw [map_mul, map_star] at h
  have h1 : (⟪(star (ρ a) * ρ a) (J Ω), J Ω⟫_ℂ).re = ‖compression W (ρ a) w‖ ^ 2 := by
    change (⟪star (ρ a) (ρ a (J Ω)), J Ω⟫_ℂ).re = _
    rw [inner_star, ← m.hw, m.hact a ha, W.inner_map_map]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h1] at h
  have h2 := h.sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr fun n => ?_
  have h3 : (⟪(star a * a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) n Ω, Ω⟫_ℂ).re = ‖a n Ω‖ ^ 2 := by
    change (⟪star (a n) (a n Ω), Ω⟫_ℂ).re = _
    rw [inner_star]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  change √((⟪(star a * a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) n Ω, Ω⟫_ℂ).re) = _
  rw [h3, Real.sqrt_sq (norm_nonneg _)]

private theorem act_sub (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (a - b)) = compression W (ρ a) - compression W (ρ b) := by
  rw [map_sub]; ext ξ
  exact map_sub W.toContinuousLinearMap.adjoint _ _

private theorem diagonal (m : Model ω ρ J P Ω W w) (a : ℕ → lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (ha : ∀ k n, a k n ∈ P) (hr : ∀ k n, ‖a k n‖ ≤ 1) (y : B)
    (hy : ∀ k : ℕ, ‖compression W (ρ (a k)) w - y‖ < 1 / ((k : ℝ) + 1)) :
    ∃ b : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, b n ∈ P) ∧ (∀ n, ‖b n‖ ≤ 1) ∧
      compression W (ρ b) w = y := by
  classical
  let G (n k : ℕ) : Prop := ∀ i ≤ k, ∀ j ≤ k,
    ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1)
  let d (n : ℕ) : ℕ := Nat.findGreatest (G n) n
  let b : lp (fun _ : ℕ => E →L[ℂ] E) ∞ := ⟨fun n => a (d n) n, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact hr _ _⟩⟩
  have hb : ∀ n, b n ∈ P := fun n => ha _ _
  have hpair (i j : ℕ) : ∀ᶠ n in (ω : Filter ℕ),
      ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
    have h := norm_limit m (a i - a j) (fun n => sub_mem (ha i n) (ha j n))
    have hlt : ‖compression W (ρ (a i - a j)) w‖ < 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
      rw [act_sub]
      change ‖compression W (ρ (a i)) w - compression W (ρ (a j)) w‖ < _
      calc _ = ‖(compression W (ρ (a i)) w - y) - (compression W (ρ (a j)) w - y)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ < _ := add_lt_add (hy i) (hy j)
    exact (h.eventually (gt_mem_nhds hlt)).mono fun n hn => hn.le
  have hG (k : ℕ) : ∀ᶠ n in (ω : Filter ℕ), G n k := by
    have : ∀ᶠ n in (ω : Filter ℕ), ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
        ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro i _
      rw [Filter.eventually_all_finset]
      intro j _
      exact hpair i j
    exact this.mono fun n hn i hi j hj => hn i (by simp; omega) j (by simp; omega)
  have hge (k : ℕ) : ∀ᶠ n in (ω : Filter ℕ), k ≤ n :=
    m.hω (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop k)
  have hnear (k : ℕ) : ‖compression W (ρ b) w - y‖ ≤ 3 * (1 / ((k : ℝ) + 1)) := by
    have h := norm_limit m (a k - b) (fun n => sub_mem (ha k n) (hb n))
    have hle : ‖compression W (ρ (a k - b)) w‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      refine le_of_tendsto h ?_
      filter_upwards [hG k, hge k] with n hn hkn
      have hs : G n (d n) := Nat.findGreatest_spec hkn hn
      have hkd : k ≤ d n := Nat.le_findGreatest hkn hn
      have h1 := hs k hkd (d n) le_rfl
      have h2 : 1 / ((d n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      change ‖a k n Ω - a (d n) n Ω‖ ≤ _
      linarith
    rw [act_sub] at hle
    change ‖compression W (ρ (a k)) w - compression W (ρ b) w‖ ≤ _ at hle
    calc _ = ‖(compression W (ρ (a k)) w - y) -
          (compression W (ρ (a k)) w - compression W (ρ b) w)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith [hy k]
  refine ⟨b, hb, fun n => hr _ _, ?_⟩
  have h0 : Tendsto (fun k : ℕ => 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (3 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3
  rw [mul_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' h0 hnear))

private theorem kaplansky_lift (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {x : B →L[ℂ] B}
    (hx : x ∈ Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B)))) (hn : ‖x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ (∀ n, ‖a n‖ ≤ 1) ∧
      ‖compression W (ρ a) w - x w‖ < δ := by
  obtain ⟨b, hb, h⟩ := rational_approx (seqAlg m e he) hx hn w hδ
  obtain ⟨a, ha, rfl⟩ := (mem_seqAlg m e he).mp hb
  choose c hcP hc using fun n => exists_rational P m.hP (ha n)
  let c' : lp (fun _ : ℕ => E →L[ℂ] E) ∞ := ⟨c, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact contr_of_rel (hc n)⟩⟩
  refine ⟨c', hcP, fun n => contr_of_rel (hc n), h _ ?_⟩
  have h1 : c' + c' * (star a * a) = (2 : ℂ) • a := by
    apply lp.ext; funext n
    have := hc n
    rw [mul_add, mul_one] at this
    exact this
  have h2 := congrArg (fun q => compression W (ρ q)) h1
  rw [act_add, act_smul, act_mul m hcP (fun n => mul_mem (star_mem (ha n)) (ha n)),
    act_mul m (fun n => star_mem (ha n)) ha, map_star, act_star] at h2
  rw [mul_add, mul_one]
  exact h2

private theorem seqAlg_dense (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : DenseRange (orbit (seqAlg m e he) w) := by
  refine m.hd.mono ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨_, (mem_seqAlg m e he).mpr ⟨a, ha, rfl⟩⟩, rfl⟩

private theorem seqAlg_trace (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : ∀ x ∈ seqAlg m e he, ∀ y ∈ seqAlg m e he,
      ⟪(x * y) w, w⟫_ℂ = ⟪(y * x) w, w⟫_ℂ := by
  have key (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (hb : ∀ n, b n ∈ P) :
      Tendsto (fun n => ⟪(a n * b n) Ω, Ω⟫_ℂ) (ω : Filter ℕ)
        (𝓝 ⟪(compression W (ρ a) * compression W (ρ b)) w, w⟫_ℂ) := by
    have h := m.hlim (a * b) Ω Ω
    rw [← m.hw, m.hact (a * b) (fun n => mul_mem (ha n) (hb n)), W.inner_map_map,
      act_mul m ha hb] at h
    exact h
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := (mem_seqAlg m e he).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_seqAlg m e he).mp hy
  exact tendsto_nhds_unique (key a b ha hb)
    ((key b a hb ha).congr fun n => m.htr _ (hb n) _ (ha n))

private theorem seqAlg_lift (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {x : B →L[ℂ] B}
    (hx : x ∈ Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ (∀ n, ‖a n‖ ≤ ‖x‖ + ε) ∧
      compression W (ρ a) = x := by
  let M := seqAlg m e he
  let N := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (M : Set (B →L[ℂ] B)) : Set (B →L[ℂ] B))
  have hN : (N : Set (B →L[ℂ] B)) = Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) := by
    rw [coe_cent, coe_cent]
  have hMN : ∀ y ∈ M, y ∈ N := by
    intro y hy
    change y ∈ (N : Set (B →L[ℂ] B))
    rw [hN]
    exact Set.subset_centralizer_centralizer hy
  have hxN : x ∈ N := by change x ∈ (N : Set (B →L[ℂ] B)); rwa [hN]
  let r := ‖x‖ + ε
  have hr : 0 < r := by positivity
  let x' := ((r : ℂ)⁻¹) • x
  have hx'N : x' ∈ N := N.smul_mem hxN _
  have hx'n : ‖x'‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    simp only [r]; linarith
  have hx' : x' ∈ Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) := by
    rw [← hN]; exact hx'N
  choose a ha hn hclose using fun k : ℕ => kaplansky_lift m e he hx' hx'n
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  obtain ⟨b, hb, hbn, hbw⟩ := diagonal m a ha hn (x' w) hclose
  have hsep : compression W (ρ b) = x' := by
    apply sub_eq_zero.mp
    apply separating N w (fun p hp q hq => trace_bicommutant M w (seqAlg_trace m e he)
      (hN ▸ (show p ∈ (N : Set (B →L[ℂ] B)) from hp))
      (hN ▸ (show q ∈ (N : Set (B →L[ℂ] B)) from hq)))
      ((seqAlg_dense m e he).mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨y.1, hMN y.1 y.2⟩, rfl⟩))
      (sub_mem (hMN _ ((mem_seqAlg m e he).mpr ⟨b, hb, rfl⟩)) hx'N)
    change compression W (ρ b) w - x' w = 0
    rw [hbw, sub_self]
  refine ⟨(r : ℂ) • b, fun n => P.smul_mem (hb n) _, fun n => ?_, ?_⟩
  · change ‖(r : ℂ) • b n‖ ≤ r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (hbn n)
  · rw [act_smul, hsep]
    exact smul_inv_smul₀ (by exact_mod_cast hr.ne') x

private theorem seqAlg_bicomm (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) :
    Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B))) = seqAlg m e he := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, -, h⟩ := seqAlg_lift m e he hx one_pos
    exact (mem_seqAlg m e he).mpr ⟨a, ha, h⟩
  · exact Set.subset_centralizer_centralizer

end ModelLemmas

private def seqOrbit (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U))
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (v : U) : Submodule ℂ U where
  carrier := {η | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ ρ a v = η}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => add_mem (ha n) (hb n), by rw [map_add]; rfl⟩
  zero_mem' := ⟨0, fun _ => zero_mem P, by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, rfl⟩
    exact ⟨z • a, fun n => P.smul_mem (ha n) z, by rw [map_smul]; rfl⟩

private theorem exists_model (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ cofinite)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ))
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (he : ∀ n, e n = 1) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B)
      (W : B →ₗᵢ[ℂ] U) (w : B), Model ω ρ J P Ω W w := by
  let S := seqOrbit ρ P (J Ω)
  let K := S.topologicalClosure
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let W : K →ₗᵢ[ℂ] U := K.subtypeₗᵢ
  have hΩ : J Ω ∈ K := subset_closure ⟨e, fun n => (he n).symm ▸ one_mem P,
    limit_action ω ρ J hlim e 1 he Ω⟩
  let w : K := ⟨J Ω, hΩ⟩
  have hinv (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (ξ : K) :
      ρ a ξ.1 ∈ K := by
    refine (isClosed_closure.preimage (ρ a).continuous).closure_subset_iff.mpr ?_ ξ.2
    rintro _ ⟨b, hb, rfl⟩
    exact subset_closure ⟨a * b, fun n => mul_mem (ha n) (hb n), by rw [map_mul]; rfl⟩
  have hact (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (ξ : K) :
      ρ a (W ξ) = W (compression W (ρ a) ξ) := by
    have h1 : W.toContinuousLinearMap.adjoint (W ⟨ρ a ξ.1, hinv a ha ξ⟩) =
        ⟨ρ a ξ.1, hinv a ha ξ⟩ := DFunLike.congr_fun W.adjoint_comp_self _
    exact (congrArg W h1).symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, W, w, hω, hlim, htr, hP, rfl, hact, ?_⟩
  apply Subtype.dense_iff.mpr
  intro ξ hξ
  refine closure_mono ?_ (show ξ ∈ closure (S : Set U) from hξ)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨compression W (ρ a) w, ⟨a, ha, rfl⟩, (hact a ha w).symm⟩

theorem ambient : FreeWords.Claim1 := by
  intro E U _ _ _ _ _ _ ω hω
  dsimp only
  intro ρ J c hc hlim P R Ω u _hΩ htr hcyc hRP hP hR hu
  obtain ⟨B, _, _, _, W, w, m⟩ := exists_model ω hω ρ J hlim P Ω htr hP (c 1) (hc 1)
  let M := seqAlg m (c 1) (hc 1)
  have hM : Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) = M := seqAlg_bicomm m _ _
  have hcP (x : P) : ∀ n, c x.1 n ∈ P := fun n => (hc x.1 n).symm ▸ x.2
  have huP : ∀ n, u n ∈ P := fun n => hRP (hu n).1
  let act := fun a => compression W (ρ a)
  
  let π₀ : P →⋆ₐ[ℂ] (B →L[ℂ] B) :=
    { toFun := fun x => act (c x.1)
      map_one' := act_one m _ (hc 1)
      map_mul' := fun x y => by
        rw [← act_mul m (hcP x) (hcP y)]
        congr 2
        apply lp.ext; funext n
        change c (x.1 * y.1) n = c x.1 n * c y.1 n
        rw [hc, hc, hc]
      map_zero' := by
        have h : c (0 : P).1 = (0 : ℂ) • c 1 := by
          apply lp.ext; funext n
          change c 0 n = (0 : ℂ) • c 1 n
          rw [hc, zero_smul]
        change compression W (ρ (c (0 : P).1)) = 0
        rw [h, act_smul, zero_smul]
      map_add' := fun x y => by
        rw [← act_add]
        congr 2
        apply lp.ext; funext n
        change c (x.1 + y.1) n = c x.1 n + c y.1 n
        rw [hc, hc, hc]
      commutes' := fun z => by
        have h : c (algebraMap ℂ P z).1 = z • c 1 := by
          apply lp.ext; funext n
          change c (algebraMap ℂ (E →L[ℂ] E) z) n = z • c 1 n
          rw [hc, hc, Algebra.algebraMap_eq_smul_one]
        change compression W (ρ (c (algebraMap ℂ P z).1)) = _
        rw [h, act_smul, act_one m _ (hc 1), Algebra.algebraMap_eq_smul_one]
      map_star' := fun x => by
        change compression W (ρ (c (star x.1))) = star (compression W (ρ (c x.1)))
        rw [← act_star, ← map_star]
        congr 2
        apply lp.ext; funext n
        change c (star x.1) n = star (c x.1 n)
        rw [hc, hc] }
  have hJc (x : E →L[ℂ] E) (ξ : E) : ρ (c x) (J ξ) = J (x ξ) :=
    limit_action ω ρ J hlim (c x) x (hc x) ξ
  have hπW (x : P) (ξ : B) : ρ (c x.1) (W ξ) = W (π₀ x ξ) := m.hact _ (hcP x) ξ
  have hJr (ξ : E) : ∃ b, W b = J ξ := by
    have hclosed : IsClosed (Set.range W) := W.isometry.isUniformInducing.isComplete_range.isClosed
    have hclosed' : IsClosed (J ⁻¹' Set.range W) := hclosed.preimage J.isometry.continuous
    refine hclosed'.closure_subset_iff.mpr ?_ (hcyc ξ)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨π₀ ⟨x, hx⟩ w, ?_⟩
    rw [← hπW, m.hw, hJc]
  choose V₀ hV₀ using hJr
  let V : E →ₗᵢ[ℂ] B :=
    { toFun := V₀
      map_add' := fun x y => W.injective (by rw [map_add, hV₀, hV₀, hV₀, map_add])
      map_smul' := fun z x => W.injective (by rw [hV₀, map_smul, RingHom.id_apply, map_smul, hV₀])
      norm_map' := fun x => by
        change ‖V₀ x‖ = ‖x‖
        rw [← W.norm_map, hV₀, J.norm_map] }
  have hV (ξ : E) : W (V ξ) = J ξ := hV₀ ξ
  have hVw : V Ω = w := W.injective ((hV Ω).trans m.hw.symm)
  have hπV (x : P) (ξ : E) : π₀ x (V ξ) = V (x.1 ξ) :=
    W.injective (by rw [← hπW, hV, hJc, hV])
  have hπinj : Function.Injective π₀ := by
    intro x y h
    apply Subtype.ext
    ext ξ
    exact V.injective (by rw [← hπV, ← hπV, h])
  
  let v : B →L[ℂ] B := act u
  have hvs : star v = act (star u) := by
    change star (compression W (ρ u)) = compression W (ρ (star u))
    rw [map_star, act_star]
  have husP : ∀ n, (star u) n ∈ P := fun n => star_mem (huP n)
  have hv1 : star v * v = 1 := by
    rw [hvs]
    change compression W (ρ (star u)) * compression W (ρ u) = 1
    rw [← act_mul m husP huP]
    exact act_one m _ fun n => (hu n).2.1
  have hv2 : v * star v = 1 := by
    rw [hvs]
    change compression W (ρ u) * compression W (ρ (star u)) = 1
    rw [← act_mul m huP husP]
    exact act_one m _ fun n => (hu n).2.2
  have hvM : v ∈ M := (mem_seqAlg m _ _).mpr ⟨u, huP, rfl⟩
  let ι : R →⋆ₐ[ℂ] P := R.subtype.codRestrict P (fun x => hRP x.2)
  have hcR (x : R) : ∀ n, c x.1 n ∈ P := hcP (ι x)
  let σ₀ : R →⋆ₐ[ℂ] (B →L[ℂ] B) :=
    { toFun := fun x => v * π₀ (ι x) * star v
      map_one' := by rw [map_one, map_one, mul_one, hv2]
      map_mul' := fun x y => by
        rw [map_mul, map_mul]
        calc v * (π₀ (ι x) * π₀ (ι y)) * star v =
            v * π₀ (ι x) * 1 * (π₀ (ι y) * star v) := by noncomm_ring
          _ = _ := by rw [← hv1]; noncomm_ring
      map_zero' := by rw [map_zero, map_zero, mul_zero, zero_mul]
      map_add' := fun x y => by rw [map_add, map_add, mul_add, add_mul]
      commutes' := fun z => by
        rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, smul_mul_assoc, hv2]
      map_star' := fun x => by
        rw [map_star, map_star, star_mul, star_mul, star_star, mul_assoc] }
  have hσ (x : R) : σ₀ x = v * π₀ (ι x) * star v := rfl
  have hσinj : Function.Injective σ₀ := by
    intro x y h
    have h' : star v * σ₀ x * v = star v * σ₀ y * v := by rw [h]
    have hh (z : R) : star v * σ₀ z * v = π₀ (ι z) := by
      rw [hσ]
      calc star v * (v * π₀ (ι z) * star v) * v =
          (star v * v) * π₀ (ι z) * (star v * v) := by noncomm_ring
        _ = _ := by rw [hv1, one_mul, mul_one]
    rw [hh, hh] at h'
    exact Subtype.ext (congrArg (fun z : P => z.1) (hπinj h'))
  have hπM (x : P) : π₀ x ∈ M := (mem_seqAlg m _ _).mpr ⟨c x.1, hcP x, rfl⟩
  have hσM (x : R) : σ₀ x ∈ M := mul_mem (mul_mem hvM (hπM _)) (star_mem hvM)
  
  have hMtr := seqAlg_trace m (c 1) (hc 1)
  have hMd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (B →L[ℂ] B))) w) :=
    commutant_cyclic M w (fun x hx => separating M w hMtr (seqAlg_dense m _ _) hx) hM
  have hcyc' : DenseRange (orbit P Ω) := hcyc.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hPd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (P : Set (E →L[ℂ] E))) Ω) :=
    commutant_cyclic P Ω (fun x hx => separating P Ω htr hcyc' hx) hP
  have hRd := dense_from_commutant hRP Ω hPd
  let C : Set (B →L[ℂ] B) := Set.centralizer (M : Set (B →L[ℂ] B))
  have hCd : Dense {ξ | ∃ y ∈ C, ξ = y w} := hMd.mono (by
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1, ?_, rfl⟩
    have := y.2
    change y.1 ∈ Set.centralizer (M : Set (B →L[ℂ] B))
    rw [← coe_cent]
    exact this)
  have hVV (ξ : E) : V.toContinuousLinearMap.adjoint (V ξ) = ξ :=
    DFunLike.congr_fun V.adjoint_comp_self ξ
  have hnA := normal_transport P π₀ V.toContinuousLinearMap (fun x ξ => (hπV x ξ).symm) Ω (hVV Ω)
    hPd C (fun y hy x => hy _ (hπM x)) (by
      change Dense {ξ | ∃ y ∈ C, ξ = y (V Ω)}
      rwa [hVw]) Set.univ (by
      rw [Set.image_univ, show Set.range (Subtype.val : P → _) = (P : Set (E →L[ℂ] E)) from
        Subtype.range_coe_subtype, hP])
  have hvv (ξ : B) : star v (v ξ) = ξ := DFunLike.congr_fun hv1 ξ
  have hvv' (ξ : B) : v (star v ξ) = ξ := DFunLike.congr_fun hv2 ξ
  have hnD (s : Set R)
      (hs : Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) = R) :
      Set.centralizer (Set.centralizer ((fun x => σ₀ x) '' s)) = Set.range fun x : R => σ₀ x := by
    apply normal_transport R σ₀ (v.comp V.toContinuousLinearMap) ?_ Ω ?_ hRd C
      (fun y hy x => hy _ (hσM x)) ?_ s hs
    · intro x ξ
      change v (V (x.1 ξ)) = v (π₀ (ι x) (star v (v (V ξ))))
      rw [hvv, hπV]
      rfl
    · rw [adjoint_comp]
      change V.toContinuousLinearMap.adjoint (star v (v (V Ω))) = Ω
      rw [hvv, hVV]
    · have hsurj : Function.Surjective v := fun ξ => ⟨star v ξ, hvv' ξ⟩
      have := hsurj.denseRange.dense_image v.continuous hCd
      refine this.mono ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      change v (y w) = y (v (V Ω))
      rw [hVw]
      exact DFunLike.congr_fun (hy v hvM) w
  refine ⟨B, inferInstance, inferInstance, inferInstance, M, σ₀.range, π₀.range, V, W,
    StarAlgEquiv.ofInjective π₀ hπinj, StarAlgEquiv.ofInjective σ₀ hσinj, ?_, ?_, hM, ?_, ?_, ?_,
    hV, hπV, hπW, ?_, ?_, ?_⟩
  · rw [hVw]; exact hMtr
  · rw [hVw]
    refine m.hd.mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, (mem_seqAlg m _ _).mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact hπM x
  · rintro _ ⟨x, rfl⟩; exact hσM x
  · rw [Set.image_univ] at hnA
    exact hnA
  · intro x ξ
    have h1 : ∀ n, (u * c x.1 * star u) n ∈ P := fun n =>
      mul_mem (mul_mem (huP n) (hcR x n)) (husP n)
    rw [m.hact _ h1]
    have h2 : compression W (ρ (u * c x.1 * star u)) = σ₀ x := by
      rw [act_mul m (fun n => mul_mem (huP n) (hcR x n)) husP, act_mul m huP (hcR x), hσ,
        hvs]
      rfl
    rw [h2]
    rfl
  · intro s hs
    exact hnD s hs
  · intro x hx ε hε
    obtain ⟨a, ha, han, hax⟩ := seqAlg_lift m (c 1) (hc 1) (show x ∈ Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) by
      rw [hM]; exact hx) hε
    refine ⟨a, fun n => ⟨ha n, han n⟩, fun ξ => ?_, fun ξ => ?_⟩
    · rw [m.hact a ha, hax]
    · rw [m.hact (star a) (fun n => star_mem (ha n)), map_star, act_star, hax]

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem FreeWords.step1 : FreeWords.Claim1 :=
  OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.ambient

end

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

open scoped InnerProductSpace ComplexOrder Topology
open ContinuousLinearMap

noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

private def orbit (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : S →ₗ[ℂ] E where
  toFun x := x.1 Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orbit_invariant (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (x : S) (ξ : (orbit S Ω).range.topologicalClosure) :
    x.1 ξ.1 ∈ (orbit S Ω).range.topologicalClosure := by
  refine (isClosed_closure.preimage x.1.continuous).closure_subset_iff.mpr ?_ ξ.2
  rintro _ ⟨y, rfl⟩
  exact subset_closure ⟨x * y, rfl⟩

private def restriction (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) :
    S →⋆ₐ[ℂ] ((orbit S Ω).range.topologicalClosure →L[ℂ] (orbit S Ω).range.topologicalClosure) where
  toFun x := x.1.restrict (fun ξ hξ => orbit_invariant S Ω x ⟨ξ, hξ⟩)
  map_one' := by ext ξ; rfl
  map_mul' _ _ := by ext ξ; rfl
  map_zero' := by ext ξ; rfl
  map_add' _ _ := by ext ξ; rfl
  commutes' c := by ext ξ; rfl
  map_star' x := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro ξ η
    change ⟪star x.1 ξ.1, η.1⟫_ℂ = ⟪ξ.1, x.1 η.1⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_left]

private def compression (W : B →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) : B →L[ℂ] B :=
  W.toContinuousLinearMap.adjoint.comp (X.comp W.toContinuousLinearMap)

private theorem adjoint_action (W : B →ₗᵢ[ℂ] E) (x : E →L[ℂ] E) (y : B →L[ℂ] B)
    (h : ∀ ξ, star x (W ξ) = W (star y ξ)) (ξ : E) :
    W.toContinuousLinearMap.adjoint (x ξ) = y (W.toContinuousLinearMap.adjoint ξ) := by
  let I := W.toContinuousLinearMap
  have he : (star x).comp I = I.comp (star y) := by ext z; exact h z
  have he' : I.adjoint.comp x = y.comp I.adjoint := by
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using congrArg adjoint he
  exact DFunLike.congr_fun he' ξ

private theorem compress_comm (W : B →ₗᵢ[ℂ] E) (x X : E →L[ℂ] E) (y : B →L[ℂ] B)
    (h : ∀ ξ, x (W ξ) = W (y ξ))
    (hs : ∀ ξ, star x (W ξ) = W (star y ξ))
    (hx : x * X = X * x) : y * compression W X = compression W X * y := by
  ext ξ
  change y (W.toContinuousLinearMap.adjoint (X (W ξ))) =
    W.toContinuousLinearMap.adjoint (X (W (y ξ)))
  rw [← adjoint_action W x y hs, ← h]
  exact congrArg W.toContinuousLinearMap.adjoint (DFunLike.congr_fun hx (W ξ))

private theorem norm_commuting_action (W : B →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) (T : B →L[ℂ] B)
    (h : Commute (compression W (star X * X)) T) (ξ : B) :
    ‖X (W (T ξ))‖ ≤ ‖T‖ * ‖X (W ξ)‖ := by
  let V := X.comp W.toContinuousLinearMap
  let A := V.adjoint.comp V
  have hA : A = compression W (star X * X) := by
    simp only [A, V, compression, adjoint_comp, star_eq_adjoint, mul_def, comp_assoc]
  have hpos : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self V)
  let R := CFC.sqrt A
  have hR : R * R = A := by simpa only [pow_two] using CFC.sq_sqrt A hpos
  have hRs : star R = R := (CFC.sqrt_nonneg A).star_eq
  have hRT : Commute R T := by
    have hh : Commute A T := hA ▸ h
    change Commute (CFC.sqrt A) T
    rw [CFC.sqrt_eq_cfc]
    exact hh.cfc_nnreal _
  have hnorm (z : B) : ‖X (W z)‖ = ‖R z‖ := by
    have he : ⟪A z, z⟫_ℂ = ⟪V z, V z⟫_ℂ := adjoint_inner_left V z (V z)
    have he' : ⟪A z, z⟫_ℂ = ⟪R z, R z⟫_ℂ := by
      rw [← hR]
      change ⟪R (R z), z⟫_ℂ = ⟪R z, R z⟫_ℂ
      have ha : R.adjoint = R := hRs
      simpa only [ha] using adjoint_inner_left R z (R z)
    have hsq : ‖V z‖ ^ 2 = ‖R z‖ ^ 2 := by
      have heq := he.symm.trans he'
      simp only [inner_self_eq_norm_sq_to_K] at heq
      exact_mod_cast heq
    change ‖V z‖ = ‖R z‖
    nlinarith [norm_nonneg (V z), norm_nonneg (R z)]
  have hRTξ : R (T ξ) = T (R ξ) := DFunLike.congr_fun hRT.eq ξ
  rw [hnorm (T ξ), hnorm ξ, hRTξ]
  exact T.le_opNorm _

private theorem separating (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hden : DenseRange (orbit M Ω)) {x : E →L[ℂ] E} (hx : x ∈ M) (h : x Ω = 0) : x = 0 := by
  have ht {z : E →L[ℂ] E} (hz : z ∈ M) : ‖star z Ω‖ = ‖z Ω‖ := by
    have he := htr (star z) (star_mem hz) z hz
    have hv (a : E →L[ℂ] E) : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := by
      change ⟪star a (a Ω), Ω⟫_ℂ = _
      rw [star_eq_adjoint, adjoint_inner_left]
    have he' : ⟪star z Ω, star z Ω⟫_ℂ = ⟪z Ω, z Ω⟫_ℂ := by
      calc
        _ = ⟪(star (star z) * star z) Ω, Ω⟫_ℂ := (hv (star z)).symm
        _ = ⟪(star z * z) Ω, Ω⟫_ℂ := by rw [star_star]; exact he.symm
        _ = _ := hv z
    have hh : ‖star z Ω‖ ^ 2 = ‖z Ω‖ ^ 2 := by
      simp only [inner_self_eq_norm_sq_to_K] at he'
      exact_mod_cast he'
    nlinarith [norm_nonneg (star z Ω), norm_nonneg (z Ω)]
  have hs : star x Ω = 0 := by
    apply norm_eq_zero.mp
    rw [ht hx, h, norm_zero]
  ext ξ
  change x ξ = 0
  refine hden.induction_on ξ (isClosed_eq x.continuous continuous_const) fun y => ?_
  change (x * y.1) Ω = 0
  apply norm_eq_zero.mp
  rw [← ht (M.mul_mem hx y.2), star_mul]
  change ‖star y.1 (star x Ω)‖ = 0
  rw [hs, map_zero, norm_zero]

private theorem commutant_cyclic (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (h : ∀ x ∈ M, x Ω = 0 → x = 0)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω) := by
  let N := StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (M : Set (E →L[ℂ] E)) := by
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
  let K := (orbit N Ω).range.topologicalClosure
  letI : CompleteSpace K := (orbit N Ω).range.isClosed_topologicalClosure.completeSpace_coe
  let W : K →ₗᵢ[ℂ] E := K.subtypeₗᵢ
  let Wc := W.toContinuousLinearMap
  let p := Wc.comp Wc.adjoint
  have hW (ζ : K) : Wc.adjoint (W ζ) = ζ := DFunLike.congr_fun W.adjoint_comp_self ζ
  have hpN : p ∈ M := by
    change p ∈ (M : Set (E →L[ℂ] E))
    rw [← hM, ← hN]
    intro x hx
    let y := restriction N Ω ⟨x, hx⟩
    have hx₁ (ζ : K) : x (W ζ) = W (y ζ) := rfl
    have hx₂ (ζ : K) : star x (W ζ) = W (star y ζ) := by
      rw [← map_star]
      rfl
    ext ξ
    change x (W (Wc.adjoint ξ)) = W (Wc.adjoint (x ξ))
    rw [adjoint_action W x y hx₂, hx₁]
  have hΩ : Ω ∈ K := subset_closure ⟨1, rfl⟩
  have hpΩ : p Ω = Ω := congrArg W (hW ⟨Ω, hΩ⟩)
  have he := h (1 - p) (M.sub_mem M.one_mem hpN) (by change Ω - p Ω = 0; rw [hpΩ, sub_self])
  have hp : p = 1 := (sub_eq_zero.mp he).symm
  intro ξ
  have hx : p ξ = ξ := DFunLike.congr_fun hp ξ
  have hmem : p ξ ∈ K := (Wc.adjoint ξ).2
  rwa [hx] at hmem

private theorem dense_from_commutant {M N : StarSubalgebra ℂ (E →L[ℂ] E)} (hNM : N ≤ M) (Ω : E)
    (hM : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω)) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (N : Set (E →L[ℂ] E))) Ω) := by
  refine hM.mono ?_
  rintro ξ ⟨x, rfl⟩
  exact ⟨⟨x.1, StarSubalgebra.centralizer_le ℂ _ _ hNM x.2⟩, rfl⟩

theorem restrict_tracial : FreeWords.Claim2 := by
  intro E _ _ _
  dsimp only
  intro M L Ω _hΩ htr hcyc hM hL hLM
  let O := E →L[ℂ] E
  let B := (orbit L Ω).range.topologicalClosure
  letI : CompleteSpace B := (orbit L Ω).range.isClosed_topologicalClosure.completeSpace_coe
  let W : B →ₗᵢ[ℂ] E := B.subtypeₗᵢ
  let ζ : B := ⟨Ω, subset_closure ⟨1, rfl⟩⟩
  let g := restriction L Ω
  have hcyc' : DenseRange (orbit M Ω) := hcyc.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hMd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set O)) Ω) :=
    commutant_cyclic M Ω (fun x hx => separating M Ω htr hcyc' hx) hM
  have hξ (x : L) (ξ : B) : x.1 (W ξ) = W (g x ξ) := rfl
  have hξs (x : L) (ξ : B) : star x.1 (W ξ) = W (star (g x) ξ) := by rw [← map_star]; rfl
  refine ⟨B, inferInstance, inferInstance, inferInstance, W, ζ, g, rfl, ?_, hξ, ?_, ?_⟩
  · intro x
    change ‖g x‖ = ‖x.1‖
    apply le_antisymm
    · exact opNorm_le_bound (g x) (M := ‖x.1‖) (by positivity) fun ξ => by
        rw [← W.norm_map (g x ξ), ← hξ]
        simpa only [W.norm_map] using x.1.le_opNorm (W ξ)
    · change ‖x.1‖ ≤ ‖g x‖
      apply opNorm_le_bound x.1 (M := ‖g x‖) (by positivity)
      intro ξ
      refine hMd.induction_on ξ (isClosed_le x.1.continuous.norm (continuous_const.mul continuous_norm)) fun X => ?_
      have hC' : ((StarSubalgebra.centralizer ℂ (M : Set O)) : Set O) = Set.centralizer (M : Set O) := by
        rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
      have hX : X.1 ∈ Set.centralizer (M : Set O) := hC' ▸ X.2
      have hXs : (star X.1) ∈ Set.centralizer (M : Set O) := hC' ▸ (star X).2
      have hc : Commute (compression W (star X.1 * X.1)) (g x) := by
        apply Commute.symm
        exact compress_comm W x.1 (star X.1 * X.1) (g x) (hξ x) (hξs x)
          ((show Commute x.1 (star X.1) from hXs _ (hLM x.2)).mul_right (hX _ (hLM x.2)))
      have hh := norm_commuting_action W X.1 (g x) hc ζ
      rw [← hξ, show W ζ = Ω from rfl] at hh
      change ‖x.1 (X.1 Ω)‖ ≤ _
      have he : x.1 (X.1 Ω) = X.1 (x.1 Ω) := DFunLike.congr_fun (hX _ (hLM x.2)) Ω
      rwa [he]
  · apply Subtype.dense_iff.mpr
    have he : Subtype.val '' Set.range (fun a : L => g a ζ) = Set.range (orbit L Ω) := by
      ext ξ
      constructor
      · rintro ⟨η, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨g a ζ, ⟨a, rfl⟩, rfl⟩
    intro ξ hξ
    have hξ' : ξ ∈ closure (Set.range (orbit L Ω)) := hξ
    exact he.symm ▸ hξ'
  · intro N hNL s hs
    let C := StarSubalgebra.centralizer ℂ (N : Set O)
    have hC : (C : Set O) = Set.centralizer (N : Set O) := by
      rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
    have hCd : DenseRange (orbit C Ω) := dense_from_commutant (hNL.trans hLM) Ω hMd
    let r : N →⋆ₐ[ℂ] (B →L[ℂ] B) := g.comp (N.subtype.codRestrict L fun x => hNL x.2)
    have hr (x : N) (ξ : B) : x.1 (W ξ) = W (r x ξ) := rfl
    have hrs (x : N) (ξ : B) : star x.1 (W ξ) = W (star (r x) ξ) := hξs ⟨x.1, hNL x.2⟩ ξ
    have hcomm {X : O} (hx : X ∈ C) (x : N) :
        r x * compression W X = compression W X * r x :=
      compress_comm W x.1 X (r x) (hr x) (hrs x) ((show X ∈ Set.centralizer (N : Set O) from hC ▸ hx) x.1 x.2)
    have hW (ξ : B) : W.toContinuousLinearMap.adjoint (W ξ) = ξ :=
      DFunLike.congr_fun W.adjoint_comp_self ξ
    have hback {Y : B →L[ℂ] B} (hY : Y ∈ Set.centralizer (r '' s)) (x : N) :
        r x * Y = Y * r x := by
      let Z := W.toContinuousLinearMap.comp (Y.comp W.toContinuousLinearMap.adjoint)
      have hZ : Z ∈ Set.centralizer (Subtype.val '' s : Set O) := by
        rintro _ ⟨z, hz, rfl⟩
        ext ξ
        have he := DFunLike.congr_fun (hY _ ⟨z, hz, rfl⟩) (W.toContinuousLinearMap.adjoint ξ)
        change z.1 (W (Y (W.toContinuousLinearMap.adjoint ξ))) =
          W (Y (W.toContinuousLinearMap.adjoint (z.1 ξ)))
        rw [hr, adjoint_action W z.1 (r z) (hrs z)]
        exact congrArg W he
      have hx : x.1 ∈ Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) := by
        rw [hs]
        exact x.2
      apply ContinuousLinearMap.ext
      intro ξ
      apply W.injective
      have hh := DFunLike.congr_fun (hx Z hZ) (W ξ)
      change W (Y (W.toContinuousLinearMap.adjoint (x.1 (W ξ)))) =
        x.1 (W (Y (W.toContinuousLinearMap.adjoint (W ξ)))) at hh
      simp only [hr, hW] at hh
      exact hh.symm
    change Set.centralizer (Set.centralizer (r '' s)) = Set.range r
    ext T
    constructor
    · intro hT
      have hbound (X : C) : ‖X.1 (W (T ζ))‖ ≤ ‖T‖ * ‖X.1 Ω‖ := by
        apply norm_commuting_action W X.1 T _ ζ
        apply hT
        rintro _ ⟨x, hx, rfl⟩
        have hx' : star X.1 ∈ C := (star X).2
        exact hcomm (C.mul_mem hx' X.2) x
      let F := (orbit C (W (T ζ))).extendOfNorm (orbit C Ω)
      have hF (X : C) : F (X.1 Ω) = X.1 (W (T ζ)) :=
        LinearMap.extendOfNorm_eq hCd ⟨‖T‖, hbound⟩ X
      have hFN : F ∈ N := by
        change F ∈ (N : Set O)
        rw [← hs]
        intro X hX
        have hX' : X ∈ C := by
          change X ∈ (C : Set O)
          rw [hC, ← hs, Set.centralizer_centralizer_centralizer]
          exact hX
        ext ξ
        refine hCd.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
        change X (F (a.1 Ω)) = F ((X * a.1) Ω)
        rw [hF a, hF (⟨X * a.1, C.mul_mem hX' a.2⟩ : C)]
        rfl
      refine ⟨⟨F, hFN⟩, ?_⟩
      have hζ : r ⟨F, hFN⟩ ζ = T ζ := W.injective (by
        rw [← hr]
        exact hF (1 : C))
      have hd : DenseRange (fun X : C => compression W X.1 ζ) := by
        have hsurj : Function.Surjective W.toContinuousLinearMap.adjoint :=
          fun ξ => ⟨W ξ, hW ξ⟩
        exact (hsurj.denseRange.comp hCd W.toContinuousLinearMap.adjoint.continuous)
      apply ContinuousLinearMap.ext
      intro ξ
      refine hd.induction_on ξ (isClosed_eq (r ⟨F, hFN⟩).continuous T.continuous) fun X => ?_
      have ha := DFunLike.congr_fun (hcomm X.2 ⟨F, hFN⟩) ζ
      have hb := DFunLike.congr_fun (hT _ (by
        rintro _ ⟨x, hx, rfl⟩
        exact hcomm X.2 x)) ζ
      change r ⟨F, hFN⟩ (compression W X.1 ζ) = T (compression W X.1 ζ)
      exact ha.trans ((congrArg (compression W X.1) hζ).trans hb)
    · rintro ⟨x, rfl⟩ Y hY
      exact (hback hY x).symm

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem FreeWords.step2 : FreeWords.Claim2 :=
  OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.restrict_tracial

end

theorem FreeWords.finish : FreeTransfer.Claim3 := FreeWords.combine FreeWords.step1 FreeWords.step2

theorem FreeTransfer.step3 : FreeTransfer.Claim3 := FreeWords.finish

section
section

open scoped InnerProductSpace ComplexOrder Topology
open Filter Matrix

private theorem matrix_extension {n : ℕ} (hn : 0 < n)
    (τ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hτ : ∀ A B, τ (A * B) = τ (B * A)) (hadd : ∀ A B, τ (A + B) = τ A + τ B)
    (hone : τ 1 = 1)
    (e : Matrix (Fin n) (Fin n) ℂ) (he : IsStarProjection e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hte : (τ e).re ≤ t) :
    ∃ f, IsStarProjection f ∧ e * f = e ∧ (τ f).re ≤ t ∧ t - 1 / (n : ℝ) ≤ (τ f).re := by
  classical
  have hsum (s : Finset (Fin n)) (g : Fin n → Matrix (Fin n) (Fin n) ℂ) :
      τ (∑ i ∈ s, g i) = ∑ i ∈ s, τ (g i) := map_sum (AddMonoidHom.mk' τ hadd) g s
  have hη : ∀ i j : Fin n, τ (single i i 1) = τ (single j j 1) := by
    intro i j
    simpa only [single_mul_single_same, one_mul] using hτ (single i j 1) (single j i 1)
  have hτone (i : Fin n) : τ (single i i 1) = 1 / (n : ℂ) := by
    have hh := hsum .univ fun j => single j j 1
    rw [sum_single_one, hone] at hh
    simp only [hη _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [eq_div_iff (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), mul_comm, ← hh]
  let diag (s : Finset (Fin n)) := diagonal fun i => if i ∈ s then (1 : ℂ) else 0
  have hdiag (s : Finset (Fin n)) : τ (diag s) = (s.card : ℂ) / (n : ℂ) := by
    rw [show diag s = ∑ i ∈ s, single i i (1 : ℂ) by
      simp [diag, ← sum_single_eq_diagonal, apply_ite (single _ _)], hsum]
    simp [hτone, div_eq_mul_inv]
  have hdiagR (s : Finset (Fin n)) : (τ (diag s)).re = (s.card : ℝ) / (n : ℝ) := by
    rw [hdiag, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hHerm : e.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr he.isSelfAdjoint
  let α := Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary
  let v := fun i => (hHerm.eigenvalues i : ℂ)
  have hspec : e = α (diagonal v) := hHerm.spectral_theorem
  have hdiagproj : IsStarProjection (diagonal v) := by
    rw [hspec] at he
    simpa using he.map α.symm
  have hv (i : Fin n) : v i = 0 ∨ v i = 1 := by
    have hi := congr($(hdiagproj.isIdempotentElem.eq) i i)
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at hi
    exact IsIdempotentElem.iff_eq_zero_or_one.1 hi
  let s := Finset.univ.filter fun i => v i = 1
  have hs : diagonal v = diag s :=
    congrArg diagonal (funext fun i => by rcases hv i with hi | hi <;> simp [s, hi])
  have hα (A : Matrix (Fin n) (Fin n) ℂ) : τ (α A) = τ A := by
    rw [show α A = _ from Unitary.conjStarAlgAut_apply _ _, hτ, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (s.card : ℝ) ≤ t * n := by
    rw [hspec, hs, hα, hdiagR] at hte
    exact (div_le_iff₀ hn').mp hte
  let k := ⌊t * (n : ℝ)⌋₊
  have hsk : s.card ≤ k := (Nat.le_floor_iff (by positivity)).mpr hsn
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith : t * (n : ℝ) ≤ n)
  obtain ⟨w, hsw, -, hwk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsk
    (by simpa using hkn)
  have hproj : IsStarProjection (diag w) := by
    constructor
    · change diag w * diag w = diag w
      simp only [diag, diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
    · change star (diag w) = diag w
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
  refine ⟨α (diag w), hproj.map α.toStarAlgHom, ?_, ?_, ?_⟩
  · rw [hspec, hs, ← map_mul]
    apply congrArg α
    simp only [diag, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : i ∈ s
    · simp [hi, hsw hi]
    · simp [hi]
  · rw [hα, hdiagR, hwk]
    exact (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  · rw [hα, hdiagR, hwk, le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
    linarith [show t * (n : ℝ) < k + 1 from Nat.lt_floor_add_one _]

theorem FreeTransfer.step4 : FreeTransfer.Claim4 := by
  intro E _ _ _ O R F Ω hΩ htr hF hFm hR t ht ht'
  let τ : O → ℂ := fun x => ⟪x Ω, Ω⟫_ℂ
  have hFR (j : ℕ) : F j ≤ R := by
    intro x hx
    change x ∈ (R : Set O)
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  let C (j : ℕ) := {p : O // p ∈ F (j + 1) ∧ IsStarProjection p ∧
    (τ p).re ≤ t ∧ t - 1 / ((j : ℝ) + 1) ≤ (τ p).re}
  have hnext : ∀ j (p : C j), ∃ q : C (j + 1), p.1 ≤ q.1 := by
    intro j p
    obtain ⟨n, hjn, ⟨φ⟩⟩ := hFm (j + 1 + 1)
    let ψ := (F (j + 1 + 1)).subtype.comp φ.symm.toStarAlgHom
    let p' : F (j + 1 + 1) := ⟨p.1, hF (Nat.le_succ _) p.2.1⟩
    let e := φ p'
    have he : IsStarProjection e :=
      (show IsStarProjection p' from
        ⟨Subtype.ext p.2.2.1.isIdempotentElem, Subtype.ext p.2.2.1.isSelfAdjoint.star_eq⟩).map
          φ.toStarAlgHom
    have hψe : ψ e = p.1 := congrArg Subtype.val (φ.symm_apply_apply p')
    obtain ⟨f, hf, hef, hft, htf⟩ := matrix_extension (by omega) (τ ∘ ψ)
      (fun A B => by
        simp only [Function.comp_apply, map_mul]
        exact htr _ (hFR _ (φ.symm A).2) _ (hFR _ (φ.symm B).2))
      (fun A B => by simp only [Function.comp_apply, map_add]; exact inner_add_left _ _ _)
      (by simp [τ, inner_self_eq_norm_sq_to_K, hΩ]) e he t ht ht'
      (by simpa only [Function.comp_apply, hψe] using p.2.2.2.1)
    let q := ψ f
    have hq : IsStarProjection q := hf.map ψ
    have hmul : p.1 * q = p.1 := by
      simpa only [map_mul, hψe] using congrArg ψ hef
    exact ⟨⟨q, (φ.symm f).2, hq, hft, htf.trans' (by gcongr; exact_mod_cast hjn)⟩,
      (p.2.2.1.le_iff_mul_eq_left hq).mpr hmul⟩
  let p0 : C 0 := ⟨0, (F _).zero_mem, IsStarProjection.zero _, by simpa [τ] using ht, by simp [τ, ht']⟩
  let p : (j : ℕ) → C j := Nat.rec p0 (fun j p => Classical.choose (hnext j p))
  let a : ℕ → O := fun j => (p j).1
  have hamono : Monotone a := monotone_nat_of_le_succ fun j => Classical.choose_spec (hnext j (p j))
  have hap (j : ℕ) : IsStarProjection (a j) := (p j).2.2.1
  choose hI hE using fun j => isStarProjection_iff_eq_starProjection_range.mp (hap j)
  have hU : Monotone fun j => (a j).range := fun i j h => by
    rintro _ ⟨w, rfl⟩
    exact ⟨a i w, congr($(((hap i).le_iff_mul_eq_right (hap j)).mp (hamono h)) w)⟩
  let b := (⨆ j, (a j).range).topologicalClosure.starProjection
  have hb : IsStarProjection b := isStarProjection_starProjection
  have hs (v : E) : Tendsto (fun j => a j v) atTop (𝓝 (b v)) := by
    simpa only [← hE] using Submodule.starProjection_tendsto_closure_iSup _ hU v
  refine ⟨b, ?_, hb, ?_⟩
  · change b ∈ (R : Set O)
    rw [← hR]
    intro x hx
    ext v
    exact tendsto_nhds_unique ((x.continuous.tendsto _).comp (hs v))
      ((hs (x v)).congr fun j => congr($(hx _ (Set.mem_iUnion.mpr ⟨j + 1, (p j).2.1⟩)) v))
  · have hlow : Tendsto (fun j : ℕ => t - 1 / ((j : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub t
    rw [← tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp ((hs Ω).inner tendsto_const_nhds))
      (hlow.squeeze tendsto_const_nhds (fun j => (p j).2.2.2.2) fun j => (p j).2.2.2.1)]
    exact (hb.isSelfAdjoint.isSymmetric.coe_re_inner_apply_self Ω).symm

end

end

theorem FreeTransfer.finish : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H3 := FreeTransfer.combine FreeTransfer.step1 FreeTransfer.step2 FreeTransfer.step3 FreeTransfer.step4

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H3 := FreeTransfer.finish
