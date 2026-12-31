import OMAReductions.R_arxiv_2403_17783_R3_H2_R1

-- Credit: reduction of nilpotent large stabilizers (`|T| < |H|^2`) via Burnside's
-- prime-power conjugacy class and `p^a q^b` theorems, Burnside's normal p-complement
-- theorem, alternating-group and centralizer-in-Perm embedding bounds for nilpotent
-- subgroups (establishing `14 ≤ H.index` and `24 ≤ Nat.card H`), double-coset
-- intersection bounds, permutation-difference fixed-point bounds, and a 4-way split
-- into 2-groups, odd p-groups, mixed even-order, and mixed odd-order nilpotent subgroups.

namespace OMA.R_arxiv_2403_17783_R3_H2_R1_H1_R1

open Subgroup Finset

section Statements
open Nat (card)

/-- Nonabelian 2-group large stabilizers (`|T| < |H|^2`) with derived Burnside, Sylow,
index, intersection, and fixed-point constraints. -/
def H1 : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g, g * b * g⁻¹ ∉ zpowers a) →
    card T < card H ^ 2 → card (centralizer (H : Set T)) < card H →
    H.index < card H → (¬ ∀ x y : H, x * y = y * x) →
    (¬∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 → (∑ i, c i * ((card {x : T ⧸ K i // h • x = x} : ℝ) -
        (card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      (∑ i, c i * ((card T : ℝ) / card (K i) - (card T : ℝ) / card (L i)) + 1) ^ 2 ≤
        (card T : ℝ) * card H) →
    Group.IsNilpotent H → 14 ≤ H.index → 24 ≤ card H →
    3 ≤ (card T).primeFactors.card →
    (∀ g : T, g ≠ 1 → ¬∃ q c, q.Prime ∧ card (MulAction.orbit (ConjAct T) g) = q ^ c) →
    (card T).minFac ^ 2 ∣ card T →
    (∀ p, p.Prime → p ∣ card T → ∀ P : Sylow p T,
      ¬normalizer (P : Subgroup T) ≤ centralizer (P : Set T)) →
    card T ∣ H.index.factorial / 2 → card H ∣ (H.index - 1).factorial / 2 →
    (∀ g : T, card H ^ 2 ≤ card T * card ↥(H ⊓ H.map (MulAut.conj g).toMonoidHom)) →
    1 < card (center H) → card (center H) * card H ≤ card T →
    (∀ L : Subgroup T, L ≠ ⊤ →
      ∃ h ∈ H, h ≠ 1 ∧ card {x : T ⧸ L // h • x = x} ^ 2 < H.index) →
    IsPGroup 2 H →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧ (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) → (∀ x, a x⁻¹ = a x) →
        0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧ (k 1 + 1) ^ 2 ≤ (card T : ℝ) * card H

/-- Nonabelian odd p-group large stabilizers (`|T| < |H|^2`) with derived Burnside, Sylow,
index, intersection, and fixed-point constraints. -/
def H2 : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g, g * b * g⁻¹ ∉ zpowers a) →
    card T < card H ^ 2 → card (centralizer (H : Set T)) < card H →
    H.index < card H → (¬ ∀ x y : H, x * y = y * x) →
    (¬∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 → (∑ i, c i * ((card {x : T ⧸ K i // h • x = x} : ℝ) -
        (card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      (∑ i, c i * ((card T : ℝ) / card (K i) - (card T : ℝ) / card (L i)) + 1) ^ 2 ≤
        (card T : ℝ) * card H) →
    Group.IsNilpotent H → 14 ≤ H.index → 24 ≤ card H →
    3 ≤ (card T).primeFactors.card →
    (∀ g : T, g ≠ 1 → ¬∃ q c, q.Prime ∧ card (MulAction.orbit (ConjAct T) g) = q ^ c) →
    (card T).minFac ^ 2 ∣ card T →
    (∀ p, p.Prime → p ∣ card T → ∀ P : Sylow p T,
      ¬normalizer (P : Subgroup T) ≤ centralizer (P : Set T)) →
    card T ∣ H.index.factorial / 2 → card H ∣ (H.index - 1).factorial / 2 →
    (∀ g : T, card H ^ 2 ≤ card T * card ↥(H ⊓ H.map (MulAut.conj g).toMonoidHom)) →
    1 < card (center H) → card (center H) * card H ≤ card T →
    (∀ L : Subgroup T, L ≠ ⊤ →
      ∃ h ∈ H, h ≠ 1 ∧ card {x : T ⧸ L // h • x = x} ^ 2 < H.index) →
    (∃ p, p.Prime ∧ Odd p ∧ IsPGroup p H ∧ p ^ 3 ∣ card H ∧ 3 * p + 1 ≤ H.index) →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧ (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) → (∀ x, a x⁻¹ = a x) →
        0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧ (k 1 + 1) ^ 2 ≤ (card T : ℝ) * card H

/-- Mixed even-order nonabelian nilpotent large stabilizers (`|T| < |H|^2`) with derived
Burnside, Sylow, centralizer-embedding, intersection, and fixed-point constraints. -/
def H3 : Prop :=
∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
(∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ → (∃ h ∈ H, h⁻¹ ≠ h) →
(∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g, g * b * g⁻¹ ∉ zpowers a) →
card T < card H ^ 2 → card (centralizer (H : Set T)) < card H →
H.index < card H → (¬∀ x y : H, x * y = y * x) →
(¬∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
(∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
(∀ h ∈ H, h ≠ 1 → (∑ i, c i * ((card {x : T ⧸ K i // h • x = x} : ℝ) -
(card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
(∑ i, c i * ((card T : ℝ) / card (K i) - (card T : ℝ) / card (L i)) + 1) ^ 2 ≤ (card T : ℝ) * card H) →
Group.IsNilpotent H → 14 ≤ H.index → 24 ≤ card H → 3 ≤ (card T).primeFactors.card →
(∀ g : T, g ≠ 1 → ¬∃ q c, q.Prime ∧ card (MulAction.orbit (ConjAct T) g) = q ^ c) →
(card T).minFac ^ 2 ∣ card T →
(∀ p, p.Prime → p ∣ card T → ∀ P : Sylow p T, ¬normalizer (P : Subgroup T) ≤ centralizer (P : Set T)) →
card T ∣ H.index.factorial / 2 → card H ∣ (H.index - 1).factorial / 2 →
(∀ g : T, card H ^ 2 ≤ card T * card ↥(H ⊓ H.map (MulAut.conj g).toMonoidHom)) →
1 < card (center H) → card (center H) * card H ≤ card T →
(∀ L : Subgroup T, L ≠ ⊤ → ∃ h ∈ H, h ≠ 1 ∧ card {x : T ⧸ L // h • x = x} ^ 2 < H.index) →
(∀ q, q.Prime → q ∣ card H → ¬q ∣ H.index → ¬q ^ 3 ∣ card H →
∃ d, d ∣ H.index ∧ d < H.index ∧ 5 ≤ d ∧ d % q = 1 ∧ card T ∣ d.factorial / 2) →
(∀ p q, p.Prime → q.Prime → p ≠ q → p ∣ card H → q ∣ card H →
∃ m, 1 ≤ m ∧ q * m ≤ H.index - 1 ∧
(card H).factorization p ≤ (H.index - 1 - q * m).factorial.factorization p + m.factorial.factorization p) →
(∃ p, p.Prime ∧ p ^ 3 ∣ card H) → (¬∃ p, p.Prime ∧ IsPGroup p H) →
Even (card H) → (∃ z ∈ H, z ∈ centralizer (H : Set T) ∧ orderOf z = 2) →
∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧ (∀ x, k x⁻¹ = k x) ∧
(∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) → (∀ x, a x⁻¹ = a x) →
0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
(∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧ (k 1 + 1) ^ 2 ≤ (card T : ℝ) * card H

/-- Mixed odd-order nonabelian nilpotent large stabilizers (`|T| < |H|^2`) with derived
Burnside, Sylow, centralizer-embedding, intersection, and fixed-point constraints. -/
def H4 : Prop :=
∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
(∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ → (∃ h ∈ H, h⁻¹ ≠ h) →
(∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g, g * b * g⁻¹ ∉ zpowers a) →
card T < card H ^ 2 → card (centralizer (H : Set T)) < card H →
H.index < card H → (¬∀ x y : H, x * y = y * x) →
(¬∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
(∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
(∀ h ∈ H, h ≠ 1 → (∑ i, c i * ((card {x : T ⧸ K i // h • x = x} : ℝ) -
(card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
(∑ i, c i * ((card T : ℝ) / card (K i) - (card T : ℝ) / card (L i)) + 1) ^ 2 ≤ (card T : ℝ) * card H) →
Group.IsNilpotent H → 14 ≤ H.index → 24 ≤ card H → 3 ≤ (card T).primeFactors.card →
(∀ g : T, g ≠ 1 → ¬∃ q c, q.Prime ∧ card (MulAction.orbit (ConjAct T) g) = q ^ c) →
(card T).minFac ^ 2 ∣ card T →
(∀ p, p.Prime → p ∣ card T → ∀ P : Sylow p T, ¬normalizer (P : Subgroup T) ≤ centralizer (P : Set T)) →
card T ∣ H.index.factorial / 2 → card H ∣ (H.index - 1).factorial / 2 →
(∀ g : T, card H ^ 2 ≤ card T * card ↥(H ⊓ H.map (MulAut.conj g).toMonoidHom)) →
1 < card (center H) → card (center H) * card H ≤ card T →
(∀ L : Subgroup T, L ≠ ⊤ → ∃ h ∈ H, h ≠ 1 ∧ card {x : T ⧸ L // h • x = x} ^ 2 < H.index) →
(∀ q, q.Prime → q ∣ card H → ¬q ∣ H.index → ¬q ^ 3 ∣ card H →
∃ d, d ∣ H.index ∧ d < H.index ∧ 5 ≤ d ∧ d % q = 1 ∧ card T ∣ d.factorial / 2) →
(∀ p q, p.Prime → q.Prime → p ≠ q → p ∣ card H → q ∣ card H →
∃ m, 1 ≤ m ∧ q * m ≤ H.index - 1 ∧
(card H).factorization p ≤ (H.index - 1 - q * m).factorial.factorization p + m.factorial.factorization p) →
(∃ p, p.Prime ∧ p ^ 3 ∣ card H) → (¬∃ p, p.Prime ∧ IsPGroup p H) → Odd (card H) →
∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧ (∀ x, k x⁻¹ = k x) ∧
(∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) → (∀ x, a x⁻¹ = a x) →
0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
(∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧ (k 1 + 1) ^ 2 ≤ (card T : ℝ) * card H

end Statements

section Helpers

/-! === Part 1: Burnside's prime-power conjugacy class theorem and `p^a q^b` theorem === -/

private structure IrredPiece (T : Type) [Group T] where
  V : Type
  addComm : AddCommGroup V
  mod : Module ℂ V
  fd : FiniteDimensional ℂ V
  ρ : Representation ℂ T V
  irred : ρ.IsIrreducible

private noncomputable def IrredPiece.char {T : Type} [Group T] (p : IrredPiece T) (a : T) : ℂ :=
  letI := p.addComm; letI := p.mod; letI := p.fd; p.ρ.character a

private noncomputable def IrredPiece.dim {T : Type} [Group T] (p : IrredPiece T) : ℕ :=
  letI := p.addComm; letI := p.mod; letI := p.fd; Module.finrank ℂ p.V

private noncomputable def IrredPiece.homDim {T : Type} [Group T] (p₁ p₂ : IrredPiece T) : ℕ :=
  letI := p₁.addComm; letI := p₁.mod; letI := p₁.fd
  letI := p₂.addComm; letI := p₂.mod; letI := p₂.fd
  Module.finrank ℂ (p₁.ρ.IntertwiningMap p₂.ρ)

private lemma complex_complement {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (P : Subrepresentation ρ) :
    ∃ Q : Subrepresentation ρ, IsCompl P Q ∧
      ∀ a, ρ.character a = P.toRepresentation.character a + Q.toRepresentation.character a := by
  have : NeZero (Nat.card T : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl P
  have hc : IsCompl P.toSubmodule Q.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hQ.inf_eq_bot]
      rfl
    · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hQ.sup_eq_top]
      rfl
  refine ⟨Q, hQ, ?_⟩
  intro a
  let e := P.toSubmodule.prodEquivOfIsCompl Q.toSubmodule hc
  let A := P.toRepresentation a
  let B := Q.toRepresentation a
  have h : e.conj (A.prodMap B) = ρ a := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y, z⟩, rfl⟩ := e.surjective x
    change e (A.prodMap B (e.symm (e (y, z)))) = _
    rw [e.symm_apply_apply]
    change ρ a (y : V) + ρ a (z : V) = ρ a ((y : V) + (z : V))
    rw [map_add]
  change LinearMap.trace ℂ V (ρ a) = LinearMap.trace ℂ _ A + LinearMap.trace ℂ _ B
  rw [← h, LinearMap.trace_conj', LinearMap.trace_prodMap']

private lemma complex_split {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (hv : Nontrivial V) (hs : ¬ ρ.IsIrreducible) :
    ∃ P Q : Subrepresentation ρ,
      Module.finrank ℂ P.toSubmodule < Module.finrank ℂ V ∧
      Module.finrank ℂ Q.toSubmodule < Module.finrank ℂ V ∧
      ∀ a, ρ.character a = P.toRepresentation.character a + Q.toRepresentation.character a := by
  have hbad : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
    by_contra! h
    apply hs
    have hnt : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ V)
        (congrArg Subrepresentation.toSubmodule e)⟩
    exact IsSimpleOrder.mk fun P => or_iff_not_imp_left.mpr (h P)
  obtain ⟨P, hp, hp'⟩ := hbad
  obtain ⟨Q, hQ, he⟩ := complex_complement ρ P
  refine ⟨P, Q, Submodule.finrank_lt fun h => hp' (Subrepresentation.toSubmodule_injective h),
    Submodule.finrank_lt ?_, he⟩
  intro h
  have hq : Q = ⊤ := Subrepresentation.toSubmodule_injective h
  exact hp (by simpa [hq] using hQ.inf_eq_bot)

private lemma complex_decomp_irred {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) :
    ∃ L : List (IrredPiece T),
      ∀ a : T, ρ.character a = (L.map fun p => p.char a).sum := by
  induction hk : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial V with
    | inl h =>
      refine ⟨[], fun a => ?_⟩
      have he : ρ a = 0 := Subsingleton.elim _ _
      simp [Representation.character, he]
    | inr hv =>
      by_cases hs : ρ.IsIrreducible
      · refine ⟨[⟨V, inferInstance, inferInstance, inferInstance, ρ, hs⟩], fun a => by
          simp [IrredPiece.char]⟩
      obtain ⟨P, Q, hP, hQ, he⟩ := complex_split ρ hv hs
      obtain ⟨L₁, hL₁⟩ := ih _ hP P.toRepresentation rfl
      obtain ⟨L₂, hL₂⟩ := ih _ hQ Q.toRepresentation rfl
      refine ⟨L₁ ++ L₂, fun a => ?_⟩
      rw [he a, hL₁ a, hL₂ a, List.map_append, List.sum_append]

private lemma irred_nontrivial {T : Type} [Group T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) [ρ.IsIrreducible] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hbot_eq_top : (⊥ : Subrepresentation ρ) = ⊤ :=
    Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
  exact (bot_ne_top (α := Subrepresentation ρ)) hbot_eq_top

private lemma schur_commute_scalar {T : Type} [Group T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) [ρ.IsIrreducible]
    (f : V →ₗ[ℂ] V) (hf : ∀ t : T, f.comp (ρ t) = (ρ t).comp f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial V := irred_nontrivial ρ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (f - c • LinearMap.id)
      apply_mem_toSubmodule := by
        intro t v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
        have hv' : f v = c • v := sub_eq_zero.mp hv
        have hft : f (ρ t v) = ρ t (f v) := LinearMap.congr_fun (hf t) v
        rw [hft, hv', map_smul, sub_self] }
  have hne : W ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro hbot
    have hmem : v ∈ W.toSubmodule := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hv.apply_eq_smul, sub_self]
    rw [hbot] at hmem
    exact hv.2 hmem
  have htop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hne
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ W.toSubmodule := by rw [htop]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
  exact sub_eq_zero.mp hv

private lemma class_sum_omega_integral {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) [ρ.IsIrreducible] (g : T)
    (C : Finset T) (hC : ∀ x : T, x ∈ C ↔ IsConj g x) :
    IsIntegral ℤ
      ((C.card : ℂ) * ρ.character g / (Module.finrank ℂ V : ℂ)) := by
  classical
  have : Nontrivial V := irred_nontrivial ρ
  let d : ℕ := Module.finrank ℂ V
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let Cl := ConjClasses T
  let cls : Cl → Finset T := fun c => Finset.univ.filter fun x : T => ConjClasses.mk x = c
  have hcls_conj : ∀ (c : Cl) (t : T) (x : T), x ∈ cls c ↔ t * x * t⁻¹ ∈ cls c := by
    intro c t x
    simp only [cls, mem_filter, mem_univ, true_and]
    have hm : ConjClasses.mk (t * x * t⁻¹) = ConjClasses.mk x :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t⁻¹, by group⟩)
    rw [hm]
  let S : Cl → (V →ₗ[ℂ] V) := fun c => ∑ x ∈ cls c, ρ x
  have hS_comm' : ∀ (c : Cl) (t : T), (S c).comp (ρ t) = (ρ t).comp (S c) := by
    intro c t
    apply LinearMap.ext
    intro v
    change (∑ x ∈ cls c, ρ x) (ρ t v) = ρ t ((∑ x ∈ cls c, ρ x) v)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_bij (fun x _ => t⁻¹ * x * t) ?_ ?_ ?_ ?_
    · intro x hx
      have := (hcls_conj c t⁻¹ x).mp hx
      simpa [mul_assoc] using this
    · intro x₁ _ x₂ _ h
      have h' : t⁻¹ * x₁ * (t⁻¹)⁻¹ = t⁻¹ * x₂ * (t⁻¹)⁻¹ := by simpa using h
      exact (MulAut.conj t⁻¹).injective h'
    · intro y hy
      refine ⟨t * y * t⁻¹, (hcls_conj c t y).mp hy, by group⟩
    · intro x _
      change (ρ x * ρ t) v = (ρ t * ρ (t⁻¹ * x * t)) v
      rw [← map_mul, ← map_mul]
      congr 2
      group
  let ω : Cl → ℂ := fun c => ((cls c).card : ℂ) * ρ.character c.out / (d : ℂ)
  have hS_eq : ∀ c : Cl, S c = ω c • LinearMap.id := by
    intro c
    obtain ⟨lam, hlam⟩ := schur_commute_scalar ρ (S c) (hS_comm' c)
    have htr1 : LinearMap.trace ℂ V (S c) = (d : ℂ) * lam := by
      rw [hlam, map_smul, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl,
        LinearMap.trace_one, smul_eq_mul, mul_comm]
    have htr2 : LinearMap.trace ℂ V (S c) = ((cls c).card : ℂ) * ρ.character c.out := by
      dsimp only [S]
      rw [map_sum]
      have hconst : ∀ x ∈ cls c, LinearMap.trace ℂ V (ρ x) = ρ.character c.out := by
        intro x hx
        have hmk : ConjClasses.mk x = ConjClasses.mk c.out := by
          rw [show ConjClasses.mk c.out = c from Quotient.out_eq c]; exact (mem_filter.mp hx).2
        obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
        rw [← ht]
        exact (ρ.char_conj x t).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hlam_eq : lam = ω c := by
      dsimp only [ω]
      exact (eq_div_iff hd_ne).mpr (by rw [mul_comm, ← htr1, htr2])
    rw [hlam, hlam_eq]
  let c₁ : Cl := ConjClasses.mk g
  let M : Matrix Cl Cl ℤ := Matrix.of fun c₃ c₂ =>
    ((Finset.univ.filter fun p : T × T =>
      p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = c₃.out).card : ℤ)
  have hM_mul : ∀ (c₂ : Cl),
      ω c₁ * ω c₂ = ∑ c₃ : Cl, (M c₃ c₂ : ℂ) * ω c₃ := by
    intro c₂
    have hprod_eq : S c₁ * S c₂ = ∑ c₃ : Cl, (M c₃ c₂ : ℂ) • S c₃ := by
      have h1 : S c₁ * S c₂ = ∑ x : T,
          ((Finset.univ.filter fun p : T × T =>
            p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x).card : ℂ) • ρ x := by
        dsimp only [S]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← map_mul]
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : T × T => p.1 * p.2)
          (t := Finset.univ) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsum : ∑ p ∈ (cls c₁ ×ˢ cls c₂).filter (fun p : T × T => p.1 * p.2 = x),
            ρ (p.1 * p.2) =
            ((Finset.univ.filter fun p : T × T =>
              p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x).card : ℂ) • ρ x := by
          have hfilt : (cls c₁ ×ˢ cls c₂).filter (fun p : T × T => p.1 * p.2 = x) =
              Finset.univ.filter (fun p : T × T =>
                p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x) := by
            ext p; simp [and_assoc]
          rw [hfilt]
          calc
            ∑ p ∈ Finset.univ.filter (fun p : T × T =>
                p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x), ρ (p.1 * p.2)
                = ∑ _p ∈ Finset.univ.filter (fun p : T × T =>
                    p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x), ρ x :=
                  Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2.2]
            _ = _ := by rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
        exact hsum
      have h2 : ∀ (c₃ : Cl) (x : T), x ∈ cls c₃ →
          (Finset.univ.filter fun p : T × T =>
            p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = x).card =
          (Finset.univ.filter fun p : T × T =>
            p.1 ∈ cls c₁ ∧ p.2 ∈ cls c₂ ∧ p.1 * p.2 = c₃.out).card := by
        intro c₃ x hx
        have hmk : ConjClasses.mk c₃.out = ConjClasses.mk x := by
          rw [show ConjClasses.mk c₃.out = c₃ from Quotient.out_eq c₃]; exact (mem_filter.mp hx).2.symm
        obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
        refine Finset.card_bij (fun p _ => (t⁻¹ * p.1 * t, t⁻¹ * p.2 * t)) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          obtain ⟨h1p, h2p, hmul⟩ := hp
          refine ⟨?_, ?_, ?_⟩
          · have := (hcls_conj c₁ t⁻¹ p.1).mp h1p
            simpa [mul_assoc] using this
          · have := (hcls_conj c₂ t⁻¹ p.2).mp h2p
            simpa [mul_assoc] using this
          · rw [show t⁻¹ * p.1 * t * (t⁻¹ * p.2 * t) = t⁻¹ * (p.1 * p.2) * t by group,
              hmul, ← ht]
            group
        · intro p₁ _ p₂ _ hp
          have ha := congrArg Prod.fst hp
          have hb := congrArg Prod.snd hp
          have h1eq : p₁.1 = p₂.1 := by
            have := congrArg (fun z => t * z * t⁻¹) ha
            simpa [mul_assoc] using this
          have h2eq : p₁.2 = p₂.2 := by
            have := congrArg (fun z => t * z * t⁻¹) hb
            simpa [mul_assoc] using this
          exact Prod.ext h1eq h2eq
        · intro q hq
          simp only [mem_filter, mem_univ, true_and] at hq
          obtain ⟨h1q, h2q, hmul⟩ := hq
          refine ⟨(t * q.1 * t⁻¹, t * q.2 * t⁻¹), ?_, Prod.ext (by group) (by group)⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨(hcls_conj c₁ t q.1).mp h1q, (hcls_conj c₂ t q.2).mp h2q, ?_⟩
          rw [show t * q.1 * t⁻¹ * (t * q.2 * t⁻¹) = t * (q.1 * q.2) * t⁻¹ by group, hmul, ht]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
        (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun c₃ _ => ?_
      change ∑ x ∈ cls c₃, _ = (M c₃ c₂ : ℂ) • ∑ x ∈ cls c₃, ρ x
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [M, Matrix.of_apply]
      rw [h2 c₃ x hx, Int.cast_natCast]
    have hLHS : S c₁ * S c₂ = (ω c₁ * ω c₂) • LinearMap.id := by
      rw [hS_eq c₁, hS_eq c₂]
      apply LinearMap.ext; intro v
      simp [Module.End.mul_apply, smul_smul, mul_comm]
    have hRHS : (∑ c₃ : Cl, (M c₃ c₂ : ℂ) • S c₃) =
        (∑ c₃ : Cl, (M c₃ c₂ : ℂ) * ω c₃) • LinearMap.id := by
      simp_rw [hS_eq, smul_smul]
      rw [← Finset.sum_smul]
    rw [hLHS, hRHS] at hprod_eq
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hev := LinearMap.congr_fun hprod_eq v
    exact smul_left_injective ℂ hv hev
  have hω_ne : ω ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (ConjClasses.mk (1 : T))
    have hcls1 : cls (ConjClasses.mk (1 : T)) = {1} := by
      ext x
      simp only [cls, mem_filter, mem_univ, true_and, mem_singleton,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
    have hout1 : (ConjClasses.mk (1 : T)).out = 1 := by
      have hm : ConjClasses.mk (ConjClasses.mk (1 : T)).out = ConjClasses.mk (1 : T) :=
        Quotient.out_eq _
      exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hm)
    dsimp only [ω] at h1
    rw [hcls1, Finset.card_singleton, Nat.cast_one, one_mul, hout1, ρ.char_one,
      div_self hd_ne] at h1
    exact one_ne_zero h1
  let A : Matrix Cl Cl ℤ := M.transpose
  have heig : (ω c₁ • (1 : Matrix Cl Cl ℂ) - A.map (Int.castRingHom ℂ)).mulVec ω = 0 := by
    funext c₂
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Matrix.transpose_apply, A, smul_eq_mul,
      Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ c₃ : Cl, ω c₁ * (if c₂ = c₃ then 1 else 0) * ω c₃) = ω c₁ * ω c₂ := by
      rw [Finset.sum_eq_single c₂]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ c₂)).elim
    rw [h1, sub_eq_zero]
    exact hM_mul c₂
  have hdet : (ω c₁ • (1 : Matrix Cl Cl ℂ) - A.map (Int.castRingHom ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨ω, hω_ne, heig⟩
  have haeval : Polynomial.aeval (ω c₁) A.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    rw [Matrix.eval_charpoly]
    convert hdet using 2
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hint : IsIntegral ℤ (ω c₁) := ⟨A.charpoly, A.charpoly_monic, haeval⟩
  have hchar_eq : ρ.character c₁.out = ρ.character g := by
    have hm : ConjClasses.mk c₁.out = ConjClasses.mk g := Quotient.out_eq c₁
    obtain ⟨s, hs⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hm)
    rw [← hs, ρ.char_conj]
  have hcls_eq : cls c₁ = C := by
    ext x
    simp only [cls, mem_filter, mem_univ, true_and, c₁, ConjClasses.mk_eq_mk_iff_isConj, hC]
    exact ⟨IsConj.symm, IsConj.symm⟩
  dsimp only [ω] at hint
  rwa [hcls_eq, hchar_eq] at hint

private lemma nextCoeff_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun r => Polynomial.X - Polynomial.C r).prod).nextCoeff = -s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, neg_zero,
      Polynomial.nextCoeff, if_pos Polynomial.natDegree_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, neg_add]
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm2 : (s.map fun r => Polynomial.X - Polynomial.C r).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
    rw [hm1.nextCoeff_mul hm2, ih, Polynomial.nextCoeff_X_sub_C a]

private lemma char_eq_sum_roots_of_unity {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (g : T) :
    let n : ℕ := Nat.card T
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    ∃ e : Fin (Module.finrank ℂ V) → ℕ,
      ρ.character g = ∑ j : Fin (Module.finrank ℂ V), ζ ^ e j := by
  intro n ζ
  classical
  have hn_pos : 0 < n := Nat.card_pos
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    LinearMap.toMatrix b b (ρ g)
  have hpow : (ρ g) ^ n = 1 := by
    rw [← map_pow, pow_card_eq_one', map_one]
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hroots_pow : ∀ r ∈ M.charpoly.roots, r ^ n = 1 := by
    intro r hr
    have hroot : M.charpoly.IsRoot r := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hr
    change ((LinearMap.toMatrix b b (ρ g)).charpoly).IsRoot r at hroot
    rw [LinearMap.charpoly_toMatrix (ρ g) b] at hroot
    have heig : Module.End.HasEigenvalue (ρ g) r :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) r).mpr hroot
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hvpow : ((ρ g) ^ n) v = r ^ n • v := by
      clear hroot heig hsplits hr
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul,
          mul_comm]
    rw [hpow, Module.End.one_apply] at hvpow
    have h1 : (1 : ℂ) • v = r ^ n • v := by simpa using hvpow
    exact (smul_left_injective ℂ hv.2 h1).symm
  have hdeg : M.charpoly.roots.card = Module.finrank ℂ V := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have htr : ρ.character g = M.charpoly.roots.sum := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (ρ g),
      Matrix.trace_eq_neg_charpoly_nextCoeff]
    conv_lhs => rw [hsplits.eq_prod_roots_of_monic M.charpoly_monic]
    rw [nextCoeff_prod_X_sub_C, neg_neg]
  let L : List ℂ := M.charpoly.roots.toList
  have hlen : L.length = Module.finrank ℂ V := by
    rw [Multiset.length_toList, hdeg]
  have hL_pow : ∀ j : Fin (Module.finrank ℂ V), ∃ k : ℕ, ζ ^ k = L.get (j.cast hlen.symm) := by
    intro j
    have hmem : L.get (j.cast hlen.symm) ∈ M.charpoly.roots :=
      Multiset.mem_toList.mp (List.get_mem L _)
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one (hroots_pow _ hmem)
    exact ⟨k, hk⟩
  choose e he using hL_pow
  refine ⟨e, ?_⟩
  rw [htr]
  have hlsum : ∀ (l : List ℂ), l.sum = ∑ j : Fin l.length, l.get j := fun l => by
    induction l with
    | nil => rw [List.sum_nil]; exact (Fin.sum_univ_zero _).symm
    | cons a l ih =>
      rw [List.sum_cons, ih]
      exact (Fin.sum_univ_succ fun j : Fin (a :: l).length => (a :: l).get j).symm
  calc
    M.charpoly.roots.sum = L.sum := by rw [Multiset.sum_toList]
    _ = ∑ j : Fin L.length, L.get j := hlsum L
    _ = ∑ j : Fin (Module.finrank ℂ V), L.get (j.cast hlen.symm) :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
    _ = ∑ j : Fin (Module.finrank ℂ V), ζ ^ e j :=
      Finset.sum_congr rfl fun j _ => (he j).symm

private lemma isIntegral_char_apply {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (g : T) : IsIntegral ℤ (ρ.character g) := by
  let n : ℕ := Nat.card T
  have hn_pos : 0 < n := Nat.card_pos
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  obtain ⟨e, he⟩ := char_eq_sum_roots_of_unity ρ g
  rw [he]
  refine IsIntegral.sum _ fun j _ => ?_
  refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn_pos.ne', ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, sub_eq_zero]
  change (ζ ^ e j) ^ n = 1
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

private lemma scalar_of_norm_char_eq_dim {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (g : T) (hd : 0 < Module.finrank ℂ V)
    (hnorm : ‖ρ.character g‖ = (Module.finrank ℂ V : ℝ)) :
    ∃ u : ℂ, ρ g = u • LinearMap.id := by
  classical
  let n : ℕ := Nat.card T
  let d : ℕ := Module.finrank ℂ V
  have hn_pos : 0 < n := Nat.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) by dsimp only [ζ]; push_cast; ring_nf]
    exact Complex.norm_exp_ofReal_mul_I _
  let u : ℂ := ρ.character g / (d : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, hnorm, Complex.norm_natCast, div_self hd_pos.ne']
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (ρ g)
  have hpow : (ρ g) ^ n = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hroots_pow : ∀ r ∈ M.charpoly.roots, r ^ n = 1 := by
    intro r hr
    have hroot : M.charpoly.IsRoot r := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hr
    change ((LinearMap.toMatrix b b (ρ g)).charpoly).IsRoot r at hroot
    rw [LinearMap.charpoly_toMatrix (ρ g) b] at hroot
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) r).mpr hroot).exists_hasEigenvector
    have hvpow : ((ρ g) ^ n) v = r ^ n • v := by
      clear hroot hsplits hr
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul,
          mul_comm]
    rw [hpow, Module.End.one_apply] at hvpow
    exact (smul_left_injective ℂ hv.2 (by simpa using hvpow)).symm
  have hroots_norm : ∀ r ∈ M.charpoly.roots, ‖r‖ = 1 := by
    intro r hr
    have h := congrArg (‖·‖) (hroots_pow r hr)
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) hn_pos.ne').mp h
  have hdeg : M.charpoly.roots.card = d := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have htr : ρ.character g = M.charpoly.roots.sum := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (ρ g),
      Matrix.trace_eq_neg_charpoly_nextCoeff]
    conv_lhs => rw [hsplits.eq_prod_roots_of_monic M.charpoly_monic]
    rw [nextCoeff_prod_X_sub_C, neg_neg]
  have hall_eq : ∀ r ∈ M.charpoly.roots, r = u := by
    have hre_sum : (M.charpoly.roots.map fun r => (r * u⁻¹).re).sum = (d : ℝ) := by
      calc
        (M.charpoly.roots.map fun r => (r * u⁻¹).re).sum
            = ((M.charpoly.roots.map fun r => r * u⁻¹).sum).re := by
              clear htr hdeg hroots_norm hroots_pow
              induction M.charpoly.roots using Multiset.induction_on with
              | empty => simp
              | cons a s ih =>
                rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
                  Complex.add_re, ih]
        _ = (M.charpoly.roots.sum * u⁻¹).re := by
              congr 1
              clear htr hdeg hroots_norm hroots_pow
              induction M.charpoly.roots using Multiset.induction_on with
              | empty => simp
              | cons a s ih => simp [ih, add_mul]
        _ = (ρ.character g * u⁻¹).re := by rw [htr]
        _ = (d : ℝ) := by
              have hχ_ne : ρ.character g ≠ 0 := by
                intro h0; rw [h0, norm_zero] at hnorm; linarith
              have : ρ.character g * u⁻¹ = (d : ℂ) := by
                dsimp only [u]
                field_simp [hu_ne, hχ_ne, (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)]
              rw [this, Complex.natCast_re]
    have hre_le : ∀ r ∈ M.charpoly.roots, (r * u⁻¹).re ≤ 1 := by
      intro r hr
      calc (r * u⁻¹).re ≤ ‖r * u⁻¹‖ := Complex.re_le_norm _
        _ = ‖r‖ * ‖u‖⁻¹ := by rw [norm_mul, norm_inv]
        _ = 1 := by rw [hroots_norm r hr, hu_norm]; norm_num
    intro r hr
    have hre_eq : (r * u⁻¹).re = 1 := by
      by_contra hne
      have hlt : (r * u⁻¹).re < 1 := lt_of_le_of_ne (hre_le r hr) hne
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr
      have hsum_lt : (M.charpoly.roots.map fun x => (x * u⁻¹).re).sum < (d : ℝ) := by
        rw [hs, Multiset.map_cons, Multiset.sum_cons]
        have hrest_gen : ∀ t : Multiset ℂ, (∀ x ∈ t, (x * u⁻¹).re ≤ 1) →
            (t.map fun x => (x * u⁻¹).re).sum ≤ (t.card : ℝ) := fun t ht => by
          induction t using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
            linarith [ht a (Multiset.mem_cons_self a t),
              ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)]
        have hrest := hrest_gen s fun x hx => hre_le x (hs ▸ Multiset.mem_cons_of_mem hx)
        have hcard : (s.card : ℝ) + 1 = (d : ℝ) := by
          have := congrArg Multiset.card hs
          rw [Multiset.card_cons, hdeg] at this
          exact_mod_cast this.symm
        linarith
      linarith
    have hnm : ‖r * u⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hroots_norm r hr, hu_norm]; norm_num
    have him : (r * u⁻¹).im = 0 := by
      have hsq : (r * u⁻¹).re ^ 2 + (r * u⁻¹).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnm, one_pow]
      rw [hre_eq] at hsq
      nlinarith
    have hone : r * u⁻¹ = 1 := Complex.ext hre_eq him
    exact eq_of_mul_inv_eq_one hone
  let p : Polynomial ℂ := minpoly ℂ (ρ g)
  have hp_dvd_char : p ∣ M.charpoly := by
    rw [LinearMap.charpoly_toMatrix (ρ g) b]
    exact LinearMap.minpoly_dvd_charpoly (ρ g)
  have hp_dvd_xn : p ∣ (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ) := by
    refine minpoly.dvd ℂ (ρ g) ?_
    simp [hpow]
  have hxn_sep : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial ℂ).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn_pos.ne') one_ne_zero
  have hp_sqfree : Squarefree p := hxn_sep.squarefree.squarefree_of_dvd hp_dvd_xn
  have hp_monic : p.Monic := minpoly.monic (LinearMap.isIntegral (ρ g))
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_roots_sub : ∀ r ∈ p.roots, r = u := fun r hr =>
    hall_eq r (Multiset.subset_of_le (Polynomial.roots.le_of_dvd M.charpoly_monic.ne_zero hp_dvd_char) hr)
  have hp_nodup : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.of_dvd hxn_sep hp_dvd_xn)
  have hp_card_le : p.roots.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ p.roots.card := by omega
    obtain ⟨r₁, hr₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < p.roots.card))
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr₁
    have hscard : 0 < s.card := by
      have := congrArg Multiset.card hs; rw [Multiset.card_cons] at this; omega
    obtain ⟨r₂, hr₂⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hscard)
    have heq : r₁ = r₂ := (hp_roots_sub r₁ hr₁).trans
      (hp_roots_sub r₂ (hs ▸ Multiset.mem_cons_of_mem hr₂)).symm
    rw [hs, Multiset.nodup_cons] at hp_nodup
    exact hp_nodup.1 (heq ▸ hr₂)
  have hp_pos : 0 < p.roots.card := by
    have : Nontrivial V := Module.finrank_pos_iff.mp hd
    have : Nontrivial (V →ₗ[ℂ] V) := ⟨0, LinearMap.id, fun h => by
      obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (LinearMap.congr_fun h.symm v)⟩
    rw [← Polynomial.Splits.natDegree_eq_card_roots hp_splits]
    exact minpoly.natDegree_pos (LinearMap.isIntegral (ρ g))
  have hp_card : p.roots.card = 1 := le_antisymm hp_card_le hp_pos
  have hp_roots_eq : p.roots = {u} := by
    obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hp_card
    have hru : r = u := hp_roots_sub r (hr ▸ Multiset.mem_singleton_self r)
    rw [hr, hru]
  have hp_eq : p = Polynomial.X - Polynomial.C u := by
    rw [hp_splits.eq_prod_roots_of_monic hp_monic, hp_roots_eq]
    simp
  have haev : Polynomial.aeval (ρ g) (Polynomial.X - Polynomial.C u) = 0 := by
    rw [← hp_eq]; exact minpoly.aeval ℂ (ρ g)
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at haev
  exact ⟨u, sub_eq_zero.mp haev⟩

private lemma burnside_vanish_lemma {T : Type} [Group T] [Fintype T]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ T V) (g : T) (hd : 0 < Module.finrank ℂ V)
    (hint : IsIntegral ℤ (ρ.character g / (Module.finrank ℂ V : ℂ)))
    (hne : ρ.character g ≠ 0)
    (hlt : ‖ρ.character g‖ < (Module.finrank ℂ V : ℝ)) : False := by
  classical
  let n : ℕ := Nat.card T
  let d : ℕ := Module.finrank ℂ V
  have hn_pos : 0 < n := Nat.card_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  obtain ⟨e, he⟩ := char_eq_sum_roots_of_unity ρ g
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hζ_alg : IsAlgebraic ℚ ζ :=
    ⟨Polynomial.X ^ n - 1, (Polynomial.monic_X_pow_sub_C 1 hn_pos.ne').ne_zero, by
      simp [hζ.pow_eq_one]⟩
  have : IsCyclotomicExtension {n} ℚ K := by
    change IsCyclotomicExtension {n} ℚ K.toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_alg]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  let ζK : K := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩
  let y : K := (∑ j : Fin d, ζK ^ e j) / (d : K)
  have hy_coe : (y : ℂ) = ρ.character g / (d : ℂ) := by
    rw [he]
    push_cast [y, ζK]
    rfl
  have hy_ne : y ≠ 0 := by
    intro h0
    have : (y : ℂ) = 0 := by rw [h0]; rfl
    rw [hy_coe] at this
    exact hne ((div_eq_zero_iff.mp this).resolve_right (Nat.cast_ne_zero.mpr hd.ne'))
  have hy_int : IsIntegral ℤ y := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hint
    refine ⟨p, hp_monic, ?_⟩
    apply Subtype.ext
    change ((Polynomial.eval₂ (Int.castRingHom K) y p : K) : ℂ) = 0
    have hmap : ((Polynomial.eval₂ (Int.castRingHom K) y p : K) : ℂ) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (y : ℂ) p := by
      have h := Polynomial.hom_eval₂ p (Int.castRingHom K) (K.val.toRingHom) y
      have hcomp : K.val.toRingHom.comp (Int.castRingHom K) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [hcomp] at h
      exact h
    rw [hmap, hy_coe]
    exact hp_eval
  have hnorm_le : ∀ σ : K ≃ₐ[ℚ] K, ‖((σ y : K) : ℂ)‖ ≤ 1 := by
    intro σ
    have hσζ_pow : ((σ ζK : K) : ℂ) ^ n = 1 := by
      have h1 : ζK ^ n = 1 := Subtype.ext hζ.pow_eq_one
      have h2 : (σ ζK) ^ n = 1 := by rw [← map_pow, h1, map_one]
      exact congrArg Subtype.val h2
    have hσζ_norm : ‖((σ ζK : K) : ℂ)‖ = 1 := by
      have h := congrArg (‖·‖) hσζ_pow
      rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn_pos.ne').mp h
    have hσy : ((σ y : K) : ℂ) = (∑ j : Fin d, ((σ ζK : K) : ℂ) ^ e j) / (d : ℂ) := by
      have : σ y = (∑ j : Fin d, (σ ζK) ^ e j) / (d : K) := by
        simp [y, map_div₀, map_sum, map_pow, map_natCast]
      rw [this]
      push_cast
      rfl
    rw [hσy, norm_div, Complex.norm_natCast, div_le_one hd_pos]
    calc ‖∑ j : Fin d, ((σ ζK : K) : ℂ) ^ e j‖
        ≤ ∑ j : Fin d, ‖((σ ζK : K) : ℂ) ^ e j‖ := norm_sum_le _ _
      _ = ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_pow, hσζ_norm, one_pow]
      _ = (d : ℝ) := by simp
  have hnorm_refl : ‖(((AlgEquiv.refl : K ≃ₐ[ℚ] K) y : K) : ℂ)‖ < 1 := by
    change ‖(y : ℂ)‖ < 1
    rw [hy_coe, norm_div, Complex.norm_natCast, div_lt_one hd_pos]
    exact hlt
  let N : ℚ := Algebra.norm ℚ y
  have hN_ne : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy_ne
  have hN_int : IsIntegral ℤ N := Algebra.isIntegral_norm ℚ hy_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hN_int
  have hz' : (z : ℚ) = N := by simpa using hz
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hz'; exact hN_ne hz'.symm
  have hprod : (algebraMap ℚ K) N = ∏ σ : K ≃ₐ[ℚ] K, σ y :=
    Algebra.norm_eq_prod_automorphisms ℚ y
  have habs_lt : |(z : ℝ)| < 1 := by
    have hc : ((z : ℚ) : ℂ) = ∏ σ : K ≃ₐ[ℚ] K, ((σ y : K) : ℂ) := by
      have h1 := congrArg (fun x : K => (x : ℂ)) hprod
      rw [← hz'] at h1
      simpa [map_prod] using h1
    have hnorm_eq : |(z : ℝ)| = ∏ σ : K ≃ₐ[ℚ] K, ‖((σ y : K) : ℂ)‖ := by
      have := congrArg (‖·‖) hc
      rw [norm_prod] at this
      simpa using this
    rw [hnorm_eq]
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun σ : K ≃ₐ[ℚ] K => ‖((σ y : K) : ℂ)‖) (Finset.mem_univ (AlgEquiv.refl : K ≃ₐ[ℚ] K))
    rw [← hsplit]
    have hrest_le : (∏ σ ∈ Finset.univ.erase (AlgEquiv.refl : K ≃ₐ[ℚ] K),
        ‖((σ y : K) : ℂ)‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun σ _ => hnorm_le σ)
    have hrest_nn : 0 ≤ ∏ σ ∈ Finset.univ.erase (AlgEquiv.refl : K ≃ₐ[ℚ] K),
        ‖((σ y : K) : ℂ)‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg (((AlgEquiv.refl : K ≃ₐ[ℚ] K) y : K) : ℂ)]
  have hz_ge : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : 1 ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast h1
  linarith

private lemma simple_not_prime_power_class {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x)
    (g : T) (hg : g ≠ 1) (q c : ℕ) (hq : q.Prime)
    (hcard : Nat.card (MulAction.orbit (ConjAct T) g) = q ^ c) : False := by
  classical
  have hcls_eq : Nat.card (MulAction.orbit (ConjAct T) g) =
      (Finset.univ.filter fun x : T => IsConj g x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x
    simp only [MulAction.mem_orbit_iff, mem_filter, mem_univ, true_and, isConj_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨ConjAct.ofConjAct t, by rw [ConjAct.smul_def]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨ConjAct.toConjAct t, by rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]⟩
  have hccard : (Finset.univ.filter fun x : T => IsConj g x).card = q ^ c := by
    rw [← hcls_eq, hcard]
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, pow_zero] at hccard
    have hsing : (Finset.univ.filter fun x : T => IsConj g x) = {g} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨mem_univ _, IsConj.refl g⟩, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hccard
      have hxg : x = y := Finset.mem_singleton.mp (hy ▸ hx)
      have hgg : g = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_filter.mpr ⟨mem_univ _, IsConj.refl g⟩)
      exact hxg.trans hgg.symm
    have hcent : g ∈ center T := by
      rw [mem_center_iff]
      intro t
      have hm : t * g * t⁻¹ ∈ Finset.univ.filter fun x : T => IsConj g x := by
        simp only [mem_filter, mem_univ, true_and]
        exact isConj_iff.mpr ⟨t, rfl⟩
      rw [hsing, mem_singleton] at hm
      have := congrArg (· * t) hm
      simpa [mul_assoc] using this
    have hcb : center T = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T) inferInstance).resolve_right fun htop => by
        obtain ⟨a, b, hab⟩ := hna
        exact hab (mem_center_iff.mp (show b ∈ center T by rw [htop]; trivial) a)
    exact hg (mem_bot.mp (hcb ▸ hcent))
  let ρreg : Representation ℂ T (T → ℂ) :=
    { toFun := fun t =>
        { toFun := fun v x => v (t⁻¹ * x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext; intro v; funext x; change v ((1 : T)⁻¹ * x) = v x; simp
      map_mul' := by
        intro s t; apply LinearMap.ext; intro v; funext x
        change v ((s * t)⁻¹ * x) = v (t⁻¹ * (s⁻¹ * x)); simp [mul_assoc] }
  have hreg_char : ∀ x : T, ρreg.character x = if x = 1 then (Nat.card T : ℂ) else 0 := by
    intro x
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ T),
      Matrix.trace]
    by_cases hx : x = 1
    · subst hx
      simp [Nat.card_eq_fintype_card]
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro t _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      change (Pi.single t (1 : ℂ) : T → ℂ) (x⁻¹ * t) = 0
      exact Pi.single_eq_of_ne
        (fun h => hx (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul t).symm)))) _
  obtain ⟨L, hL⟩ := complex_decomp_irred ρreg
  let homDim : IrredPiece T → IrredPiece T → ℕ := IrredPiece.homDim
  have hhom_eq_iff : ∀ (p₁ p₂ : IrredPiece T),
      (homDim p₁ p₂ : ℂ) = (Nat.card T : ℂ)⁻¹ *
        ∑ x : T, p₂.char x * p₁.char x⁻¹ := by
    intro p₁ p₂
    let := p₁.addComm; let := p₁.mod; let := p₁.fd; have := p₁.irred
    let := p₂.addComm; let := p₂.mod; let := p₂.fd; have := p₂.irred
    have : Invertible (Nat.card T : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact (p₁.ρ.card_inv_mul_sum_char_mul_char_eq_finrank p₂.ρ).symm
  have hsum_mult : ∀ (p₀ : IrredPiece T),
      (L.map fun p => (homDim p p₀ : ℂ)).sum = (p₀.dim : ℂ) := by
    intro p₀
    let := p₀.addComm; let := p₀.mod; let := p₀.fd; have := p₀.irred
    have : Invertible (Nat.card T : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have h1 : (Nat.card T : ℂ)⁻¹ * ∑ x : T, p₀.char x * ρreg.character x⁻¹ =
        (Module.finrank ℂ p₀.V : ℂ) := by
      simp_rw [hreg_char, inv_eq_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, IrredPiece.char, p₀.ρ.char_one]
      field_simp [Nat.cast_ne_zero.mpr Nat.card_pos.ne']
    change (L.map fun p => (homDim p p₀ : ℂ)).sum = (Module.finrank ℂ p₀.V : ℂ)
    rw [← h1]
    simp_rw [hL, hhom_eq_iff]
    have haux : ∀ (l : List (IrredPiece T)),
        (l.map fun p => (Nat.card T : ℂ)⁻¹ * ∑ x : T, p₀.char x * p.char x⁻¹).sum =
        (Nat.card T : ℂ)⁻¹ * ∑ x : T, p₀.char x * (l.map fun p => p.char x⁻¹).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        rw [List.map_cons, List.sum_cons, ih, ← mul_add, ← Finset.sum_add_distrib]
        congr 2; ext x; simp [mul_add]
    exact haux L
  have hhom_one_or_zero : ∀ (p₁ p₂ : IrredPiece T), homDim p₁ p₂ = 0 ∨ homDim p₁ p₂ = 1 := by
    intro p₁ p₂
    let := p₁.addComm; let := p₁.mod; let := p₁.fd; have := p₁.irred
    let := p₂.addComm; let := p₂.mod; let := p₂.fd; have := p₂.irred
    by_cases h0 : homDim p₁ p₂ = 0
    · exact Or.inl h0
    right
    have hpos : 0 < Module.finrank ℂ (p₁.ρ.IntertwiningMap p₂.ρ) := Nat.pos_of_ne_zero h0
    obtain ⟨φ, hφ_ne⟩ : ∃ φ : p₁.ρ.IntertwiningMap p₂.ρ, φ ≠ 0 := by
      by_contra! hall
      have : Subsingleton (p₁.ρ.IntertwiningMap p₂.ρ) := ⟨fun a b => by rw [hall a, hall b]⟩
      exact hpos.ne' (Module.finrank_zero_of_subsingleton)
    have hφ_int : ∀ (t : T) (v : p₁.V), φ (p₁.ρ t v) = p₂.ρ t (φ v) := fun t v => by
      have := LinearMap.congr_fun (φ.isIntertwining' t) v
      exact this
    have hker_ne : (⟨LinearMap.ker φ.toLinearMap, fun t v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        change φ (p₁.ρ t v) = 0
        rw [hφ_int t v]
        have hv' : φ v = 0 := hv
        rw [hv', map_zero]⟩ : Subrepresentation p₁.ρ) ≠ ⊤ := by
      intro ht
      apply hφ_ne
      apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
      have hv : v ∈ LinearMap.ker φ.toLinearMap := by
        have ht' : LinearMap.ker φ.toLinearMap = ⊤ := congrArg Subrepresentation.toSubmodule ht
        rw [ht']; trivial
      exact hv
    have hker_bot : LinearMap.ker φ.toLinearMap = ⊥ := by
      have := (IsSimpleOrder.eq_bot_or_eq_top
        (⟨LinearMap.ker φ.toLinearMap, fun t v hv => by
          rw [LinearMap.mem_ker] at hv ⊢
          change φ (p₁.ρ t v) = 0
          rw [hφ_int t v]
          have hv' : φ v = 0 := hv
          rw [hv', map_zero]⟩ : Subrepresentation p₁.ρ)).resolve_right hker_ne
      exact congrArg Subrepresentation.toSubmodule this
    have hrange_ne : (⟨LinearMap.range φ.toLinearMap, fun t v hv => by
        obtain ⟨u, rfl⟩ := hv
        exact ⟨p₁.ρ t u, hφ_int t u⟩⟩ : Subrepresentation p₂.ρ) ≠ ⊥ := by
      intro hb
      apply hφ_ne
      apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
      have hmem : φ v ∈ LinearMap.range φ.toLinearMap := ⟨v, rfl⟩
      have hb' : LinearMap.range φ.toLinearMap = ⊥ := congrArg Subrepresentation.toSubmodule hb
      rw [hb'] at hmem; exact hmem
    have hrange_top : LinearMap.range φ.toLinearMap = ⊤ := by
      have := (IsSimpleOrder.eq_bot_or_eq_top
        (⟨LinearMap.range φ.toLinearMap, fun t v hv => by
          obtain ⟨u, rfl⟩ := hv
          exact ⟨p₁.ρ t u, hφ_int t u⟩⟩ : Subrepresentation p₂.ρ)).resolve_left hrange_ne
      exact congrArg Subrepresentation.toSubmodule this
    let e : p₁.V ≃ₗ[ℂ] p₂.V :=
      LinearEquiv.ofBijective φ.toLinearMap
        ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
    have hinv_inter : ∀ (t : T) (v : p₂.V), e.symm (p₂.ρ t v) = p₁.ρ t (e.symm v) := by
      intro t v
      apply e.injective
      change φ (e.symm (p₂.ρ t v)) = φ (p₁.ρ t (e.symm v))
      rw [show φ (e.symm (p₂.ρ t v)) = p₂.ρ t v from e.apply_symm_apply _,
        hφ_int t (e.symm v), show φ (e.symm v) = v from e.apply_symm_apply _]
    have : Nontrivial p₁.V := irred_nontrivial p₁.ρ
    have hspan : ∀ ψ : p₁.ρ.IntertwiningMap p₂.ρ, ∃ c : ℂ, ψ = c • φ := by
      intro ψ
      have hcomm : ∀ t : T, (e.symm.toLinearMap.comp ψ.toLinearMap).comp (p₁.ρ t) =
          (p₁.ρ t).comp (e.symm.toLinearMap.comp ψ.toLinearMap) := by
        intro t; apply LinearMap.ext; intro v
        change e.symm (ψ (p₁.ρ t v)) = p₁.ρ t (e.symm (ψ v))
        have hψi : ψ (p₁.ρ t v) = p₂.ρ t (ψ v) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun (ψ.isIntertwining' t) v
        rw [hψi, hinv_inter t (ψ v)]
      obtain ⟨c, hc⟩ := schur_commute_scalar p₁.ρ _ hcomm
      refine ⟨c, Representation.IntertwiningMap.ext <| LinearMap.ext fun v => ?_⟩
      have hv := LinearMap.congr_fun hc v
      have := congrArg e hv
      have h1 : e (e.symm (ψ v)) = ψ v := e.apply_symm_apply _
      have h2 : e ((c • (LinearMap.id : p₁.V →ₗ[ℂ] p₁.V)) v) = c • φ v := by
        change e (c • v) = c • φ v
        rw [e.map_smul]; rfl
      change e (e.symm (ψ v)) = e ((c • (LinearMap.id : p₁.V →ₗ[ℂ] p₁.V)) v) at this
      rw [h1, h2] at this
      exact this
    let bmap : ℂ →ₗ[ℂ] p₁.ρ.IntertwiningMap p₂.ρ :=
      { toFun := fun c => c • φ
        map_add' := fun a b => add_smul a b φ
        map_smul' := fun a b => smul_assoc a b φ }
    have hbij : Function.Bijective bmap := by
      refine ⟨fun a b h => ?_, fun ψ => ?_⟩
      · have h0 : (a - b) • φ = 0 := by rw [sub_smul, sub_eq_zero]; exact h
        by_contra hne
        have : φ = 0 := by
          have := congrArg ((a - b)⁻¹ • ·) h0
          simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using this
        exact hφ_ne this
      · obtain ⟨c, hc⟩ := hspan ψ
        exact ⟨c, hc.symm⟩
    change Module.finrank ℂ (p₁.ρ.IntertwiningMap p₂.ρ) = 1
    rw [← (LinearEquiv.ofBijective bmap hbij).finrank_eq, Module.finrank_self]
  have hhom_char_eq : ∀ (p₁ p₂ : IrredPiece T), homDim p₁ p₂ = 1 →
      ∀ x : T, (letI := p₁.addComm; letI := p₁.mod; letI := p₁.fd; p₁.ρ.character x) =
        (letI := p₂.addComm; letI := p₂.mod; letI := p₂.fd; p₂.ρ.character x) := by
    intro p₁ p₂ h1 x
    let := p₁.addComm; let := p₁.mod; let := p₁.fd; have := p₁.irred
    let := p₂.addComm; let := p₂.mod; let := p₂.fd; have := p₂.irred
    obtain ⟨φ, hφ_ne⟩ : ∃ φ : p₁.ρ.IntertwiningMap p₂.ρ, φ ≠ 0 := by
      by_contra! hall
      have : Subsingleton (p₁.ρ.IntertwiningMap p₂.ρ) := ⟨fun a b => by rw [hall a, hall b]⟩
      have : homDim p₁ p₂ = 0 := Module.finrank_zero_of_subsingleton
      omega
    have hφ_int : ∀ (t : T) (v : p₁.V), φ (p₁.ρ t v) = p₂.ρ t (φ v) := fun t v => by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun (φ.isIntertwining' t) v
    have hker_bot : LinearMap.ker φ.toLinearMap = ⊥ := by
      have hne : (⟨LinearMap.ker φ.toLinearMap, fun t v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        change φ (p₁.ρ t v) = 0
        rw [hφ_int t v]
        have hv' : φ v = 0 := hv
        rw [hv', map_zero]⟩ :
        Subrepresentation p₁.ρ) ≠ ⊤ := fun ht => hφ_ne <|
          Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
            have ht' : LinearMap.ker φ.toLinearMap = ⊤ := congrArg Subrepresentation.toSubmodule ht
            have hv : v ∈ LinearMap.ker φ.toLinearMap := by rw [ht']; trivial
            exact hv
      exact congrArg Subrepresentation.toSubmodule
        ((IsSimpleOrder.eq_bot_or_eq_top _).resolve_right hne)
    have hrange_top : LinearMap.range φ.toLinearMap = ⊤ := by
      have hne : (⟨LinearMap.range φ.toLinearMap, fun t v hv => by
        obtain ⟨u, rfl⟩ := hv; exact ⟨p₁.ρ t u, hφ_int t u⟩⟩ :
        Subrepresentation p₂.ρ) ≠ ⊥ := fun hb => hφ_ne <|
          Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
            have hb' : LinearMap.range φ.toLinearMap = ⊥ := congrArg Subrepresentation.toSubmodule hb
            have hmem : φ v ∈ LinearMap.range φ.toLinearMap := ⟨v, rfl⟩
            rw [hb'] at hmem; exact hmem
      exact congrArg Subrepresentation.toSubmodule
        ((IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne)
    let e : p₁.V ≃ₗ[ℂ] p₂.V := LinearEquiv.ofBijective φ.toLinearMap
      ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
    have hconj : e.conj (p₁.ρ x) = p₂.ρ x := LinearMap.ext fun v => by
      change φ (p₁.ρ x (e.symm v)) = p₂.ρ x v
      rw [hφ_int x (e.symm v), show φ (e.symm v) = v from e.apply_symm_apply _]
    change LinearMap.trace ℂ p₁.V (p₁.ρ x) = LinearMap.trace ℂ p₂.V (p₂.ρ x)
    rw [← hconj, LinearMap.trace_conj']
  -- Sum over distinct character values in L, weighted by multiplicity = dimension!
  let charOf : IrredPiece T → T → ℂ := IrredPiece.char
  let dimOf : IrredPiece T → ℕ := IrredPiece.dim
  let chars : Finset (T → ℂ) := (L.map charOf).toFinset
  have hchar_unique : ∀ (p₁ p₂ : IrredPiece T),
      homDim p₁ p₂ = 1 ↔ charOf p₁ = charOf p₂ := by
    intro p₁ p₂
    constructor
    · intro h1; funext x; exact hhom_char_eq p₁ p₂ h1 x
    · intro hch
      have hne0 : homDim p₁ p₂ ≠ 0 := by
        intro h0
        have heq1 := hhom_eq_iff p₁ p₂
        have heq2 := hhom_eq_iff p₁ p₁
        rw [h0, Nat.cast_zero] at heq1
        have hsame : (homDim p₁ p₁ : ℂ) = 0 := by
          rw [heq2, show (Nat.card T : ℂ)⁻¹ * ∑ x : T, p₁.char x * p₁.char x⁻¹ =
              (Nat.card T : ℂ)⁻¹ * ∑ x : T, p₂.char x * p₁.char x⁻¹ by
            congr 1; apply Finset.sum_congr rfl; intro x _
            change charOf p₁ x * charOf p₁ x⁻¹ = charOf p₂ x * charOf p₁ x⁻¹
            rw [hch], ← heq1]
        have h11_ne : homDim p₁ p₁ ≠ 0 := by
          let := p₁.addComm; let := p₁.mod; let := p₁.fd; have := p₁.irred
          have : Nontrivial p₁.V := irred_nontrivial p₁.ρ
          intro hz
          have : Subsingleton (p₁.ρ.IntertwiningMap p₁.ρ) := Module.finrank_zero_iff.mp hz
          have hid : (LinearMap.id : p₁.V →ₗ[ℂ] p₁.V) = 0 :=
            congrArg Representation.IntertwiningMap.toLinearMap
              (Subsingleton.elim (⟨LinearMap.id, fun _ => rfl⟩ : p₁.ρ.IntertwiningMap p₁.ρ) 0)
          obtain ⟨v, hv⟩ := exists_ne (0 : p₁.V)
          exact hv (LinearMap.congr_fun hid v)
        have h11 : homDim p₁ p₁ = 1 := (hhom_one_or_zero p₁ p₁).resolve_left h11_ne
        rw [h11, Nat.cast_one] at hsame
        exact one_ne_zero hsame
      exact (hhom_one_or_zero p₁ p₂).resolve_left hne0
  have hmult_eq : ∀ (p₀ : IrredPiece T),
      (L.countP fun p => decide (charOf p = charOf p₀)) = dimOf p₀ := by
    intro p₀
    have hsm := hsum_mult p₀
    have hlhs : (L.map fun p => (homDim p p₀ : ℂ)).sum =
        ((L.countP fun p => decide (charOf p = charOf p₀)) : ℂ) := by
      have haux : ∀ l : List (IrredPiece T), (l.map fun p => (homDim p p₀ : ℂ)).sum =
          ((l.countP fun p => decide (charOf p = charOf p₀)) : ℂ) := fun l => by
        induction l with
        | nil => simp
        | cons p l ih =>
          rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
          rcases hhom_one_or_zero p p₀ with h0 | h1
          · have hne : charOf p ≠ charOf p₀ := fun h => by
              have := (hchar_unique p p₀).mpr h; omega
            simp [h0, hne]
          · have heq : charOf p = charOf p₀ := (hchar_unique p p₀).mp h1
            simp [h1, heq, add_comm]
      exact haux L
    rw [hlhs] at hsm
    exact_mod_cast hsm
  have hsum_grouped : (L.map fun p => charOf p g).sum =
      ∑ χ ∈ chars,
        (if h : ∃ p ∈ L, charOf p = χ then (dimOf h.choose : ℂ) * χ g else 0) := by
    have h1 : ∀ (l : List (IrredPiece T)), (l.map fun p => charOf p g).sum =
        ∑ χ ∈ (l.map charOf).toFinset, (l.countP fun p => decide (charOf p = χ) : ℂ) * χ g := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons]
        have hchars : (List.map charOf (p :: l)).toFinset = insert (charOf p) (l.map charOf).toFinset := by
          simp
        change charOf p g + (l.map fun r => charOf r g).sum =
          ∑ χ ∈ (List.map charOf (p :: l)).toFinset,
            ((List.countP (fun r => decide (charOf r = χ)) (p :: l)) : ℂ) * χ g
        have hterm : ∀ χ ∈ (List.map charOf (p :: l)).toFinset,
            ((List.countP (fun r => decide (charOf r = χ)) (p :: l)) : ℂ) * χ g =
            (if charOf p = χ then χ g else 0) +
            ((List.countP (fun r => decide (charOf r = χ)) l) : ℂ) * χ g := by
          intro χ _
          rw [List.countP_cons]
          by_cases hc : charOf p = χ <;> simp [hc, add_mul, add_comm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_eq, if_pos (by simp)]
        · rw [ih, hchars]
          by_cases hm : charOf p ∈ (l.map charOf).toFinset
          · rw [Finset.insert_eq_of_mem hm]
          · rw [Finset.sum_insert hm]
            have hz : l.countP (fun r => decide (charOf r = charOf p)) = 0 := by
              rw [List.countP_eq_zero]
              intro r hr hdec
              have heq : charOf r = charOf p := of_decide_eq_true hdec
              exact hm (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, heq⟩))
            simp [hz]
    rw [h1 L]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hex : ∃ p ∈ L, charOf p = χ := by
      simpa [chars] using hχ
    rw [dif_pos hex]
    congr 1
    have hc := hmult_eq hex.choose
    rw [hex.choose_spec.2] at hc
    exact_mod_cast hc
  -- Identify the trivial character χ_triv = fun _ => 1 in chars
  let χtriv : T → ℂ := fun _ => 1
  have htriv_dim1 : ∀ p : IrredPiece T, charOf p = χtriv ↔ dimOf p = 1 := by
    intro p
    let := p.addComm; let := p.mod; let := p.fd; have := p.irred
    constructor
    · intro h
      have h1 : charOf p 1 = 1 := congrFun h 1
      change p.ρ.character 1 = 1 at h1
      rw [p.ρ.char_one] at h1
      exact_mod_cast h1
    · intro hd1
      have hker_norm : (MonoidHom.ker p.ρ).Normal := inferInstance
      have hker_top : MonoidHom.ker p.ρ = ⊤ := by
        refine hker_norm.eq_bot_or_eq_top.resolve_left ?_
        intro hb
        obtain ⟨a, b, hab⟩ := hna
        apply hab
        apply (MonoidHom.ker_eq_bot_iff p.ρ).mp hb
        rw [map_mul, map_mul]
        have hcomm : ∀ (f₁ f₂ : p.V →ₗ[ℂ] p.V), f₁ * f₂ = f₂ * f₁ := by
          intro f₁ f₂
          have : Nontrivial p.V := irred_nontrivial p.ρ
          obtain ⟨v₀, hv₀⟩ := exists_ne (0 : p.V)
          have hspan : ∀ v : p.V, ∃ c : ℂ, v = c • v₀ := by
            intro v
            have hs : Submodule.span ℂ {v₀} = ⊤ :=
              Submodule.eq_top_of_finrank_eq
                (by rw [finrank_span_singleton hv₀, show Module.finrank ℂ p.V = dimOf p from rfl, hd1])
            exact Submodule.mem_span_singleton.mp (hs.symm ▸ Submodule.mem_top) |>.imp
              fun c hc => hc.symm
          obtain ⟨c₁, hc₁⟩ := hspan (f₁ v₀)
          obtain ⟨c₂, hc₂⟩ := hspan (f₂ v₀)
          apply LinearMap.ext; intro v
          obtain ⟨c, rfl⟩ := hspan v
          simp only [Module.End.mul_apply, map_smul, hc₁, hc₂, smul_smul, mul_comm]
        exact hcomm (p.ρ a) (p.ρ b)
      funext x
      have hx : p.ρ x = 1 := MonoidHom.mem_ker.mp (hker_top ▸ trivial)
      change LinearMap.trace ℂ p.V (p.ρ x) = 1
      rw [hx, show (1 : p.V →ₗ[ℂ] p.V) = 1 from rfl, LinearMap.trace_one,
        show Module.finrank ℂ p.V = dimOf p from rfl, hd1, Nat.cast_one]
  have htriv_mem : χtriv ∈ chars := by
    let ρtriv : Representation ℂ T ℂ :=
      { toFun := fun _ => LinearMap.id
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have : ρtriv.IsIrreducible := by
      have : Nontrivial (Subrepresentation ρtriv) :=
        ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule e)⟩
      exact IsSimpleOrder.mk fun W => by
        by_cases h : W.toSubmodule = ⊥
        · left; exact Subrepresentation.toSubmodule_injective h
        · right
          obtain ⟨z, hz, hz0⟩ : ∃ z ∈ W.toSubmodule, z ≠ 0 := by
            by_contra! hall; exact h ((Submodule.eq_bot_iff _).mpr hall)
          apply Subrepresentation.toSubmodule_injective
          apply top_unique; intro w _
          have : w = (w * z⁻¹) • z := by simp [smul_eq_mul, inv_mul_cancel_right₀ hz0]
          rw [this]; exact W.toSubmodule.smul_mem _ hz
    let ptriv : IrredPiece T := ⟨ℂ, inferInstance, inferInstance, inferInstance, ρtriv, inferInstance⟩
    have hsm := hmult_eq ptriv
    have hdim1 : dimOf ptriv = 1 := Module.finrank_self ℂ
    rw [hdim1] at hsm
    have hpos : 0 < L.countP (fun p => decide (charOf p = charOf ptriv)) := by omega
    obtain ⟨p, hpL, hdec⟩ := List.countP_pos_iff.mp hpos
    have hpeq : charOf p = χtriv := by
      have := of_decide_eq_true hdec
      rw [this]
      funext x
      change LinearMap.trace ℂ ℂ LinearMap.id = 1
      simp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hpL, hpeq⟩)
  have hterm_int : ∀ χ ∈ chars.erase χtriv,
      ∃ S : ℂ, IsIntegral ℤ S ∧
        (if h : ∃ p ∈ L, charOf p = χ then (dimOf h.choose : ℂ) * χ g else 0) =
        (q : ℂ) * S := by
    intro χ hχ
    have hne_triv : χ ≠ χtriv := (Finset.mem_erase.mp hχ).1
    have hmem : χ ∈ chars := (Finset.mem_erase.mp hχ).2
    have hex : ∃ p ∈ L, charOf p = χ := by simpa [chars] using hmem
    rw [dif_pos hex]
    let p := hex.choose
    have hpeq : charOf p = χ := hex.choose_spec.2
    let := p.addComm; let := p.mod; let := p.fd; have := p.irred
    have : Nontrivial p.V := irred_nontrivial p.ρ
    let d : ℕ := Module.finrank ℂ p.V
    have hd_gt1 : 1 < d := by
      have hpos : 0 < d := Module.finrank_pos
      by_contra hle
      have hd1 : d = 1 := by omega
      exact hne_triv (hpeq.symm.trans ((htriv_dim1 p).mpr hd1))
    by_cases hqd : q ∣ d
    · obtain ⟨m, hm⟩ := hqd
      refine ⟨(m : ℂ) * p.ρ.character g, (isIntegral_natCast m).mul (isIntegral_char_apply p.ρ g), ?_⟩
      change (d : ℂ) * χ g = _
      rw [← hpeq, show (d : ℂ) = (q : ℂ) * (m : ℂ) by exact_mod_cast hm, mul_assoc]
      rfl
    · have hcop : Nat.Coprime d (q ^ c) := (hq.coprime_iff_not_dvd.mpr hqd).symm.pow_right c
      have hω_int : IsIntegral ℤ ((q ^ c : ℂ) * p.ρ.character g / (d : ℂ)) := by
        let C : Finset T := Finset.univ.filter fun x : T => IsConj g x
        have hC_card : C.card = q ^ c := hccard
        have h := class_sum_omega_integral p.ρ g C (fun x => by simp [C])
        rw [hC_card, Nat.cast_pow] at h
        exact h
      have hχ_int : IsIntegral ℤ (p.ρ.character g) := isIntegral_char_apply p.ρ g
      have hdiv_int : IsIntegral ℤ (p.ρ.character g / (d : ℂ)) := by
        have hlin : p.ρ.character g / (d : ℂ) =
            (Nat.gcdA d (q ^ c) : ℂ) * p.ρ.character g +
            (Nat.gcdB d (q ^ c) : ℂ) * ((q ^ c : ℂ) * p.ρ.character g / (d : ℂ)) := by
          have h1 : (d : ℂ) * (Nat.gcdA d (q ^ c) : ℂ) +
              (q ^ c : ℂ) * (Nat.gcdB d (q ^ c) : ℂ) = 1 := by
            have := Nat.gcd_eq_gcd_ab d (q ^ c)
            rw [hcop.gcd_eq_one] at this
            exact_mod_cast this.symm
          have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hdne]
          linear_combination -h1 * p.ρ.character g
        rw [hlin]
        exact ((isIntegral_intCast _).mul hχ_int).add ((isIntegral_intCast _).mul hω_int)
      have hnot_scal : ¬ ∃ lam : ℂ, p.ρ g = lam • LinearMap.id := by
        rintro ⟨lam, hlam⟩
        let Z : Subgroup T :=
          { carrier := {x | ∃ a : ℂ, p.ρ x = a • LinearMap.id}
            one_mem' := ⟨1, by rw [map_one, one_smul]; rfl⟩
            mul_mem' := by
              rintro x y ⟨a, ha⟩ ⟨b, hb⟩
              refine ⟨a * b, ?_⟩
              rw [map_mul, ha, hb]; apply LinearMap.ext; intro v
              simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
                map_smul, smul_smul, mul_comm]
            inv_mem' := by
              rintro x ⟨a, ha⟩
              have ha_ne : a ≠ 0 := by
                intro h0; rw [h0, zero_smul] at ha
                have := congrArg (· * p.ρ x⁻¹) ha
                rw [← map_mul, mul_inv_cancel, map_one, zero_mul] at this
                obtain ⟨v, hv⟩ := exists_ne (0 : p.V)
                exact hv (LinearMap.congr_fun this v)
              refine ⟨a⁻¹, ?_⟩
              apply LinearMap.ext; intro v
              have h1 : p.ρ x (p.ρ x⁻¹ v) = v := by
                rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              rw [ha, LinearMap.smul_apply, LinearMap.id_apply] at h1
              have := congrArg (a⁻¹ • ·) h1
              simpa [smul_smul, inv_mul_cancel₀ ha_ne] using this }
        have hZn : Z.Normal := ⟨by
          rintro x ⟨a, ha⟩ t
          refine ⟨a, ?_⟩
          rw [map_mul, map_mul, ha]
          apply LinearMap.ext; intro v
          simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
          congr 1
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
        have hZne : Z ≠ ⊥ := fun hb => hg (mem_bot.mp (hb ▸ ⟨lam, hlam⟩))
        have hZtop : Z = ⊤ := hZn.eq_bot_or_eq_top.resolve_left hZne
        have : Nontrivial p.V := irred_nontrivial p.ρ
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : p.V)
        let W : Subrepresentation p.ρ :=
          { toSubmodule := Submodule.span ℂ {v₀}
            apply_mem_toSubmodule := by
              intro t v hv
              obtain ⟨a, ha⟩ := (show t ∈ Z by rw [hZtop]; trivial)
              rw [ha, LinearMap.smul_apply, LinearMap.id_apply]
              exact Submodule.smul_mem _ _ hv }
        have hWne : W ≠ ⊥ := fun hb => hv₀ <| by
          have : v₀ ∈ W.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
          rw [hb] at this; exact this
        have hWtop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hWne
        have hd1 : d = 1 := by
          change Module.finrank ℂ p.V = 1
          have := congrArg (fun M : Submodule ℂ p.V => Module.finrank ℂ M)
            (congrArg Subrepresentation.toSubmodule hWtop)
          rw [show (⊤ : Subrepresentation p.ρ).toSubmodule = ⊤ from rfl,
            finrank_top, finrank_span_singleton hv₀] at this
          exact this.symm
        omega
      have hchar_zero : p.ρ.character g = 0 := by
        by_contra hnz
        have hnorm_le : ‖p.ρ.character g‖ ≤ (d : ℝ) := by
          obtain ⟨e, he⟩ := char_eq_sum_roots_of_unity p.ρ g
          rw [he]
          let n : ℕ := Nat.card T
          have hζn : ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))‖ = 1 := by
            rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) * Complex.I) by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          calc ‖∑ j : Fin d, Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ e j‖
              ≤ ∑ j : Fin d, ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ e j‖ :=
                norm_sum_le _ _
            _ = ∑ _j : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
                rw [norm_pow, hζn, one_pow]
            _ = (d : ℝ) := by simp
        have hlt : ‖p.ρ.character g‖ < (d : ℝ) :=
          lt_of_le_of_ne hnorm_le fun heq => hnot_scal (scalar_of_norm_char_eq_dim p.ρ g (by omega) heq)
        exact burnside_vanish_lemma p.ρ g (by omega) hdiv_int hnz hlt
      refine ⟨0, isIntegral_zero, ?_⟩
      change (d : ℂ) * χ g = _
      rw [← hpeq]; change (d : ℂ) * p.ρ.character g = _; simp [hchar_zero]
  choose Sfun hSint hSeq using hterm_int
  have hreg0 : (0 : ℂ) = 1 + (q : ℂ) * ∑ χ : {x // x ∈ chars.erase χtriv}, Sfun χ.1 χ.2 := by
    have h0 : ρreg.character g = 0 := by simp [hreg_char, hg]
    rw [hL g, hsum_grouped, ← Finset.add_sum_erase _ _ htriv_mem] at h0
    have htriv_term :
        (if h : ∃ p ∈ L, charOf p = χtriv then (dimOf h.choose : ℂ) * χtriv g else 0) = 1 := by
      have hex : ∃ p ∈ L, charOf p = χtriv := by simpa [chars] using htriv_mem
      rw [dif_pos hex, (htriv_dim1 hex.choose).mp hex.choose_spec.2]
      simp [χtriv]
    rw [htriv_term] at h0
    have hrest : ∑ χ ∈ chars.erase χtriv,
        (if h : ∃ p ∈ L, charOf p = χ then (dimOf h.choose : ℂ) * χ g else 0) =
        (q : ℂ) * ∑ χ : {x // x ∈ chars.erase χtriv}, Sfun χ.1 χ.2 := by
      rw [Finset.mul_sum, ← Finset.sum_attach (s := chars.erase χtriv)]
      refine Finset.sum_congr rfl fun χ _ => hSeq χ.1 χ.2
    rw [hrest] at h0
    exact h0.symm
  have hsum_int : IsIntegral ℤ (∑ χ : {x // x ∈ chars.erase χtriv}, Sfun χ.1 χ.2) :=
    IsIntegral.sum _ fun χ _ => hSint χ.1 χ.2
  have hneg_inv_eq : (-(1 / (q : ℚ) : ℚ) : ℂ) = ∑ χ : {x // x ∈ chars.erase χtriv}, Sfun χ.1 χ.2 := by
    have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    push_cast
    rw [eq_comm, ← neg_div, eq_div_iff hqne]
    linear_combination -hreg0
  have hq_int : IsIntegral ℤ (-(1 / (q : ℚ) : ℚ)) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hsum_int
    refine ⟨p, hp_monic, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (Int.castRingHom ℚ) (-(1 / (q : ℚ))) p) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (-(1 / (q : ℚ) : ℚ) : ℂ) p := by
      have h := Polynomial.hom_eval₂ p (Int.castRingHom ℚ) (algebraMap ℚ ℂ) (-(1 / (q : ℚ)))
      have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [hc] at h
      simpa only [map_neg, map_div₀, map_one, map_natCast, Rat.cast_neg, Rat.cast_div,
        Rat.cast_one, Rat.cast_natCast] using h
    change algebraMap ℚ ℂ (Polynomial.eval₂ (Int.castRingHom ℚ) (-(1 / (q : ℚ))) p) =
      algebraMap ℚ ℂ 0
    rw [hmap, hneg_inv_eq, map_zero]
    exact hp_eval
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hmul : z * (q : ℤ) = -1 := by
    have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hz' : (z : ℚ) = -(1 / (q : ℚ) : ℚ) := by simpa using hz
    have : ((z * (q : ℤ) : ℤ) : ℚ) = (-1 : ℚ) := by
      push_cast; rw [hz']; field_simp [hqne]
    exact_mod_cast this
  have hqdvd : (q : ℤ) ∣ 1 := ⟨-z, by linarith⟩
  have hle : q ≤ 1 := by
    have : (q : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hqdvd
    exact_mod_cast this
  exact hq.two_le.not_gt (by omega)

private lemma simple_three_prime_divisors {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) :
    3 ≤ (Nat.card T).primeFactors.card := by
  have hnt : Nontrivial T := by
    obtain ⟨x, y, hxy⟩ := hna
    exact ⟨x, y, fun h => hxy (by rw [h])⟩
  have hcard_gt1 : 1 < Nat.card T := Finite.one_lt_card_iff_nontrivial.mpr hnt
  by_contra hlt
  have hle2 : (Nat.card T).primeFactors.card ≤ 2 := by omega
  have hne0 : (Nat.card T).primeFactors.card ≠ 0 := by
    intro h0
    have hne := (Nat.nonempty_primeFactors.mpr hcard_gt1).card_pos
    omega
  by_cases h1 : (Nat.card T).primeFactors.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    have : Fact p.Prime := ⟨hpp⟩
    have hpg : IsPGroup p T := IsPGroup.of_card <| by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := T)).ne'
      rw [← hprod, Finsupp.prod, show (Nat.card T).factorization.support = (Nat.card T).primeFactors
        from Nat.support_factorization _, hp, Finset.prod_singleton]
    have hc_nt : Nontrivial (center T) := hpg.center_nontrivial
    have hcb : center T = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T) inferInstance).resolve_right fun htop => by
        obtain ⟨a, b, hab⟩ := hna
        exact hab (mem_center_iff.mp (show b ∈ center T by rw [htop]; trivial) a)
    exact (not_subsingleton (center T)) (by rw [hcb]; infer_instance)
  · have h2 : (Nat.card T).primeFactors.card = 2 := by omega
    obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.mp h2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hpqs ▸ Finset.mem_insert_self p {q})
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors
      (hpqs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have : Fact p.Prime := ⟨hpp⟩
    have : Fact q.Prime := ⟨hqp⟩
    let a := (Nat.card T).factorization p
    let b := (Nat.card T).factorization q
    have hT_eq : Nat.card T = p ^ a * q ^ b := by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := T)).ne'
      rw [← hprod, Finsupp.prod, show (Nat.card T).factorization.support = (Nat.card T).primeFactors
        from Nat.support_factorization _, hpqs, Finset.prod_pair hpq]
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
      have : q ∈ (Nat.card T).primeFactors := hpqs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have := (Nat.mem_primeFactors.mp this).2.1
      rw [hT_eq, h0, pow_zero, mul_one] at this
      exact hpq ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow this)).symm
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q T))
    have hQ_card : Nat.card Q = q ^ b := by
      rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show (Nat.card T).factorization q = b from rfl]
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hQ_card]; exact one_lt_pow₀ hqp.one_lt hb_pos.ne')
    have : Nontrivial (center Q) := Q.isPGroup'.center_nontrivial
    obtain ⟨z, hz_ne⟩ := exists_ne (1 : center Q)
    have hz1 : (z.1.1 : T) ≠ 1 := fun h => hz_ne (Subtype.ext (Subtype.ext h))
    have hQ_le : (Q : Subgroup T) ≤ centralizer ({z.1.1} : Set T) := by
      intro x hx
      rw [mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact congrArg Subtype.val ((mem_center_iff.mp z.2 ⟨x, hx⟩).symm)
    have horb_eq : Nat.card (MulAction.orbit (ConjAct T) z.1.1) =
        (centralizer ({z.1.1} : Set T)).index := by
      have hstab : MulAction.stabilizer (ConjAct T) z.1.1 =
          (centralizer ({z.1.1} : Set T)).comap ConjAct.ofConjAct.toMonoidHom := by
        ext t
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
        change _ ↔ ConjAct.ofConjAct t ∈ centralizer ({z.1.1} : Set T)
        rw [mem_centralizer_iff]
        constructor
        · intro h m hm
          rw [Set.mem_singleton_iff.mp hm]
          have h1 : ConjAct.ofConjAct t * z.1.1 = z.1.1 * ConjAct.ofConjAct t :=
            eq_mul_of_mul_inv_eq h
          exact h1.symm
        · intro h
          have h1 : z.1.1 * ConjAct.ofConjAct t = ConjAct.ofConjAct t * z.1.1 :=
            h z.1.1 (Set.mem_singleton _)
          exact mul_inv_eq_of_eq_mul h1.symm
      have hco : Nat.card (MulAction.orbit (ConjAct T) z.1.1) =
          (MulAction.stabilizer (ConjAct T) z.1.1).index := by
        rw [Subgroup.index, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct T) z.1.1)]
      rw [hco, hstab]
      exact Subgroup.index_comap_of_surjective _ ConjAct.ofConjAct.surjective
    have horb_dvd : Nat.card (MulAction.orbit (ConjAct T) z.1.1) ∣ p ^ a := by
      rw [horb_eq]
      have hdvd : (centralizer ({z.1.1} : Set T)).index ∣ (Q : Subgroup T).index :=
        Subgroup.index_dvd_of_le hQ_le
      have hQidx : (Q : Subgroup T).index = p ^ a := by
        have hm := (Q : Subgroup T).index_mul_card
        rw [hQ_card, hT_eq] at hm
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hqp.pos b) hm
      rwa [hQidx] at hdvd
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hpp).mp horb_dvd
    exact simple_not_prime_power_class hna z.1.1 hz1 p c hpp hc

/-! === Part 2: Burnside's normal p-complement theorem and Sylow index bounds === -/

private lemma simple_minFac_sq_dvd {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) :
    (Nat.card T).minFac ^ 2 ∣ Nat.card T := by
  have hnt : Nontrivial T := by obtain ⟨x, y, hxy⟩ := hna; exact ⟨x, y, fun h => hxy (by rw [h])⟩
  have hgt1 : 1 < Nat.card T := Finite.one_lt_card_iff_nontrivial.mpr hnt
  let p := (Nat.card T).minFac
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnsq
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p T))
  have hPcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity]
    have h1 : 1 ≤ (Nat.card T).factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.card_pos (α := T)).ne').mp (Nat.minFac_dvd _)
    have h2 : ¬ 2 ≤ (Nat.card T).factorization p := fun hge =>
      hnsq (Nat.dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd _ _))
    have heq : (Nat.card T).factorization p = 1 := by omega
    rw [heq, pow_one]
  have : IsCyclic P := isCyclic_of_prime_card hPcard
  have hcomp := IsCyclic.isComplement' (rfl : (Nat.card T).minFac = p) (P := P) inferInstance
  let K := (MonoidHom.transferSylow P (IsCyclic.normalizer_le_centralizer rfl inferInstance)).ker
  have hKn : K.Normal := inferInstance
  rcases hKn.eq_bot_or_eq_top with hbot | htop
  · have hPtop : (P : Subgroup T) = ⊤ := by
      have hm := hcomp.card_mul_card
      change Nat.card K * Nat.card P = Nat.card T at hm
      rw [hbot, Subgroup.card_bot, one_mul] at hm
      exact Subgroup.eq_top_of_card_eq _ hm
    have hTcard : Nat.card T = p := by rw [← Subgroup.card_top, ← hPtop, hPcard]
    have : IsCyclic T := isCyclic_of_prime_card hTcard
    obtain ⟨x, y, hxy⟩ := hna
    exact hxy (IsCyclic.commGroup.mul_comm x y)
  · have hPbot : (P : Subgroup T) = ⊥ := by
      have hdisj := hcomp.disjoint
      change Disjoint K (P : Subgroup T) at hdisj
      rw [htop, disjoint_iff, top_inf_eq] at hdisj
      exact hdisj
    have : Nat.card P = 1 := by rw [hPbot, Subgroup.card_bot]
    exact hp.ne_one (hPcard.symm.trans this)

private lemma simple_sylow_normalizer_not_le_centralizer
    {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x)
    (p : ℕ) (hp : p.Prime) (hpT : p ∣ Nat.card T) (P : Sylow p T) :
    ¬ (normalizer (P : Subgroup T) ≤ centralizer (P : Set T)) := by
  intro hle
  have : Fact p.Prime := ⟨hp⟩
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hle
  let K := (MonoidHom.transferSylow P hle).ker
  have hKn : K.Normal := inferInstance
  rcases hKn.eq_bot_or_eq_top with hbot | htop
  · have hPtop : (P : Subgroup T) = ⊤ := by
      have hm := hcomp.card_mul_card
      change Nat.card K * Nat.card P = Nat.card T at hm
      rw [hbot, Subgroup.card_bot, one_mul] at hm
      exact Subgroup.eq_top_of_card_eq _ hm
    have hPab : ∀ x y : T, x * y = y * x := by
      intro x y
      have hy : y ∈ (P : Subgroup T) := by rw [hPtop]; trivial
      have hx : x ∈ (P : Subgroup T) := by rw [hPtop]; trivial
      exact hle (le_normalizer hy) x hx
    obtain ⟨x, y, hxy⟩ := hna
    exact hxy (hPab x y)
  · have hPbot : (P : Subgroup T) = ⊥ := by
      have hdisj := hcomp.disjoint
      change Disjoint K (P : Subgroup T) at hdisj
      rw [htop, disjoint_iff, top_inf_eq] at hdisj
      exact hdisj
    have hndvd : ¬ p ∣ Nat.card T := by
      rw [← Subgroup.card_top, ← htop]
      exact MonoidHom.not_dvd_card_ker_transferSylow P hle
    exact hndvd hpT

/-! === Part 3: Alternating group embeddings, small-index elimination, and orbit bounds === -/

private lemma simple_embed_alt_index {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤) :
    Nat.card T ∣ H.index.factorial / 2 ∧
    Nat.card H ∣ (H.index - 1).factorial / 2 ∧
    5 ≤ H.index := by
  classical
  let e : (T ⧸ H) ≃ Fin H.index :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; rfl)
  let φ : T →* Equiv.Perm (Fin H.index) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom T (T ⧸ H))
  have hφ_inj : Function.Injective φ := by
    apply φ.ker_eq_bot_iff.mp
    refine (inferInstance : φ.ker.Normal).eq_bot_or_eq_top.resolve_right ?_
    intro htop
    have h1 : ∀ t : T, t ∈ H := by
      intro t
      have htker : φ t = 1 := MonoidHom.mem_ker.mp (htop ▸ trivial)
      have hfix : (t : T) • ((1 : T) : T ⧸ H) = ((1 : T) : T ⧸ H) := by
        have := congrArg (fun σ : Equiv.Perm (Fin H.index) => σ (e ((1 : T) : T ⧸ H))) htker
        simpa [φ, Equiv.permCongrHom, Equiv.permCongr_apply] using congrArg e.symm this
      simpa using QuotientGroup.eq.mp hfix
    exact ht (top_unique fun t _ => h1 t)
  have hsign_triv : ∀ t : T, Equiv.Perm.sign (φ t) = 1 := by
    let ψ : T →* ℤˣ := Equiv.Perm.sign.comp φ
    have hker : ψ.ker = ⊤ := by
      refine (inferInstance : ψ.ker.Normal).eq_bot_or_eq_top.resolve_left ?_
      intro hb
      have hinj : Function.Injective ψ := ψ.ker_eq_bot_iff.mp hb
      obtain ⟨x, y, hxy⟩ := hna
      exact hxy (hinj (by rw [map_mul, map_mul, mul_comm]))
    intro t
    exact MonoidHom.mem_ker.mp (show t ∈ ψ.ker by rw [hker]; trivial)
  have hge2 : 1 < H.index := by
    by_contra hlt2
    have hle1 : H.index ≤ 1 := by omega
    have : Subsingleton (Fin H.index) := Finite.card_le_one_iff_subsingleton.mp (by simpa using hle1)
    obtain ⟨x, y, hxy⟩ := hna
    exact hxy (hφ_inj (Equiv.ext fun z => Subsingleton.elim _ _))
  have : Nontrivial (Fin H.index) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; exact hge2)
  let φA : T →* alternatingGroup (Fin H.index) :=
    { toFun := fun t => ⟨φ t, Equiv.Perm.mem_alternatingGroup.mpr (hsign_triv t)⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y) }
  have hφA_inj : Function.Injective φA := fun x y h => hφ_inj (congrArg Subtype.val h)
  have hAc_eq : Nat.card (alternatingGroup (Fin H.index)) = H.index.factorial / 2 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  have hge5 : 5 ≤ H.index := by
    by_contra hlt
    have hle4 : H.index ≤ 4 := by omega
    have hT_le : Nat.card T ≤ 12 := by
      have hdvd : Nat.card T ∣ H.index.factorial / 2 :=
        hAc_eq ▸ Subgroup.card_dvd_of_injective φA hφA_inj
      have hpos : 0 < H.index.factorial / 2 := by rw [← hAc_eq]; exact Nat.card_pos
      have h12 : H.index.factorial / 2 ≤ 12 := by
        have hcases : H.index = 2 ∨ H.index = 3 ∨ H.index = 4 := by omega
        rcases hcases with hk | hk | hk <;> rw [hk] <;> norm_num
      exact (Nat.le_of_dvd hpos hdvd).trans h12
    have h3 : 3 ≤ (Nat.card T).primeFactors.card := simple_three_prime_divisors hna
    have hge30 : 30 ≤ Nat.card T := by
      by_contra hlt30
      have : (Nat.card T).primeFactors.prod id ≤ Nat.card T :=
        Nat.le_of_dvd Nat.card_pos (Nat.prod_primeFactors_dvd _)
      have hprimes : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 3 ≤ S.card → 30 ≤ S.prod id := by
        intro S hS hSc
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S1 := S.erase a
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < S1.card)
        let S2 := S1.erase b
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega : 0 < S2.card)
        have hsub : {a, b, c} ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ha
          · exact (Finset.mem_erase.mp hb).2
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
        have hpa := hS a ha
        have hpb := hS b (Finset.mem_erase.mp hb).2
        have hpc := hS c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
        have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
        have hprod_le : ({a, b, c} : Finset ℕ).prod id ≤ S.prod id :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => (hS p hp).one_le
        have habc : 30 ≤ a * b * c := by
          have ha2 := hpa.two_le; have hb2 := hpb.two_le; have hc2 := hpc.two_le
          have h34 : ∀ x : ℕ, x.Prime → 3 ≤ x → x ≤ 4 → x = 3 := by
            intro x hx h3 h4; interval_cases x
            · rfl
            · norm_num at hx
          have hne2 : ∀ x y : ℕ, x.Prime → y.Prime → x ≠ y → x = 2 → 3 ≤ y := by
            intro x y _ hy hxy hx2; have := hy.two_le; omega
          by_cases ha_e : a = 2
          · have hb3 : 3 ≤ b := hne2 a b hpa hpb hab ha_e
            have hc3 : 3 ≤ c := hne2 a c hpa hpc hac ha_e
            have hbc5 : 5 ≤ b ∨ 5 ≤ c := by
              by_contra hlt5; push Not at hlt5
              exact hbc ((h34 b hpb hb3 (by omega)).trans (h34 c hpc hc3 (by omega)).symm)
            subst ha_e; rcases hbc5 with hb5 | hc5 <;> nlinarith
          · have ha3 : 3 ≤ a := by omega
            by_cases hb_e : b = 2
            · have hc3 : 3 ≤ c := hne2 b c hpb hpc hbc hb_e
              have hac5 : 5 ≤ a ∨ 5 ≤ c := by
                by_contra hlt5; push Not at hlt5
                exact hac ((h34 a hpa ha3 (by omega)).trans (h34 c hpc hc3 (by omega)).symm)
              subst hb_e; rcases hac5 with ha5 | hc5 <;> nlinarith
            · have hb3 : 3 ≤ b := by omega
              by_cases hc_e : c = 2
              · have hab5 : 5 ≤ a ∨ 5 ≤ b := by
                  by_contra hlt5; push Not at hlt5
                  exact hab ((h34 a hpa ha3 (by omega)).trans (h34 b hpb hb3 (by omega)).symm)
                subst hc_e; rcases hab5 with ha5 | hb5 <;> nlinarith
              · have hc3 : 3 ≤ c := by omega
                have ha5 : 5 ≤ a ∨ 5 ≤ b ∨ 5 ≤ c := by
                  by_contra hall; push Not at hall
                  exact hab ((h34 a hpa ha3 (by omega)).trans (h34 b hpb hb3 (by omega)).symm)
                rcases ha5 with h5 | h5 | h5
                · have : 45 ≤ a * b * c := by
                    calc 45 = 5 * 3 * 3 := by norm_num
                      _ ≤ a * b * c := by gcongr
                  omega
                · have : 45 ≤ a * b * c := by
                    calc 45 = 3 * 5 * 3 := by norm_num
                      _ ≤ a * b * c := by gcongr
                  omega
                · have : 45 ≤ a * b * c := by
                    calc 45 = 3 * 3 * 5 := by norm_num
                      _ ≤ a * b * c := by gcongr
                  omega
        calc 30 ≤ a * b * c := habc
          _ = ({a, b, c} : Finset ℕ).prod id := by
              rw [Finset.prod_insert (by simp [hab, hac]),
                Finset.prod_insert (by simp [hbc]), Finset.prod_singleton]
              simp [mul_assoc]
          _ ≤ S.prod id := hprod_le
      have := hprimes (Nat.card T).primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) h3
      omega
    omega
  have hT_dvd : Nat.card T ∣ H.index.factorial / 2 :=
    hAc_eq ▸ Subgroup.card_dvd_of_injective φA hφA_inj
  let p0 : Fin H.index := e ((1 : T) : T ⧸ H)
  let X := {x : Fin H.index // x ≠ p0}
  have hXcard : Fintype.card X = H.index - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hHfix : ∀ h : H, φ h.1 p0 = p0 := by
    intro h
    change (e.permCongr (MulAction.toPerm h.1)) (e ((1 : T) : T ⧸ H)) = e ((1 : T) : T ⧸ H)
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    congr 1; exact QuotientGroup.eq.mpr (by simp [h.2])
  let rest : H →* Equiv.Perm X :=
    { toFun := fun h =>
        { toFun := fun x => ⟨φ h.1 x.1, fun he => x.2 ((φ h.1).injective (he.trans (hHfix h).symm))⟩
          invFun := fun x => ⟨(φ h.1)⁻¹ x.1, fun he => x.2 <| by
            have := congrArg (φ h.1) he
            simpa [hHfix h] using this⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ => Equiv.ext fun x => Subtype.ext (by simp [map_mul]) }
  have hrest_inj : Function.Injective rest := by
    intro h₁ h₂ h
    apply Subtype.ext
    apply hφ_inj
    apply Equiv.ext
    intro y
    by_cases hy : y = p0
    · subst hy; exact (hHfix h₁).trans (hHfix h₂).symm
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨y, hy⟩)
  have hrest_even : ∀ h : H, Equiv.Perm.sign (rest h) = 1 := by
    intro h
    have hof : Equiv.Perm.ofSubtype (rest h) = φ h.1 := Equiv.ext fun y => by
      by_cases hy : y = p0
      · subst hy
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem (rest h) (by simp), hHfix h]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (rest h) hy]; rfl
    rw [← Equiv.Perm.sign_ofSubtype (rest h), hof, hsign_triv h.1]
  let restA : H →* alternatingGroup X :=
    { toFun := fun h => ⟨rest h, Equiv.Perm.mem_alternatingGroup.mpr (hrest_even h)⟩
      map_one' := Subtype.ext (map_one rest)
      map_mul' := fun x y => Subtype.ext (map_mul rest x y) }
  have hH_dvd : Nat.card H ∣ (H.index - 1).factorial / 2 := by
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [Nat.card_eq_fintype_card, hXcard]; omega)
    have hdvd := Subgroup.card_dvd_of_injective restA (fun x y h => hrest_inj (congrArg Subtype.val h))
    have hAc : Nat.card (alternatingGroup X) = (H.index - 1).factorial / 2 := by
      rw [Nat.card_eq_fintype_card, card_alternatingGroup, hXcard]
    rwa [hAc] at hdvd
  exact ⟨hT_dvd, hH_dvd, hge5⟩

private lemma simple_alt_embedding_H {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤) :
    ∃ (φ : H →* alternatingGroup (Fin (H.index - 1))), Function.Injective φ := by
  classical
  let e : (T ⧸ H) ≃ Fin H.index :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; rfl)
  let ψ : T →* Equiv.Perm (Fin H.index) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom T (T ⧸ H))
  have hψ_inj : Function.Injective ψ := by
    apply ψ.ker_eq_bot_iff.mp
    refine (inferInstance : ψ.ker.Normal).eq_bot_or_eq_top.resolve_right ?_
    intro htop
    exact ht (top_unique fun t _ => by
      have htker : ψ t = 1 := MonoidHom.mem_ker.mp (htop ▸ trivial)
      have hfix : t • ((1 : T) : T ⧸ H) = ((1 : T) : T ⧸ H) := by
        have := congrArg (fun σ : Equiv.Perm (Fin H.index) => σ (e ((1 : T) : T ⧸ H))) htker
        simpa [ψ, Equiv.permCongrHom, Equiv.permCongr_apply] using congrArg e.symm this
      simpa using QuotientGroup.eq.mp hfix)
  have hsign : ∀ t : T, Equiv.Perm.sign (ψ t) = 1 := by
    have hker : (Equiv.Perm.sign.comp ψ).ker = ⊤ :=
      (inferInstance : (Equiv.Perm.sign.comp ψ).ker.Normal).eq_bot_or_eq_top.resolve_left fun hb => by
        obtain ⟨x, y, hxy⟩ := hna
        exact hxy ((Equiv.Perm.sign.comp ψ).ker_eq_bot_iff.mp hb (by rw [map_mul, map_mul, mul_comm]))
    intro t; exact MonoidHom.mem_ker.mp (show t ∈ (Equiv.Perm.sign.comp ψ).ker by rw [hker]; trivial)
  let p0 : Fin H.index := e ((1 : T) : T ⧸ H)
  let X := {x : Fin H.index // x ≠ p0}
  have hXcard : Fintype.card X = H.index - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eX : X ≃ Fin (H.index - 1) := Fintype.equivFinOfCardEq hXcard
  have hHfix : ∀ h : H, ψ h.1 p0 = p0 := by
    intro h
    change (e.permCongr (MulAction.toPerm h.1)) (e ((1 : T) : T ⧸ H)) = e ((1 : T) : T ⧸ H)
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    congr 1; exact QuotientGroup.eq.mpr (by simp [h.2])
  let rest : H →* Equiv.Perm X :=
    { toFun := fun h =>
        { toFun := fun x => ⟨ψ h.1 x.1, fun he => x.2 ((ψ h.1).injective (he.trans (hHfix h).symm))⟩
          invFun := fun x => ⟨(ψ h.1)⁻¹ x.1, fun he => x.2 (by
            have := congrArg (ψ h.1) he; simpa [hHfix h] using this)⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ => Equiv.ext fun x => Subtype.ext (by simp [map_mul]) }
  have hrest_inj : Function.Injective rest := fun h₁ h₂ h => Subtype.ext <| hψ_inj <|
    Equiv.ext fun y => by
      by_cases hy : y = p0
      · subst hy; exact (hHfix h₁).trans (hHfix h₂).symm
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨y, hy⟩)
  have hrest_even : ∀ h : H, Equiv.Perm.sign (rest h) = 1 := fun h => by
    have hof : Equiv.Perm.ofSubtype (rest h) = ψ h.1 := Equiv.ext fun y => by
      by_cases hy : y = p0
      · subst hy
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem (rest h) (by simp), hHfix h]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (rest h) hy]; rfl
    rw [← Equiv.Perm.sign_ofSubtype (rest h), hof, hsign h.1]
  let f : H →* Equiv.Perm (Fin (H.index - 1)) := eX.permCongrHom.toMonoidHom.comp rest
  have hf_even : ∀ h : H, Equiv.Perm.sign (f h) = 1 := fun h => by
    change Equiv.Perm.sign (eX.permCongr (rest h)) = 1
    rw [Equiv.Perm.sign_permCongr, hrest_even h]
  refine ⟨{ toFun := fun h => ⟨f h, Equiv.Perm.mem_alternatingGroup.mpr (hf_even h)⟩
            map_one' := Subtype.ext (map_one f)
            map_mul' := fun x y => Subtype.ext (map_mul f x y) },
    fun x y h => hrest_inj (eX.permCongrHom.injective (congrArg Subtype.val h))⟩

private lemma nilpotent_sylow_comm {H : Type} [Group H] [Finite H] [Group.IsNilpotent H]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : Sylow p H) (Q : Sylow q H) (x y : H) (hx : x ∈ P) (hy : y ∈ Q) :
    x * y = y * x := by
  have hPn : (P : Subgroup H).Normal := inferInstance
  have hQn : (Q : Subgroup H).Normal := inferInstance
  have hdisj : (P : Subgroup H) ⊓ (Q : Subgroup H) = ⊥ := by
    apply Subgroup.card_eq_one.mp
    have h1 : Nat.card ((P : Subgroup H) ⊓ (Q : Subgroup H) : Subgroup H) ∣ Nat.card P :=
      Subgroup.card_dvd_of_le inf_le_left
    have h2 : Nat.card ((P : Subgroup H) ⊓ (Q : Subgroup H) : Subgroup H) ∣ Nat.card Q :=
      Subgroup.card_dvd_of_le inf_le_right
    obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
    obtain ⟨b, hb⟩ := Q.isPGroup'.exists_card_eq
    rw [ha] at h1; rw [hb] at h2
    exact Nat.eq_one_of_dvd_coprimes
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd =>
        hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd)).pow a b) h1 h2
  have hcomm : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup H) ⊓ (Q : Subgroup H) :=
    ⟨by
      have h1 : y * x⁻¹ * y⁻¹ ∈ (P : Subgroup H) := hPn.conj_mem _ (P.toSubgroup.inv_mem hx) y
      have h2 : x * (y * x⁻¹ * y⁻¹) ∈ (P : Subgroup H) := P.toSubgroup.mul_mem hx h1
      rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
      exact h2,
     by
      have h1 : x * y * x⁻¹ ∈ (Q : Subgroup H) := hQn.conj_mem _ hy x
      exact Q.toSubgroup.mul_mem h1 (Q.toSubgroup.inv_mem hy)⟩
  rw [hdisj, Subgroup.mem_bot] at hcomm
  exact mul_inv_eq_one.mp (show x * y * (y * x)⁻¹ = 1 by rw [mul_inv_rev, ← mul_assoc]; exact hcomm)

private noncomputable def sylowSub {H : Type} [Group H] [Finite H]
    (p : ℕ) (hp : p.Prime) : Subgroup H :=
  letI : Fact p.Prime := ⟨hp⟩
  (Classical.arbitrary (Sylow p H) : Subgroup H)

private lemma nilpotent_sylow_iSup_eq_top {H : Type} [Group H] [Finite H] [Group.IsNilpotent H] :
    (⨆ (p : (Nat.card H).primeFactors), sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2)) =
      (⊤ : Subgroup H) := by
  let S : Subgroup H :=
    ⨆ (p : (Nat.card H).primeFactors), sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2)
  change S = ⊤
  apply Subgroup.eq_top_of_card_eq
  refine Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card S) ?_
  rw [← Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := H)).ne', Finsupp.prod,
    Nat.support_factorization]
  have hprod_dvd : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ^ (Nat.card H).factorization p ∣ Nat.card S) →
      (∏ p ∈ s, p ^ (Nat.card H).factorization p) ∣ Nat.card S := by
    intro s hs hd
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime (a ^ (Nat.card H).factorization a)
          (∏ p ∈ s, p ^ (Nat.card H).factorization p) :=
        Nat.Coprime.prod_right fun p hp =>
          ((hpa.coprime_iff_not_dvd.mpr fun hdiv =>
            ha (((Nat.prime_dvd_prime_iff_eq hpa (hs p (Finset.mem_insert_of_mem hp))).mp hdiv) ▸ hp)).pow _ _)
      exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
        (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
            (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
  refine hprod_dvd _ (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hPcard : Nat.card (sylowSub (H := H) p hpp) = p ^ (Nat.card H).factorization p := by
    dsimp only [sylowSub]
    exact (Classical.arbitrary (Sylow p H)).card_eq_multiplicity
  rw [← hPcard]
  exact Subgroup.card_dvd_of_le (le_iSup
    (fun q : (Nat.card H).primeFactors => sylowSub (H := H) q.1 (Nat.prime_of_mem_primeFactors q.2))
    ⟨p, hp⟩)

private lemma nilpotent_nonab_sylow_cube {H : Type} [Group H] [Finite H] [Group.IsNilpotent H]
    (hnab : ¬ ∀ x y : H, x * y = y * x) :
    ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ Nat.card H := by
  by_contra hno
  push Not at hno
  have hall_ab : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), ∀ x y : P, x * y = y * x := by
    intro p _ P x y
    have hndvd : ¬ p ^ 3 ∣ Nat.card H := hno p Fact.out
    obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
    let Q : Subgroup H := P.toSubgroup
    have haQ : Nat.card Q = p ^ a := ha
    have ha_le2 : a ≤ 2 := by
      by_contra hgt
      apply hndvd
      have h1 : p ^ 3 ∣ Nat.card Q := by rw [haQ]; exact Nat.pow_dvd_pow p (by omega)
      exact Nat.dvd_trans h1 (Subgroup.card_subgroup_dvd_card Q)
    have hcomm : IsMulCommutative Q := by
      by_cases h0 : a = 0
      · have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by rw [haQ, h0]; simp)
        exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
      · by_cases h1 : a = 1
        · have : IsCyclic Q := isCyclic_of_prime_card (by rw [haQ, h1, pow_one])
          exact ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
        · have h2 : a = 2 := by omega
          have ha2 : Nat.card Q = p ^ 2 := by rw [haQ, h2]
          exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) ha2
    exact hcomm.is_comm.comm x y
  have hgen := nilpotent_sylow_iSup_eq_top (H := H)
  let S : Subgroup H :=
    ⨆ (p : (Nat.card H).primeFactors), sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2)
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    have hgen_comm : ∀ (p q : (Nat.card H).primeFactors) (x y : H),
        x ∈ sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2) →
        y ∈ sylowSub (H := H) q.1 (Nat.prime_of_mem_primeFactors q.2) →
        x * y = y * x := by
      intro p q x y hx hy
      have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      by_cases hpq : p.1 = q.1
      · have hpe : p = q := Subtype.ext hpq
        subst hpe
        exact congrArg Subtype.val (hall_ab p.1 (Classical.arbitrary (Sylow p.1 H)) ⟨x, hx⟩ ⟨y, hy⟩)
      · exact nilpotent_sylow_comm hpq (Classical.arbitrary _) (Classical.arbitrary _) x y hx hy
    have hle_cent : ∀ (p : (Nat.card H).primeFactors) (x : H),
        x ∈ sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2) →
        S ≤ centralizer ({x} : Set H) := by
      intro p x hx
      refine iSup_le fun q y hy => ?_
      rw [mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff.mp hw]
      exact hgen_comm p q x y hx hy
    intro x hx y hy
    have hle2 : S ≤ centralizer (S : Set H) := by
      refine iSup_le fun p a ha => ?_
      rw [mem_centralizer_iff]
      intro b hb
      exact (mem_centralizer_iff.mp (hle_cent p a ha hb) a rfl).symm
    exact (mem_centralizer_iff.mp (hle2 hx) y hy).symm
  exact hnab fun x y =>
    hS_comm x (show x ∈ S by change x ∈ ⨆ _, _; rw [hgen]; trivial)
      y (show y ∈ S by change y ∈ ⨆ _, _; rw [hgen]; trivial)

private lemma simple_zh_sylow_bound {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤) [Group.IsNilpotent H]
    (q : ℕ) (hq : q.Prime) (hqH : q ∣ Nat.card H) (hqIdx : ¬ q ∣ H.index)
    (hq3 : ¬ q ^ 3 ∣ Nat.card H) :
    ∃ d : ℕ, d ∣ H.index ∧ d < H.index ∧ 5 ≤ d ∧ d % q = 1 ∧
      Nat.card T ∣ d.factorial / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hT_eq : Nat.card T = H.index * Nat.card H := H.index_mul_card.symm
  have hfact_eq : (Nat.card T).factorization q = (Nat.card H).factorization q := by
    rw [hT_eq, Nat.factorization_mul (by exact Nat.pos_iff_ne_zero.mp Nat.card_pos)
      (by exact Nat.pos_iff_ne_zero.mp Nat.card_pos), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqIdx, zero_add]
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow q H))
  let QT : Subgroup T := (Q₀ : Subgroup H).map H.subtype
  have hQT_card : Nat.card QT = q ^ (Nat.card T).factorization q := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, Q₀.card_eq_multiplicity, hfact_eq]
  have hQT_pg : IsPGroup q QT := IsPGroup.of_card hQT_card
  let Q : Sylow q T := Sylow.ofCard QT hQT_card
  have hQ_sub : (Q : Subgroup T) ≤ H := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hQ_ab : ∀ x y : Q₀, x * y = y * x := by
    obtain ⟨a, ha⟩ := Q₀.isPGroup'.exists_card_eq
    have ha2 : a ≤ 2 := by
      by_contra hgt
      exact hq3 (Nat.dvd_trans (by rw [ha]; exact Nat.pow_dvd_pow q (by omega : 3 ≤ a))
        (Subgroup.card_subgroup_dvd_card Q₀))
    interval_cases a
    · have : Subsingleton Q₀ := Finite.card_le_one_iff_subsingleton.mp (by rw [ha]; simp)
      intro x y; exact Subsingleton.elim _ _
    · have : IsCyclic Q₀ := isCyclic_of_prime_card (by rw [ha, pow_one])
      exact IsCyclic.commGroup.mul_comm
    · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := q) ha).is_comm.comm
  have hH_le_C : H ≤ centralizer (Q : Set T) := by
    intro h hh
    rw [mem_centralizer_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hcomm : (⟨h, hh⟩ : H) * y = y * ⟨h, hh⟩ := by
      have hgen := nilpotent_sylow_iSup_eq_top (H := H)
      have hle_c : (⨆ (p : (Nat.card H).primeFactors),
          sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2)) ≤ centralizer ({y} : Set H) := by
        refine iSup_le fun p z hz => ?_
        rw [mem_centralizer_iff]
        intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
        have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        by_cases hpq : p.1 = q
        · have hsub : sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2) = (Q₀ : Subgroup H) := by
            dsimp only [sylowSub]
            cases p with
            | mk pv hpv =>
              dsimp only at hpq ⊢; subst hpq
              have hU : Unique (Sylow pv H) := Sylow.unique_of_normal Q₀ inferInstance
              exact congrArg (fun S : Sylow pv H => (S : Subgroup H))
                ((hU.uniq (Classical.arbitrary (Sylow pv H))).trans (hU.uniq Q₀).symm)
          have hzw : z ∈ (Q₀ : Subgroup H) := hsub ▸ hz
          exact congrArg Subtype.val (hQ_ab ⟨w, hy⟩ ⟨z, hzw⟩)
        · exact (nilpotent_sylow_comm hpq (Classical.arbitrary _) Q₀ z w hz hy).symm
      have hh_mem : (⟨h, hh⟩ : H) ∈ centralizer ({y} : Set H) := hle_c (hgen ▸ trivial)
      exact (mem_centralizer_iff.mp hh_mem y rfl).symm
    exact congrArg Subtype.val hcomm.symm
  have hH_le_N : H ≤ normalizer (Q : Set T) :=
    hH_le_C.trans (centralizer_le_normalizer (Q : Set T))
  let N := normalizer (Q : Set T)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hQn : (Q : Subgroup T).Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases hQn.eq_bot_or_eq_top with hb | htp
    · have := hQT_card; rw [show (QT : Subgroup T) = Q from rfl, hb, Subgroup.card_bot] at this
      have hpos : 1 ≤ (Nat.card T).factorization q :=
        (hq.dvd_iff_one_le_factorization (Nat.card_pos (α := T)).ne').mp (hqH.trans (Subgroup.card_subgroup_dvd_card H))
      have : 1 < q ^ (Nat.card T).factorization q := one_lt_pow₀ hq.one_lt (by omega)
      omega
    · exact ht (top_unique (htp ▸ hQ_sub))
  have hN_ne_H : N ≠ H := fun heq =>
    simple_sylow_normalizer_not_le_centralizer hna q hq
      (hqH.trans (Subgroup.card_subgroup_dvd_card H)) Q (by
        change N ≤ centralizer (Q : Set T)
        rw [heq]; exact hH_le_C)
  let d := N.index
  have hd_dvd : d ∣ H.index := Subgroup.index_dvd_of_le hH_le_N
  have hd_lt : d < H.index := by
    have hmul : H.relIndex N * d = H.index := Subgroup.relIndex_mul_index hH_le_N
    have hrel_gt1 : 1 < H.relIndex N := by
      by_contra hle
      have h1 : H.relIndex N = 1 := by
        have hpos_idx : H.index ≠ 0 := (Nat.card_pos (α := T ⧸ H)).ne'
        have hne0 : H.relIndex N ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hmul; exact hpos_idx hmul.symm
        omega
      exact hN_ne_H (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hH_le_N)
    have hd_pos : 0 < d := Nat.card_pos (α := T ⧸ N)
    nlinarith
  have hd_mod : d % q = 1 := by
    have h := card_sylow_modEq_one q T
    have hc : Nat.card (Sylow q T) = d := Sylow.card_eq_index_normalizer Q
    rw [hc] at h
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using h
  obtain ⟨hT_dvd, _, h5⟩ := simple_embed_alt_index hna N hN_ne_top
  exact ⟨d, hd_dvd, hd_lt, h5, hd_mod, hT_dvd⟩

private lemma nilpotent_prime_pair_perm_bound
    {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤) [Group.IsNilpotent H]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (_hpH : p ∣ Nat.card H) (hqH : q ∣ Nat.card H) :
    ∃ m : ℕ, 1 ≤ m ∧ q * m ≤ H.index - 1 ∧
      (Nat.card H).factorization p ≤
        (H.index - 1 - q * m).factorial.factorization p + m.factorial.factorization p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨φA, hφA_inj⟩ := simple_alt_embedding_H hna H ht
  let X := H.index - 1
  let φ : H →* Equiv.Perm (Fin X) := (alternatingGroup (Fin X)).subtype.comp φA
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp hφA_inj
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q H))
  have hQ_pos : 1 < Nat.card Q := by
    rw [Q.card_eq_multiplicity]
    have h1 : 1 ≤ (Nat.card H).factorization q :=
      (hq.dvd_iff_one_le_factorization (Nat.card_pos (α := H)).ne').mp hqH
    exact one_lt_pow₀ hq.one_lt (by omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hQ_pos
  obtain ⟨g₀, hg₀_ne⟩ := exists_ne (1 : Q)
  -- Pick g = g₀ ^ (q^(r-1)) of exact order q!
  obtain ⟨r, hr⟩ := Q.isPGroup'.exists_card_eq
  have hord_dvd : orderOf g₀ ∣ q ^ r := hr ▸ orderOf_dvd_natCard g₀
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hq).mp hord_dvd
  have hs_pos : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, pow_zero] at hs; exact hg₀_ne (orderOf_eq_one_iff.mp hs)
  let gH : H := g₀.1 ^ q ^ (s - 1)
  have hgH_mem : gH ∈ Q := Q.pow_mem g₀.2 _
  have hgH_ord : orderOf gH = q := by
    change orderOf (g₀.1 ^ q ^ (s - 1)) = q
    rw [orderOf_pow, show orderOf g₀.1 = orderOf g₀ from Subgroup.orderOf_coe g₀, hs,
      Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega : s - 1 ≤ s)),
      show q ^ s / q ^ (s - 1) = q by
        rw [Nat.pow_div (by omega : s - 1 ≤ s) hq.pos, show s - (s - 1) = 1 by omega, pow_one]]
  let g : Equiv.Perm (Fin X) := φ gH
  have hg_ord : orderOf g = q := by
    rw [orderOf_injective φ hφ_inj, hgH_ord]
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg_ord; exact hq.ne_one hg_ord.symm
  -- Partition Fin X into fixed points F and moved points M = union of q-cycles
  let F := {x : Fin X // g x = x}
  let M := {x : Fin X // g x ≠ x}
  have hP_comm : ∀ x : P, φ x.1 * g = g * φ x.1 := fun x => by
    change φ x.1 * φ gH = φ gH * φ x.1
    rw [← map_mul, ← map_mul, nilpotent_sylow_comm hpq P Q x.1 gH x.2 hgH_mem]
  have hP_fix_F : ∀ (x : P) (a : Fin X), g a = a → g (φ x.1 a) = φ x.1 a := by
    intro x a ha
    have := Equiv.congr_fun (hP_comm x).symm a
    simpa [Equiv.Perm.mul_apply, ha] using this
  have hP_fix_M : ∀ (x : P) (a : Fin X), g a ≠ a → g (φ x.1 a) ≠ φ x.1 a := by
    intro x a ha he
    apply ha
    have h1 := Equiv.congr_fun (hP_comm x) a
    have h2 : φ x.1 (g a) = φ x.1 a := by simpa [Equiv.Perm.mul_apply, he] using h1
    exact (φ x.1).injective h2
  -- Orbit equivalence on M: every orbit of ⟨g⟩ on M has size q!
  let Gg := Subgroup.zpowers g
  have hg_pow_q : g ^ q = 1 := hg_ord ▸ pow_orderOf_eq_one g
  have hGg_fix_M : ∀ (t : Gg) (a : Fin X), g a ≠ a → g (t.1 a) ≠ t.1 a := by
    intro t a ha he
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp t.2
    have hcomm_t : Commute g t.1 := hk ▸ (Commute.refl g).zpow_right k
    have h1 := Equiv.congr_fun hcomm_t a
    simp only [Equiv.Perm.mul_apply, he] at h1
    exact ha (t.1.injective h1.symm)
  let : MulAction Gg M :=
    { smul := fun t a => ⟨t.1 a.1, hGg_fix_M t a.1 a.2⟩
      one_smul := fun a => Subtype.ext rfl
      mul_smul := fun s t a => Subtype.ext rfl }
  let Orb := MulAction.orbitRel.Quotient Gg M
  have hM_orb_size : ∀ (a : M), (MulAction.orbit Gg a).toFinset.card = q := by
    intro a
    have hdiv : Nat.card (MulAction.orbit Gg a) ∣ q := by
      have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gg a
      have hGc : Nat.card Gg = q := by rw [Nat.card_zpowers, hg_ord]
      refine ⟨Nat.card (MulAction.stabilizer Gg a), ?_⟩
      have hm' : Nat.card (MulAction.orbit Gg a) * Nat.card (MulAction.stabilizer Gg a) =
          Nat.card Gg := by
        simpa [Nat.card_eq_fintype_card] using hm
      exact (hm'.trans hGc).symm
    have hgt1 : 1 < Nat.card (MulAction.orbit Gg a) := by
      have h1 : a ∈ MulAction.orbit Gg a := MulAction.mem_orbit_self a
      have h2 : ⟨g a.1, fun h => a.2 (g.injective h)⟩ ∈ MulAction.orbit Gg a :=
        ⟨⟨g, Subgroup.mem_zpowers g⟩, Subtype.ext rfl⟩
      have hne : (⟨g a.1, fun h => a.2 (g.injective h)⟩ : M) ≠ a := fun h => a.2 (congrArg Subtype.val h)
      have : Nontrivial (MulAction.orbit Gg a) := ⟨⟨_, h2⟩, ⟨a, h1⟩, fun h => hne (congrArg Subtype.val h)⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hcard_eq : Nat.card (MulAction.orbit Gg a) = q :=
      (hq.eq_one_or_self_of_dvd _ hdiv).resolve_left hgt1.ne'
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard_eq]
  let m : ℕ := Fintype.card Orb
  have hM_card : Fintype.card M = q * m := by
    have hconst : ∀ o : Orb, Fintype.card o.orbit = q := fun o => by
      induction o using Quotient.inductionOn with
      | h a =>
        have h := hM_orb_size a
        rw [Set.toFinset_card] at h
        exact h
    have hpart : Fintype.card M = ∑ o : Orb, Fintype.card o.orbit := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun a => ⟨Quotient.mk'' a, ⟨a, MulAction.mem_orbit_self a⟩⟩
          invFun := fun s => s.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨o, ⟨a, ha⟩⟩ => by
            induction o using Quotient.inductionOn with
            | h b =>
              have he : Quotient.mk'' a = Quotient.mk'' b :=
                Quotient.sound' (show MulAction.orbitRel Gg M a b from MulAction.mem_orbit_iff.mp ha)
              have hsig : ∀ {o₁ o₂ : Orb} (ho : o₁ = o₂) (x : M) (h1 : x ∈ o₁.orbit)
                  (h2 : x ∈ o₂.orbit),
                  (⟨o₁, ⟨x, h1⟩⟩ : Σ o : Orb, o.orbit) = ⟨o₂, ⟨x, h2⟩⟩ := by
                rintro o _ rfl x h1 h2; rfl
              exact hsig he a _ ha }
    rw [hpart, Finset.sum_congr rfl fun o _ => hconst o, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hFM_sum : Fintype.card F + q * m = X := by
    rw [← hM_card]
    have hc : Fintype.card M = X - Fintype.card F := by
      simp [M, F, Fintype.card_fin]
    have hle : Fintype.card F ≤ X := by
      simpa [F, Fintype.card_fin] using Fintype.card_subtype_le (fun x : Fin X => g x = x)
    omega
  have hm_ge1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, mul_zero] at hM_card
    obtain ⟨x, hx⟩ : ∃ x : Fin X, g x ≠ x := by
      by_contra! hall; exact hg_ne (Equiv.ext hall)
    exact (Fintype.card_eq_zero_iff.mp hM_card).elim ⟨x, hx⟩
  -- Homomorphism P → Perm F × Perm Orb is injective!
  let actF : P →* Equiv.Perm F :=
    { toFun := fun x =>
        { toFun := fun a => ⟨φ x.1 a.1, hP_fix_F x a.1 a.2⟩
          invFun := fun a => ⟨(φ x.1)⁻¹ a.1, by
            have := hP_fix_F x⁻¹ a.1 a.2; simpa [map_inv] using this⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun a => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun a => Subtype.ext (by simp)
      map_mul' := fun x y => Equiv.ext fun a => Subtype.ext (by simp [map_mul]) }
  let actM_pt : P →* Equiv.Perm M :=
    { toFun := fun x =>
        { toFun := fun a => ⟨φ x.1 a.1, hP_fix_M x a.1 a.2⟩
          invFun := fun a => ⟨(φ x.1)⁻¹ a.1, by
            have := hP_fix_M x⁻¹ a.1 a.2; simpa [map_inv] using this⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun a => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun a => Subtype.ext (by simp)
      map_mul' := fun x y => Equiv.ext fun a => Subtype.ext (by simp [map_mul]) }
  let actOrb : P →* Equiv.Perm Orb :=
    { toFun := fun x =>
        { toFun := Quotient.lift (fun a => Quotient.mk'' (actM_pt x a)) (fun a b h => by
            apply Quotient.sound'
            obtain ⟨t, ht⟩ := h
            refine ⟨t, ?_⟩
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp t.2
            apply Subtype.ext
            have hcomm_k : Commute (φ x.1) (g ^ k) := (show Commute (φ x.1) g from hP_comm x).zpow_right k
            change t.1.1 (φ x.1 b.1) = φ x.1 a.1
            rw [← hk]
            have hstep := Equiv.congr_fun hcomm_k.symm b.1
            simp only [Equiv.Perm.mul_apply] at hstep
            change (g ^ k) (φ x.1 b.1) = φ x.1 ((g ^ k) b.1) at hstep
            rw [show (g ^ k).toFun (φ x.1 b.1) = (g ^ k) (φ x.1 b.1) from rfl, hstep]
            have htb : (g ^ k) b.1 = a.1 := by
              have := congrArg Subtype.val ht
              change t.1.1 b.1 = a.1 at this
              rwa [← hk] at this
            exact congrArg (φ x.1) htb)
          invFun := Quotient.lift (fun a => Quotient.mk'' (actM_pt x⁻¹ a)) (fun a b h => by
            apply Quotient.sound'
            obtain ⟨t, ht⟩ := h
            refine ⟨t, ?_⟩
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp t.2
            apply Subtype.ext
            have hcomm_k : Commute (φ x⁻¹.1) (g ^ k) :=
              (show Commute (φ x⁻¹.1) g from hP_comm x⁻¹).zpow_right k
            change t.1.1 (φ x⁻¹.1 b.1) = φ x⁻¹.1 a.1
            rw [← hk]
            have hstep := Equiv.congr_fun hcomm_k.symm b.1
            simp only [Equiv.Perm.mul_apply] at hstep
            change (g ^ k) (φ x⁻¹.1 b.1) = φ x⁻¹.1 ((g ^ k) b.1) at hstep
            rw [show (g ^ k).toFun (φ x⁻¹.1 b.1) = (g ^ k) (φ x⁻¹.1 b.1) from rfl, hstep]
            have htb : (g ^ k) b.1 = a.1 := by
              have := congrArg Subtype.val ht
              change t.1.1 b.1 = a.1 at this
              rwa [← hk] at this
            exact congrArg (φ x⁻¹.1) htb)
          left_inv := fun o => by
            induction o using Quotient.inductionOn with
            | h a => change Quotient.mk'' (actM_pt x⁻¹ (actM_pt x a)) = _; simp
          right_inv := fun o => by
            induction o using Quotient.inductionOn with
            | h a => change Quotient.mk'' (actM_pt x (actM_pt x⁻¹ a)) = _; simp }
      map_one' := Equiv.ext fun o => by
        induction o using Quotient.inductionOn with
        | h a => change Quotient.mk'' (actM_pt 1 a) = _; simp
      map_mul' := fun x y => Equiv.ext fun o => by
        induction o using Quotient.inductionOn with
        | h a => change Quotient.mk'' (actM_pt (x * y) a) = _; simp [map_mul] }
  let comb : P →* Equiv.Perm F × Equiv.Perm Orb := actF.prod actOrb
  have hcomb_inj : Function.Injective comb := by
    apply comb.ker_eq_bot_iff.mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have hF1 : actF x = 1 := congrArg Prod.fst hx
    have hO1 : actOrb x = 1 := congrArg Prod.snd hx
    have hpow_g : ∀ a : Fin X, ∃ k : ℕ, φ x.1 a = (g ^ k) a := by
      intro a
      by_cases ha : g a = a
      · refine ⟨0, ?_⟩
        have := Equiv.congr_fun hF1 ⟨a, ha⟩
        simpa [actF] using congrArg Subtype.val this
      · have horb : Quotient.mk'' (actM_pt x ⟨a, ha⟩) = Quotient.mk'' (⟨a, ha⟩ : M) :=
          Equiv.congr_fun hO1 (Quotient.mk'' ⟨a, ha⟩)
        obtain ⟨t, ht⟩ := Quotient.exact' horb
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp t.2
        have hta : (g ^ k) a = φ x.1 a := by
          have := congrArg Subtype.val ht
          change t.1.1 a = φ x.1 a at this
          rwa [← hk] at this
        let kn : ℕ := (k % (q : ℤ)).toNat
        have hkeq : g ^ k = g ^ kn := by
          have hdvd : (q : ℤ) ∣ k - (kn : ℤ) := by
            have hnn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hq.ne_zero)
            have hto : (kn : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg hnn
            rw [hto]
            exact ⟨k / (q : ℤ), by linarith [Int.emod_add_mul_ediv k (q : ℤ)]⟩
          obtain ⟨j, hj⟩ := hdvd
          have h1 : k = (kn : ℤ) + (q : ℤ) * j := by linarith
          rw [h1, zpow_add, zpow_mul, zpow_natCast g q, hg_pow_q, one_zpow, mul_one]
          rfl
        exact ⟨kn, by rw [← hta, hkeq]⟩
    -- Since φ x.1 has p-power order and fixes every g-orbit acting as a power of g (order dividing q), it is 1!
    obtain ⟨e, he⟩ := P.isPGroup'.exists_card_eq
    have hx_pow_p : (φ x.1) ^ p ^ e = 1 := by
      have : x ^ p ^ e = 1 := by rw [← he]; exact pow_card_eq_one'
      have := congrArg (fun z : P => φ z.1) this
      simpa [map_pow] using this
    apply Subtype.ext; apply hφ_inj; apply Equiv.ext; intro a
    obtain ⟨k, hk⟩ := hpow_g a
    have hiter : ∀ j : ℕ, ((φ x.1) ^ j) a = (g ^ (j * k)) a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hcomm_gk : Commute (φ x.1) (g ^ (j * k)) := (show Commute (φ x.1) g from hP_comm x).pow_right _
        have := Equiv.congr_fun hcomm_gk a
        simp only [Equiv.Perm.mul_apply] at this
        rw [this, hk, ← Equiv.Perm.mul_apply, ← pow_add, show j * k + k = (j + 1) * k by ring]
    have hgk_eq : (g ^ (p ^ e * k)) a = a := by
      have := Equiv.congr_fun hx_pow_p a
      simpa [hiter (p ^ e)] using this
    have hgk_1 : (g ^ k) a = a := by
      by_cases ha : g a = a
      · clear hgk_eq hk hiter
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ha]
      · have hcop : Nat.Coprime (p ^ e) q :=
          ((hp.coprime_iff_not_dvd.mpr fun hd =>
            hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).pow_left e
        have huv := Nat.gcd_eq_gcd_ab (p ^ e) q
        let u : ℤ := Nat.gcdA (p ^ e) q
        let v : ℤ := Nat.gcdB (p ^ e) q
        rw [hcop.gcd_eq_one, Nat.cast_one] at huv
        have hgk_z : (g ^ ((p ^ e : ℤ) * (k : ℤ))) a = a := by exact_mod_cast hgk_eq
        have hgq_z : ∀ j : ℤ, (g ^ ((q : ℤ) * j)) a = a := by
          intro j; rw [zpow_mul, zpow_natCast, hg_pow_q, one_zpow]; rfl
        have h1 : (g ^ (k : ℤ)) a = a := by
          have heq_exp : (k : ℤ) = u * ((p ^ e : ℤ) * k) + (q : ℤ) * (v * k) := by
            push_cast at huv
            linear_combination (k : ℤ) * huv
          rw [heq_exp, zpow_add, Equiv.Perm.mul_apply, hgq_z (v * k)]
          have hu_fix : ∀ (w : ℤ), (g ^ (w * ((p ^ e : ℤ) * k))) a = a := by
            intro w
            have hstep : g ^ ((p ^ e : ℤ) * k) ∈ MulAction.stabilizer (Equiv.Perm (Fin X)) a := hgk_z
            have hm := (MulAction.stabilizer (Equiv.Perm (Fin X)) a).zpow_mem hstep w
            change (g ^ ((p ^ e : ℤ) * k)) ^ w ∈ MulAction.stabilizer (Equiv.Perm (Fin X)) a at hm
            rw [← zpow_mul, mul_comm ((p ^ e : ℤ) * k) w] at hm
            exact hm
          exact hu_fix u
        exact_mod_cast h1
    simpa [hk] using hgk_1
  have hP_dvd : Nat.card P ∣ (Fintype.card F).factorial * m.factorial := by
    have hd := Subgroup.card_dvd_of_injective comb hcomb_inj
    have hprod_c : Nat.card (Equiv.Perm F × Equiv.Perm Orb) =
        (Fintype.card F).factorial * m.factorial := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_perm]
    rwa [hprod_c] at hd
  have hP_card : Nat.card P = p ^ (Nat.card H).factorization p := P.card_eq_multiplicity
  have hfac_le : (Nat.card H).factorization p ≤
      ((Fintype.card F).factorial * m.factorial).factorization p := by
    rw [hP_card] at hP_dvd
    have hne : (Fintype.card F).factorial * m.factorial ≠ 0 :=
      Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    exact (hp.pow_dvd_iff_le_factorization hne).mp hP_dvd
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hfac_le
  have hF_eq : Fintype.card F = X - q * m := by omega
  rw [hF_eq] at hfac_le
  exact ⟨m, hm_ge1, by omega, hfac_le⟩

/-! === Part 4: Nonabelian p-group orbit bound in `Perm (Fin X)` === -/

private lemma orbit_3group_12_2group_lt8
    {P₂ P₃ : Type} [Group P₂] [Finite P₂] [Group P₃] [Finite P₃]
    {X : ℕ} (hX : X ≤ 12)
    (hP₂ : IsPGroup 2 P₂) (hP₃ : IsPGroup 3 P₃)
    (h2ge : 8 ≤ Nat.card P₂) (h3ge : 27 ≤ Nat.card P₃)
    (φ₂ : P₂ →* Equiv.Perm (Fin X)) (φ₃ : P₃ →* Equiv.Perm (Fin X))
    (hinj₂ : Function.Injective φ₂) (hinj₃ : Function.Injective φ₃)
    (hcomm : ∀ x : P₂, ∀ y : P₃, φ₂ x * φ₃ y = φ₃ y * φ₂ x) : False := by
  classical
  let : Fintype P₂ := Fintype.ofFinite P₂
  let : Fintype P₃ := Fintype.ofFinite P₃
  let _ : MulAction P₃ (Fin X) := MulAction.compHom (Fin X) φ₃
  -- First show P₂ acts trivially on every P₃-orbit that P₂ preserves setwise!
  have hP₂_triv_on_orb : ∀ (a : Fin X) (x : P₂),
      (∀ z ∈ MulAction.orbit P₃ a, φ₂ x z ∈ MulAction.orbit P₃ a) →
      ∀ z ∈ MulAction.orbit P₃ a, φ₂ x z = z := by
    intro a x hpres
    let O := MulAction.orbit P₃ a
    have hO_card_pow : ∃ k : ℕ, Nat.card O = 3 ^ k := by
      have hdvd : Nat.card O ∣ Nat.card P₃ := by
        have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P₃ a
        exact ⟨Nat.card (MulAction.stabilizer P₃ a), by
          simpa [Nat.card_eq_fintype_card] using hm.symm⟩
      obtain ⟨e, he⟩ := hP₃.exists_card_eq
      rw [he] at hdvd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
      exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hO_card_pow
    -- P₂ preserves O, so ⟨x⟩ acts on O with orbit sizes dividing 2^e, summing to 3^k (odd!)
    -- Hence x fixes some point z₀ ∈ O! Then since x commutes with transitive P₃, x fixes all of O!
    let r : Equiv.Perm O :=
      { toFun := fun z => ⟨φ₂ x z.1, hpres z.1 z.2⟩
        invFun := fun z => ⟨φ₂ x⁻¹ z.1, by
          obtain ⟨e, he⟩ := hP₂.exists_card_eq
          have hxp : x⁻¹ = x ^ (2 ^ e - 1) := by
            have hm1 : x * x ^ (2 ^ e - 1) = 1 := by
              rw [← pow_succ', show 2 ^ e - 1 + 1 = 2 ^ e by
                have := Nat.one_le_pow e 2 (by norm_num); omega, ← he, pow_card_eq_one']
            exact (eq_inv_of_mul_eq_one_right hm1).symm
          rw [hxp]
          clear hxp
          induction (2 ^ e - 1) generalizing z with
          | zero => simp [z.2]
          | succ n ih =>
            rw [pow_succ', map_mul, Equiv.Perm.mul_apply]
            exact hpres _ (ih z)⟩
        left_inv := fun z => Subtype.ext (by
          change (φ₂ x⁻¹ * φ₂ x) z.1 = z.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
        right_inv := fun z => Subtype.ext (by
          change (φ₂ x * φ₂ x⁻¹) z.1 = z.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
    have hfix_ex : ∃ z₀ : O, r z₀ = z₀ := by
      let R := Subgroup.zpowers r
      have hR_pg : IsPGroup 2 R := by
        obtain ⟨e, he⟩ := hP₂.exists_card_eq
        have hord : orderOf r ∣ 2 ^ e := by
          have h1 : r ^ 2 ^ e = 1 := Equiv.ext fun z => Subtype.ext <| by
            have hxpow : x ^ 2 ^ e = 1 := by rw [← he]; exact pow_card_eq_one'
            have hiter : ∀ n : ℕ, (r ^ n) z = (φ₂ (x ^ n) z.1) := fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', map_mul, Equiv.Perm.mul_apply]
                exact congrArg (φ₂ x) ih
            change ((r ^ 2 ^ e) z).1 = z.1
            rw [hiter, hxpow, map_one]; rfl
          exact orderOf_dvd_of_pow_eq_one h1
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hord
        exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
      have hmod := hR_pg.card_modEq_card_fixedPoints O
      have hO_odd : ¬ 2 ∣ Nat.card O := by
        rw [hk]
        exact (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mp
          ((by norm_num : Nat.Coprime 2 3).pow_right k)
      have hne0 : Nat.card (MulAction.fixedPoints R O) ≠ 0 := by
        intro h0
        have : 2 ∣ Nat.card O := by
          have := hmod; rw [h0] at this; exact Nat.dvd_of_mod_eq_zero this
        exact hO_odd this
      obtain ⟨z₀, hz₀⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hne0)
      exact ⟨z₀, hz₀ ⟨r, Subgroup.mem_zpowers r⟩⟩
    obtain ⟨z₀, hz₀⟩ := hfix_ex
    intro z hz
    obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp hz
    obtain ⟨y₀, hy₀⟩ := MulAction.mem_orbit_iff.mp z₀.2
    have hstep : φ₂ x (φ₃ (y * y₀⁻¹) z₀.1) = φ₃ (y * y₀⁻¹) (φ₂ x z₀.1) := by
      have := Equiv.congr_fun (hcomm x (y * y₀⁻¹)) z₀.1
      simpa [Equiv.Perm.mul_apply] using this
    have hz_eq : φ₃ (y * y₀⁻¹) z₀.1 = z := by
      rw [map_mul, Equiv.Perm.mul_apply]
      have hy₀' : φ₃ y₀ a = z₀.1 := hy₀
      have : φ₃ y₀⁻¹ z₀.1 = a := by rw [← hy₀', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [this]; exact hy
    rw [← hz_eq, hstep, show φ₂ x z₀.1 = z₀.1 from congrArg Subtype.val hz₀]
  -- Case split: does P₃ have an orbit of size ≥ 9?
  by_cases hbig : ∃ a : Fin X, 9 ≤ Nat.card (MulAction.orbit P₃ a)
  · obtain ⟨a, ha⟩ := hbig
    let O := MulAction.orbit P₃ a
    have hP₂_pres : ∀ (x : P₂), ∀ z ∈ O, φ₂ x z ∈ O := by
      intro x z hz
      -- φ₂ x (O) is another P₃-orbit of size |O| ≥ 9! Since 9 + 9 = 18 > 12 ≥ X, it MUST equal O!
      by_contra hnout
      have hdisj : Disjoint (O.toFinset) ((O.toFinset).image (φ₂ x)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw2
        have h1 : MulAction.orbit P₃ (φ₂ x u) = O := by
          obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hw1)
          have hy' : φ₃ y a = φ₂ x u := hy
          ext v; constructor
          · rintro ⟨t, rfl⟩
            refine ⟨t * y, ?_⟩
            show φ₃ (t * y) a = φ₃ t (φ₂ x u)
            rw [map_mul, Equiv.Perm.mul_apply, hy']
          · rintro ⟨t, rfl⟩
            refine ⟨t * y⁻¹, ?_⟩
            show φ₃ (t * y⁻¹) (φ₂ x u) = φ₃ t a
            rw [← hy', ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
        have h2 : φ₂ x z ∈ MulAction.orbit P₃ (φ₂ x u) := by
          obtain ⟨y₁, hy₁⟩ := MulAction.mem_orbit_iff.mp hz
          obtain ⟨y₂, hy₂⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hu)
          have hy₂' : φ₃ y₂ a = u := hy₂
          refine ⟨y₁ * y₂⁻¹, ?_⟩
          show φ₃ (y₁ * y₂⁻¹) (φ₂ x u) = φ₂ x z
          have hc := Equiv.congr_fun (hcomm x (y₁ * y₂⁻¹)) u
          simp only [Equiv.Perm.mul_apply] at hc
          rw [← hc]
          have hzu : φ₃ (y₁ * y₂⁻¹) u = z := by
            rw [map_mul, Equiv.Perm.mul_apply]
            have : φ₃ y₂⁻¹ u = a := by
              rw [← hy₂', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            rw [this]; exact hy₁
          exact congrArg (φ₂ x) hzu
        exact hnout (h1 ▸ h2)
      have hcard_u : (O.toFinset ∪ O.toFinset.image (φ₂ x)).card ≤ X := by
        calc (O.toFinset ∪ O.toFinset.image (φ₂ x)).card ≤ Fintype.card (Fin X) :=
            Finset.card_le_univ _
          _ = X := Fintype.card_fin X
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (φ₂ x).injective] at hcard_u
      have hOc : 9 ≤ O.toFinset.card := by simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using ha
      omega
    -- Hence P₂ fixes O pointwise, so P₂ embeds into Perm (Oᶜ) where |Oᶜ| ≤ 3!
    have hP₂_fix_O : ∀ (x : P₂) (z : Fin X), z ∈ O → φ₂ x z = z := fun x z hz =>
      hP₂_triv_on_orb a x (hP₂_pres x) z hz
    let Oc := {z : Fin X // z ∉ O}
    have hOc_le3 : Fintype.card Oc ≤ 3 := by
      have hc := Fintype.card_subtype_compl (fun z : Fin X => z ∈ O)
      have hle_O : Fintype.card {z : Fin X // z ∈ O} ≤ X := by
        simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun z : Fin X => z ∈ O)
      have hOc1 : 9 ≤ Fintype.card {z : Fin X // z ∈ O} := by
        simpa [Nat.card_eq_fintype_card] using ha
      rw [Fintype.card_fin] at hc
      change Fintype.card {z : Fin X // z ∉ O} ≤ 3
      omega
    let resOc : P₂ →* Equiv.Perm Oc :=
      { toFun := fun x =>
          { toFun := fun z => ⟨φ₂ x z.1, fun hm => z.2 <| by
              have h1 := hP₂_pres x⁻¹ (φ₂ x z.1) hm
              change (φ₂ x⁻¹ * φ₂ x) z.1 ∈ O at h1
              rw [← map_mul, inv_mul_cancel, map_one] at h1; exact h1⟩
            invFun := fun z => ⟨φ₂ x⁻¹ z.1, fun hm => z.2 <| by
              have h1 := hP₂_pres x (φ₂ x⁻¹ z.1) hm
              change (φ₂ x * φ₂ x⁻¹) z.1 ∈ O at h1
              rw [← map_mul, mul_inv_cancel, map_one] at h1; exact h1⟩
            left_inv := fun z => Subtype.ext (by
              change (φ₂ x⁻¹ * φ₂ x) z.1 = z.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun z => Subtype.ext (by
              change (φ₂ x * φ₂ x⁻¹) z.1 = z.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
        map_one' := Equiv.ext fun z => Subtype.ext (by simp)
        map_mul' := fun x y => Equiv.ext fun z => Subtype.ext (by simp [map_mul]) }
    have hres_inj : Function.Injective resOc := fun x₁ x₂ h => hinj₂ <| Equiv.ext fun z => by
      by_cases hz : z ∈ O
      · exact (hP₂_fix_O x₁ z hz).trans (hP₂_fix_O x₂ z hz).symm
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨z, hz⟩)
    have hdvd := Subgroup.card_dvd_of_injective resOc hres_inj
    have hcard_le6 : Nat.card (Equiv.Perm Oc) ≤ 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      have : (Fintype.card Oc).factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hOc_le3
      norm_num at this
      exact this
    have hP2_le6 : Nat.card P₂ ≤ 6 := (Nat.le_of_dvd Nat.card_pos hdvd).trans hcard_le6
    omega
  · -- All P₃-orbits have size ≤ 3! So P₃ acts as a subgroup of C_3^r on r ≤ 4 orbits of size 3!
    push Not at hbig
    have horb_size : ∀ a : Fin X, Nat.card (MulAction.orbit P₃ a) = 1 ∨
        Nat.card (MulAction.orbit P₃ a) = 3 := by
      intro a
      have hdvd : Nat.card (MulAction.orbit P₃ a) ∣ Nat.card P₃ := by
        have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P₃ a
        exact ⟨Nat.card (MulAction.stabilizer P₃ a), by
          simpa [Nat.card_eq_fintype_card] using hm.symm⟩
      obtain ⟨e, he⟩ := hP₃.exists_card_eq
      rw [he] at hdvd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
      have hk_le1 : k ≤ 1 := by
        by_contra hgt
        have hlt := hbig a
        rw [hk] at hlt
        have : 9 ≤ 3 ^ k := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k
      · left; simpa using hk
      · right; simpa using hk
    -- Let NOrb = set of P₃-orbits of size 3, and F3 = fixed points of P₃
    let Orb3 := MulAction.orbitRel.Quotient P₃ (Fin X)
    let is3 (o : Orb3) : Prop :=
      Quotient.lift (fun a : Fin X => Nat.card (MulAction.orbit P₃ a) = 3)
        (fun a b h => by
          have : MulAction.orbit P₃ a = MulAction.orbit P₃ b := MulAction.orbit_eq_iff.mpr h
          simp [this]) o
    let NOrb := {o : Orb3 // is3 o}
    let F3 := {a : Fin X // Nat.card (MulAction.orbit P₃ a) = 1}
    have hP₂_act_orb : ∀ (x : P₂) (a b : Fin X),
        MulAction.orbitRel P₃ (Fin X) a b → MulAction.orbitRel P₃ (Fin X) (φ₂ x a) (φ₂ x b) := by
      intro x a b h
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      change φ₃ y (φ₂ x b) = φ₂ x a
      have hc := Equiv.congr_fun (hcomm x y) b
      simp only [Equiv.Perm.mul_apply] at hc
      rw [← hc]
      exact congrArg (φ₂ x) hy
    have hP₂_pres_card : ∀ (x : P₂) (a : Fin X),
        Nat.card (MulAction.orbit P₃ (φ₂ x a)) = Nat.card (MulAction.orbit P₃ a) := by
      intro x a
      refine Nat.card_congr
        { toFun := fun z => ⟨φ₂ x⁻¹ z.1, by
            obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp z.2
            refine ⟨y, ?_⟩
            change φ₃ y a = φ₂ x⁻¹ z.1
            have hc := Equiv.congr_fun (hcomm x⁻¹ y) (φ₂ x a)
            simp only [Equiv.Perm.mul_apply] at hc
            have hy' : φ₃ y (φ₂ x a) = z.1 := hy
            rw [← hy', hc]
            have hx1 : φ₂ x⁻¹ (φ₂ x a) = a := by
              change (φ₂ x⁻¹ * φ₂ x) a = a; rw [← map_mul, inv_mul_cancel, map_one]; rfl
            rw [hx1]⟩
          invFun := fun z => ⟨φ₂ x z.1, by
            obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp z.2
            refine ⟨y, ?_⟩
            change φ₃ y (φ₂ x a) = φ₂ x z.1
            have hc := Equiv.congr_fun (hcomm x y) a
            simp only [Equiv.Perm.mul_apply] at hc
            rw [← hc]; exact congrArg (φ₂ x) hy⟩
          left_inv := fun z => Subtype.ext (by
            change (φ₂ x * φ₂ x⁻¹) z.1 = z.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          right_inv := fun z => Subtype.ext (by
            change (φ₂ x⁻¹ * φ₂ x) z.1 = z.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl) }
    -- Count: 3 * |NOrb| + |F3| = X ≤ 12
    have hsum_X : 3 * Fintype.card NOrb + Fintype.card F3 = X := by
      have hpart : Fintype.card (Fin X) =
          ∑ o : Orb3, Fintype.card {a : Fin X // Quotient.mk'' a = o} := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr
          { toFun := fun a => ⟨Quotient.mk'' a, ⟨a, rfl⟩⟩
            invFun := fun s => s.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨o, ⟨a, ha⟩⟩ => by subst ha; rfl }
      have ho_eq : ∀ o : Orb3, Fintype.card {a : Fin X // Quotient.mk'' a = o} =
          if is3 o then 3 else 1 := by
        intro o
        induction o using Quotient.inductionOn with
        | h a =>
          have he : Fintype.card {b : Fin X // Quotient.mk'' b = (Quotient.mk'' a : Orb3)} =
              Nat.card (MulAction.orbit P₃ a) := by
            rw [Nat.card_eq_fintype_card]
            exact Fintype.card_congr
              { toFun := fun b => ⟨b.1, MulAction.mem_orbit_iff.mpr (Quotient.exact' b.2)⟩
                invFun := fun b => ⟨b.1, Quotient.sound' (MulAction.mem_orbit_iff.mp b.2)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [he]
          rcases horb_size a with h1 | h3
          · have : ¬ is3 (Quotient.mk'' a) := by change Nat.card _ ≠ 3; omega
            rw [if_neg this, h1]
          · have : is3 (Quotient.mk'' a) := h3
            rw [if_pos this, h3]
      have hpart' : ∑ o : Orb3, Fintype.card {a : Fin X // Quotient.mk'' a = o} = X :=
        hpart.symm.trans (Fintype.card_fin X)
      have hsum_eq : ∑ o : Orb3, Fintype.card {a : Fin X // Quotient.mk'' a = o} =
          3 * Fintype.card NOrb + Fintype.card F3 := by
        rw [Finset.sum_congr rfl fun o _ => ho_eq o]
        have hsplit := Finset.sum_ite (s := Finset.univ) (p := is3) (fun _ => 3) (fun _ => 1)
        rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
        have hc1 : (Finset.univ.filter is3).card = Fintype.card NOrb :=
          (Fintype.card_subtype is3).symm
        have hc2 : (Finset.univ.filter fun o : Orb3 => ¬ is3 o).card = Fintype.card F3 := by
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr
            { toFun := fun o => ⟨(Quotient.exists_rep o.1).choose, by
                have hrep := (Quotient.exists_rep o.1).choose_spec
                have hnot : ¬ is3 o.1 := o.2
                rw [← hrep] at hnot
                change ¬ Nat.card (MulAction.orbit P₃ (Quotient.exists_rep o.1).choose) = 3 at hnot
                rcases horb_size (Quotient.exists_rep o.1).choose with h1 | h3
                · exact h1
                · exact (hnot h3).elim⟩
              invFun := fun a => ⟨Quotient.mk'' a.1, by
                change Nat.card _ ≠ 3; have := a.2; omega⟩
              left_inv := fun o => Subtype.ext (Quotient.exists_rep o.1).choose_spec
              right_inv := fun a => by
                have hrep := (Quotient.exists_rep (Quotient.mk'' a.1 : Orb3)).choose_spec
                have hrel := Quotient.exact' hrep
                obtain ⟨y, hy⟩ := hrel
                have hfix : ∀ z : P₃, φ₃ z a.1 = a.1 := fun z => by
                  have h1 := a.2
                  have hm1 : (⟨a.1, MulAction.mem_orbit_self a.1⟩ : MulAction.orbit P₃ a.1) =
                    ⟨φ₃ z a.1, ⟨z, rfl⟩⟩ :=
                    (@Finite.card_le_one_iff_subsingleton (MulAction.orbit P₃ a.1) _).mp (by omega) |>.elim _ _
                  exact (congrArg Subtype.val hm1).symm
                apply Subtype.ext
                dsimp only
                have hy' : φ₃ y a.1 = (Quotient.exists_rep (Quotient.mk'' a.1 : Orb3)).choose := hy
                rw [← hy', hfix y] }
        rw [hc1, hc2]
      exact hsum_eq.symm.trans hpart'
    -- P₂ embeds faithfully into Perm NOrb × Perm F3!
    let actN : P₂ →* Equiv.Perm NOrb :=
      { toFun := fun x =>
          { toFun := fun o => ⟨Quotient.lift (fun a => Quotient.mk'' (φ₂ x a))
              (fun a b h => Quotient.sound' (hP₂_act_orb x a b h)) o.1, by
              obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
              have h3 : is3 ⟦a⟧ := by rw [ha]; exact o.2
              have h3' : Nat.card (MulAction.orbit P₃ a) = 3 := h3
              rw [← ha]
              change Nat.card (MulAction.orbit P₃ (φ₂ x a)) = 3
              rw [hP₂_pres_card x a]; exact h3'⟩
            invFun := fun o => ⟨Quotient.lift (fun a => Quotient.mk'' (φ₂ x⁻¹ a))
              (fun a b h => Quotient.sound' (hP₂_act_orb x⁻¹ a b h)) o.1, by
              obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
              have h3 : is3 ⟦a⟧ := by rw [ha]; exact o.2
              have h3' : Nat.card (MulAction.orbit P₃ a) = 3 := h3
              rw [← ha]
              change Nat.card (MulAction.orbit P₃ (φ₂ x⁻¹ a)) = 3
              rw [hP₂_pres_card x⁻¹ a]; exact h3'⟩
            left_inv := fun o => Subtype.ext <| by
              obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
              change Quotient.lift (fun b => Quotient.mk'' (φ₂ x⁻¹ b)) _
                (Quotient.lift (fun b => Quotient.mk'' (φ₂ x b)) _ o.1) = o.1
              rw [← ha]
              change Quotient.mk'' (φ₂ x⁻¹ (φ₂ x a)) = Quotient.mk'' a
              have h1 : φ₂ x⁻¹ (φ₂ x a) = a := by
                change (φ₂ x⁻¹ * φ₂ x) a = a; rw [← map_mul, inv_mul_cancel, map_one]; rfl
              rw [h1]
            right_inv := fun o => Subtype.ext <| by
              obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
              change Quotient.lift (fun b => Quotient.mk'' (φ₂ x b)) _
                (Quotient.lift (fun b => Quotient.mk'' (φ₂ x⁻¹ b)) _ o.1) = o.1
              rw [← ha]
              change Quotient.mk'' (φ₂ x (φ₂ x⁻¹ a)) = Quotient.mk'' a
              have h1 : φ₂ x (φ₂ x⁻¹ a) = a := by
                change (φ₂ x * φ₂ x⁻¹) a = a; rw [← map_mul, mul_inv_cancel, map_one]; rfl
              rw [h1] }
        map_one' := Equiv.ext fun o => Subtype.ext <| by
          obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
          change Quotient.lift (fun b => Quotient.mk'' (φ₂ 1 b)) _ o.1 = o.1
          rw [← ha]
          change Quotient.mk'' (φ₂ 1 a) = Quotient.mk'' a; simp
        map_mul' := fun x y => Equiv.ext fun o => Subtype.ext <| by
          obtain ⟨a, ha⟩ := Quotient.exists_rep o.1
          change Quotient.lift (fun b => Quotient.mk'' (φ₂ (x * y) b)) _ o.1 =
            Quotient.lift (fun b => Quotient.mk'' (φ₂ x b)) _
              (Quotient.lift (fun b => Quotient.mk'' (φ₂ y b)) _ o.1)
          rw [← ha]
          change Quotient.mk'' (φ₂ (x * y) a) = Quotient.mk'' (φ₂ x (φ₂ y a)); simp [map_mul] }
    let actF3 : P₂ →* Equiv.Perm F3 :=
      { toFun := fun x =>
          { toFun := fun a => ⟨φ₂ x a.1, by rw [hP₂_pres_card x a.1]; exact a.2⟩
            invFun := fun a => ⟨φ₂ x⁻¹ a.1, by rw [hP₂_pres_card x⁻¹ a.1]; exact a.2⟩
            left_inv := fun a => Subtype.ext (by
              change (φ₂ x⁻¹ * φ₂ x) a.1 = a.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun a => Subtype.ext (by
              change (φ₂ x * φ₂ x⁻¹) a.1 = a.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
        map_one' := Equiv.ext fun a => Subtype.ext (by change φ₂ 1 a.1 = a.1; rw [map_one]; rfl)
        map_mul' := fun x y => Equiv.ext fun a => Subtype.ext (by
          change φ₂ (x * y) a.1 = φ₂ x (φ₂ y a.1); rw [map_mul]; rfl) }
    let comb : P₂ →* Equiv.Perm NOrb × Equiv.Perm F3 := actN.prod actF3
    have hcomb_inj : Function.Injective comb := by
      intro x₁ x₂ h
      apply hinj₂; apply Equiv.ext; intro a
      have hN : actN x₁ = actN x₂ := congrArg Prod.fst h
      have hF : actF3 x₁ = actF3 x₂ := congrArg Prod.snd h
      have h12 : ∀ z : Fin X, φ₂ (x₁⁻¹ * x₂) z = z := by
        intro z
        rcases horb_size z with hz1 | hz3
        · have := Equiv.congr_fun hF ⟨z, hz1⟩
          have hz_eq : φ₂ x₁ z = φ₂ x₂ z := congrArg Subtype.val this
          rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hz_eq, ← Equiv.Perm.mul_apply,
            inv_mul_cancel]; rfl
        · have ho := congrArg Subtype.val (Equiv.congr_fun hN ⟨Quotient.mk'' z, hz3⟩)
          have hrel : MulAction.orbitRel P₃ (Fin X) (φ₂ x₁ z) (φ₂ x₂ z) := Quotient.exact' ho
          have hpres : ∀ w ∈ MulAction.orbit P₃ z, φ₂ (x₁⁻¹ * x₂) w ∈ MulAction.orbit P₃ z := by
            intro w hw
            obtain ⟨y, hy⟩ := MulAction.mem_orbit_iff.mp hw
            obtain ⟨y₀, hy₀⟩ := hrel
            have hinv : φ₃ y₀ (φ₂ (x₁⁻¹ * x₂) z) = z := by
              have hy₀' : φ₃ y₀ (φ₂ x₂ z) = φ₂ x₁ z := hy₀
              have hc := Equiv.congr_fun (hcomm x₁⁻¹ y₀) (φ₂ x₂ z)
              simp only [Equiv.Perm.mul_apply] at hc
              rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← map_inv, ← hc, hy₀',
                ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            have h12z : φ₂ (x₁⁻¹ * x₂) z = φ₃ y₀⁻¹ z := by
              have := congrArg (φ₃ y₀⁻¹) hinv
              rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Equiv.Perm.one_apply] at this
              exact this
            refine ⟨y * y₀⁻¹, ?_⟩
            show φ₃ (y * y₀⁻¹) z = φ₂ (x₁⁻¹ * x₂) w
            have hcw := Equiv.congr_fun (hcomm (x₁⁻¹ * x₂) y) z
            simp only [Equiv.Perm.mul_apply] at hcw
            have hy' : φ₃ y z = w := hy
            rw [← hy', hcw, h12z, ← Equiv.Perm.mul_apply, ← map_mul]
          exact hP₂_triv_on_orb z (x₁⁻¹ * x₂) hpres z (MulAction.mem_orbit_self z)
      have hz := h12 a
      rw [map_mul, map_inv, Equiv.Perm.mul_apply] at hz
      have h1 := congrArg (φ₂ x₁) hz
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
      exact h1.symm
    -- Upper bound |P₃| by 3 ^ (num of actN-orbits on NOrb)!
    let : MulAction P₂ NOrb := MulAction.compHom NOrb actN
    let NQ := MulAction.orbitRel.Quotient P₂ NOrb
    have hP₃_bound : Nat.card P₃ ≤ 3 ^ Fintype.card NQ := by
      -- Map P₃ into (NQ → Equiv.Perm (Fin 3)) by picking one representative orbit per P₂-orbit!
      let repO : NQ → NOrb := fun q => (Quotient.exists_rep q).choose
      let repPt : NQ → Fin X := fun q => (Quotient.exists_rep (repO q).1).choose
      let Oof : NQ → Type := fun q => MulAction.orbit P₃ (repPt q)
      have hOof_card : ∀ q : NQ, Fintype.card (Oof q) = 3 := fun q => by
        have hrep := (Quotient.exists_rep (repO q).1).choose_spec
        have h3 := (repO q).2
        rw [← hrep] at h3
        change Nat.card (MulAction.orbit P₃ (repPt q)) = 3 at h3
        rw [Nat.card_eq_fintype_card] at h3
        exact h3
      let f3 : P₃ →* (∀ q : NQ, Equiv.Perm (Oof q)) :=
        { toFun := fun y q =>
            { toFun := fun z => ⟨φ₃ y z.1, by
                obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp z.2
                exact ⟨y * t, by rw [← ht]; change φ₃ (y * t) _ = φ₃ y (φ₃ t _); simp [map_mul]⟩⟩
              invFun := fun z => ⟨φ₃ y⁻¹ z.1, by
                obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp z.2
                exact ⟨y⁻¹ * t, by rw [← ht]; change φ₃ (y⁻¹ * t) _ = φ₃ y⁻¹ (φ₃ t _); simp [map_mul]⟩⟩
              left_inv := fun z => Subtype.ext (by
                change (φ₃ y⁻¹ * φ₃ y) z.1 = z.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun z => Subtype.ext (by
                change (φ₃ y * φ₃ y⁻¹) z.1 = z.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
          map_one' := funext fun q => Equiv.ext fun z => Subtype.ext (by simp)
          map_mul' := fun y₁ y₂ => funext fun q => Equiv.ext fun z => Subtype.ext (by simp [map_mul]) }
      have hf3_inj : Function.Injective f3 := by
        intro y₁ y₂ h
        apply hinj₃; apply Equiv.ext; intro a
        rcases horb_size a with ha1 | ha3
        · have hfix : ∀ y : P₃, φ₃ y a = a := fun y =>
            (congrArg Subtype.val ((@Finite.card_le_one_iff_subsingleton (MulAction.orbit P₃ a) _).mp (by omega) |>.elim
              (⟨a, MulAction.mem_orbit_self a⟩ : MulAction.orbit P₃ a)
              ⟨φ₃ y a, ⟨y, rfl⟩⟩)).symm
          exact (hfix y₁).trans (hfix y₂).symm
        · let o : NOrb := ⟨Quotient.mk'' a, ha3⟩
          let q : NQ := Quotient.mk'' o
          have hrel_o : MulAction.orbitRel P₂ NOrb o (repO q) :=
            Quotient.exact' (Quotient.exists_rep q).choose_spec.symm
          obtain ⟨x, hx⟩ := hrel_o
          have ho_eq : actN x (repO q) = o := hx
          have hrep_pt : Quotient.mk'' (repPt q) = (repO q).1 :=
            (Quotient.exists_rep (repO q).1).choose_spec
          have hrel_a : MulAction.orbitRel P₃ (Fin X) (φ₂ x (repPt q)) a := by
            have h1 : (actN x (repO q)).1 = Quotient.mk'' (φ₂ x (repPt q)) := by
              change Quotient.lift (fun b => Quotient.mk'' (φ₂ x b)) _ (repO q).1 = _
              rw [← hrep_pt]; rfl
            rw [ho_eq] at h1
            exact Quotient.exact' h1.symm
          obtain ⟨t, ht⟩ := hrel_a
          have hta : φ₃ t⁻¹ (φ₂ x (repPt q)) = a := by
            have ht' : φ₃ t a = φ₂ x (repPt q) := ht
            rw [← ht', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
          have hy_eq : f3 y₁ q = f3 y₂ q := congrFun h q
          have hy_pt : φ₃ y₁ (repPt q) = φ₃ y₂ (repPt q) :=
            congrArg Subtype.val (Equiv.congr_fun hy_eq ⟨repPt q, MulAction.mem_orbit_self _⟩)
          have h12 : φ₃ (y₁⁻¹ * y₂) (repPt q) = repPt q := by
            rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hy_pt,
              ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
          have hres_ab : ∀ u v : P₃, φ₃ (u * v) (repPt q) = φ₃ (v * u) (repPt q) := by
            let Oq := MulAction.orbit P₃ (repPt q)
            let resq : P₃ →* Equiv.Perm Oq :=
              { toFun := fun u => (f3 u q)
                map_one' := congrFun (map_one f3) q
                map_mul' := fun u v => congrFun (map_mul f3 u v) q }
            have hpg_q : IsPGroup 3 resq.range :=
              (hP₃.to_quotient resq.ker).of_equiv (QuotientGroup.quotientKerEquivRange resq)
            obtain ⟨k, hk⟩ := hpg_q.exists_card_eq
            have hd : Nat.card resq.range ∣ (3 : ℕ).factorial := by
              have h1 := Subgroup.card_dvd_of_le (le_top : resq.range ≤ ⊤)
              rw [Subgroup.card_top, Nat.card_eq_fintype_card (α := Equiv.Perm Oq),
                Fintype.card_perm, hOof_card q] at h1
              exact h1
            have hk_le1 : k ≤ 1 := by
              rw [hk] at hd; by_contra hgt
              have : 9 ∣ 6 := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2 ≤ k)) hd
              norm_num at this
            have hcomm_r : ∀ u v : resq.range, u * v = v * u := by
              interval_cases k
              · have : Subsingleton resq.range :=
                  Finite.card_le_one_iff_subsingleton.mp (by rw [hk]; simp)
                intro u v; exact Subsingleton.elim _ _
              · have : IsCyclic resq.range := isCyclic_of_prime_card (by rw [hk, pow_one])
                exact IsCyclic.commGroup.mul_comm
            intro u v
            have h1 := congrArg Subtype.val
              (Equiv.congr_fun (congrArg Subtype.val (hcomm_r ⟨resq u, u, rfl⟩ ⟨resq v, v, rfl⟩))
                ⟨repPt q, MulAction.mem_orbit_self _⟩)
            change (φ₃ u * φ₃ v) (repPt q) = (φ₃ v * φ₃ u) (repPt q) at h1
            rwa [← map_mul, ← map_mul] at h1
          have : φ₃ (y₁⁻¹ * y₂) a = a := by
            have hconj_fix : φ₃ (y₁⁻¹ * y₂) (φ₂ x (repPt q)) = φ₂ x (repPt q) := by
              have hc := Equiv.congr_fun (hcomm x (y₁⁻¹ * y₂)) (repPt q)
              simp only [Equiv.Perm.mul_apply] at hc
              rw [← hc, h12]
            rw [← hta]
            change φ₃ (y₁⁻¹ * y₂) (φ₃ t⁻¹ (φ₂ x (repPt q))) = φ₃ t⁻¹ (φ₂ x (repPt q))
            rw [← Equiv.Perm.mul_apply, ← map_mul]
            have hrep_ab : ∀ u v : P₃, φ₃ (u * v) (φ₂ x (repPt q)) = φ₃ (v * u) (φ₂ x (repPt q)) := by
              intro u v
              have hc1 := Equiv.congr_fun (hcomm x (u * v)) (repPt q)
              have hc2 := Equiv.congr_fun (hcomm x (v * u)) (repPt q)
              simp only [Equiv.Perm.mul_apply] at hc1 hc2
              rw [← hc1, ← hc2, hres_ab u v]
            rw [hrep_ab, map_mul, Equiv.Perm.mul_apply, hconj_fix]
          rw [map_mul, map_inv, Equiv.Perm.mul_apply] at this
          have h1 := congrArg (φ₃ y₁) this
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
          exact h1.symm
      have hd := Subgroup.card_dvd_of_injective f3 hf3_inj
      have hcard_prod : Nat.card (∀ q : NQ, Equiv.Perm (Oof q)) = 6 ^ Fintype.card NQ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        have : ∀ q : NQ, Fintype.card (Equiv.Perm (Oof q)) = 6 := fun q => by
          rw [Fintype.card_perm, hOof_card q]; norm_num
        simp [this]
      rw [hcard_prod] at hd
      obtain ⟨e, he⟩ := hP₃.exists_card_eq
      rw [he] at hd ⊢
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3)
        (by positivity : 6 ^ Fintype.card NQ ≠ 0)).mp hd
      have hfac6 : (6 ^ Fintype.card NQ).factorization 3 = Fintype.card NQ := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : (6 : ℕ).factorization 3 = 1 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
            Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by norm_num),
            (by norm_num : Nat.Prime 3).factorization_self]
        rw [this, mul_one]
      rw [hfac6] at hle
      exact Nat.pow_le_pow_right (by norm_num) hle
    -- Now combine |NOrb| ≤ 4, 3 * |NOrb| + |F3| ≤ 12, 3 ≤ |NQ|, and 8 ≤ |P₂| ∣ |NOrb|! * |F3|!
    have hNQ_ge3 : 3 ≤ Fintype.card NQ := by
      by_contra hlt
      have : Nat.card P₃ ≤ 3 ^ 2 := hP₃_bound.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hNOrb_le4 : Fintype.card NOrb ≤ 4 := by omega
    have hNOrb_ge3 : 3 ≤ Fintype.card NOrb := by
      have : Fintype.card NQ ≤ Fintype.card NOrb :=
        Fintype.card_le_of_surjective Quotient.mk'' Quotient.mk''_surjective
      omega
    have hP2_dvd : Nat.card P₂ ∣ (Fintype.card NOrb).factorial * (Fintype.card F3).factorial := by
      have hd := Subgroup.card_dvd_of_injective comb hcomb_inj
      have hpc : Nat.card (Equiv.Perm NOrb × Equiv.Perm F3) =
          (Fintype.card NOrb).factorial * (Fintype.card F3).factorial := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_perm]
      rwa [hpc] at hd
    interval_cases hno : Fintype.card NOrb
    · -- |NOrb| = 3, |F3| ≤ 3, |NQ| = 3, so P₂ acts trivially on NOrb!
      have hF3_le3 : Fintype.card F3 ≤ 3 := by omega
      have hactN_triv : ∀ x : P₂, actN x = 1 := by
        intro x
        by_contra hne
        obtain ⟨o, ho⟩ : ∃ o : NOrb, actN x o ≠ o := by
          by_contra! hall; exact hne (Equiv.ext hall)
        have hlt_card : Fintype.card NQ < Fintype.card NOrb := by
          have heq_q : Quotient.mk'' (actN x o) = (Quotient.mk'' o : NQ) :=
            Quotient.sound' ⟨x, rfl⟩
          have hle_q : Fintype.card NQ ≤ Fintype.card NOrb :=
            Fintype.card_le_of_surjective Quotient.mk'' Quotient.mk''_surjective
          by_contra hge
          have heq_c : Fintype.card NQ = Fintype.card NOrb := by omega
          have hinj := (Fintype.bijective_iff_surjective_and_card (Quotient.mk'' : NOrb → NQ)).mpr
            ⟨Quotient.mk''_surjective, heq_c.symm⟩ |>.1
          exact ho (hinj heq_q)
        omega
      have hP2_inj_F3 : Function.Injective actF3 := fun x₁ x₂ h =>
        hcomb_inj (Prod.ext ((hactN_triv x₁).trans (hactN_triv x₂).symm) h)
      have hd := Subgroup.card_dvd_of_injective actF3 hP2_inj_F3
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm F3), Fintype.card_perm] at hd
      have hle6 : Nat.card P₂ ≤ 6 := (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans
        (by have := Nat.factorial_le hF3_le3; norm_num at this; exact this)
      omega
    · -- |NOrb| = 4, |F3| = 0, so P₂ embeds into Perm NOrb (size 24), and |NQ| ≥ 3!
      have hF3_0 : Fintype.card F3 = 0 := by omega
      have hactN_inj : Function.Injective actN := fun x₁ x₂ h =>
        hcomb_inj (Prod.ext h (Equiv.ext fun a => (Fintype.card_eq_zero_iff.mp hF3_0).elim a))
      -- If |NQ| = 4, actN is trivial (contradicting 8 ≤ |P₂|). If |NQ| = 3, one orbit has size 2 and two have size 1, so |P₂| ≤ 2 (contradicting 8 ≤ |P₂|)!
      have hNQ_le4 : Fintype.card NQ ≤ 4 :=
        (Fintype.card_le_of_surjective (Quotient.mk'' : NOrb → NQ) Quotient.mk''_surjective).trans_eq hno
      interval_cases hnq : Fintype.card NQ
      · -- |NQ| = 3: sum of 3 orbit sizes = 4 ⇒ sizes are (2, 1, 1) ⇒ P₂ preserves the unique size-2 orbit and fixes the other 2 points ⇒ |P₂| ≤ 2!
        have hsum4 : ∑ q : NQ, Fintype.card {o : NOrb // Quotient.mk'' o = q} = 4 := by
          rw [← Fintype.card_sigma, show 4 = Fintype.card NOrb from hno.symm]
          exact Fintype.card_congr
            { toFun := fun s => s.2.1
              invFun := fun o => ⟨Quotient.mk'' o, ⟨o, rfl⟩⟩
              left_inv := fun ⟨q, ⟨o, ho⟩⟩ => by subst ho; rfl
              right_inv := fun _ => rfl }
        have hpos : ∀ q : NQ, 1 ≤ Fintype.card {o : NOrb // Quotient.mk'' o = q} := fun q => by
          obtain ⟨o, ho⟩ := Quotient.exists_rep q
          exact Fintype.card_pos_iff.mpr ⟨⟨o, ho⟩⟩
        have hle2 : ∀ q : NQ, Fintype.card {o : NOrb // Quotient.mk'' o = q} ≤ 2 := fun q => by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun r : NQ => Fintype.card {o : NOrb // Quotient.mk'' o = r}) (Finset.mem_univ q)
          have hrest : (Finset.univ.erase q).card ≤ ∑ r ∈ Finset.univ.erase q,
              Fintype.card {o : NOrb // Quotient.mk'' o = r} := by
            calc (Finset.univ.erase q).card
                = ∑ _r ∈ Finset.univ.erase q, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun r _ => hpos r
          have hcard_er : (Finset.univ.erase q).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, hnq]
          omega
        -- Each fiber has size ≤ 2, so P₂ embeds into ∏ q, Perm (fiber q), size ≤ 2^3? Wait: only ONE fiber has size 2!
        have hprod_le2 : ∏ q : NQ, (Fintype.card {o : NOrb // Quotient.mk'' o = q}).factorial ≤ 2 := by
          have hex2 : ∃ q₀ : NQ, Fintype.card {o : NOrb // Quotient.mk'' o = q₀} = 2 := by
            by_contra! hall
            have hall1 : ∀ q : NQ, Fintype.card {o : NOrb // Quotient.mk'' o = q} = 1 := fun q => by
              have := hpos q; have := hle2 q; have := hall q; omega
            rw [Finset.sum_congr rfl fun q _ => hall1 q, Finset.sum_const,
              Finset.card_univ, hnq] at hsum4
            norm_num at hsum4
          obtain ⟨q₀, hq₀⟩ := hex2
          have hrest1 : ∀ q ∈ Finset.univ.erase q₀,
              Fintype.card {o : NOrb // Quotient.mk'' o = q} = 1 := fun q hq => by
            by_contra hne1
            have h2 : Fintype.card {o : NOrb // Quotient.mk'' o = q} = 2 := by
              have := hpos q; have := hle2 q; omega
            have hsplit := Finset.add_sum_erase Finset.univ
              (fun r : NQ => Fintype.card {o : NOrb // Quotient.mk'' o = r}) (Finset.mem_univ q₀)
            have hsplit2 := Finset.add_sum_erase (Finset.univ.erase q₀)
              (fun r : NQ => Fintype.card {o : NOrb // Quotient.mk'' o = r}) hq
            have hrest_ge1 : 1 ≤ ∑ r ∈ (Finset.univ.erase q₀).erase q,
                Fintype.card {o : NOrb // Quotient.mk'' o = r} := by
              have hcard1 : ((Finset.univ.erase q₀).erase q).card = 1 := by
                rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (Finset.mem_univ q₀),
                  Finset.card_univ, hnq]
              calc 1 = ((Finset.univ.erase q₀).erase q).card := hcard1.symm
                _ = ∑ _r ∈ (Finset.univ.erase q₀).erase q, 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun r _ => hpos r
            omega
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀), hq₀,
            Finset.prod_congr rfl fun q hq => by rw [hrest1 q hq]]
          norm_num
        let embF : P₂ →* ∀ q : NQ, Equiv.Perm {o : NOrb // Quotient.mk'' o = q} :=
          { toFun := fun x q =>
              { toFun := fun o => ⟨actN x o.1,
                  (Quotient.sound' (show MulAction.orbitRel P₂ NOrb (actN x o.1) o.1 from ⟨x, rfl⟩)).trans o.2⟩
                invFun := fun o => ⟨actN x⁻¹ o.1,
                  (Quotient.sound' (show MulAction.orbitRel P₂ NOrb (actN x⁻¹ o.1) o.1 from ⟨x⁻¹, rfl⟩)).trans o.2⟩
                left_inv := fun o => Subtype.ext (by
                  change (actN x⁻¹ * actN x) o.1 = o.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
                right_inv := fun o => Subtype.ext (by
                  change (actN x * actN x⁻¹) o.1 = o.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
            map_one' := funext fun q => Equiv.ext fun o => Subtype.ext (by simp)
            map_mul' := fun x y => funext fun q => Equiv.ext fun o => Subtype.ext (by simp [map_mul]) }
        have hemb_inj : Function.Injective embF := fun x₁ x₂ h => hactN_inj <| Equiv.ext fun o =>
          congrArg Subtype.val (Equiv.congr_fun (congrFun h (Quotient.mk'' o)) ⟨o, rfl⟩)
        have hd := Subgroup.card_dvd_of_injective embF hemb_inj
        have hpc : Nat.card (∀ q : NQ, Equiv.Perm {o : NOrb // Quotient.mk'' o = q}) =
            ∏ q : NQ, (Fintype.card {o : NOrb // Quotient.mk'' o = q}).factorial := by
          rw [Nat.card_eq_fintype_card, Fintype.card_pi]
          exact Finset.prod_congr rfl fun q _ => Fintype.card_perm
        rw [hpc] at hd
        have hle2' : Nat.card P₂ ≤ 2 := (Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.factorial_pos _) hd).trans hprod_le2
        omega
      · -- |NQ| = 4 = |NOrb|, so Quotient.mk'' is injective, hence actN is trivial!
        have hinjQ : Function.Injective (Quotient.mk'' : NOrb → NQ) :=
          (Fintype.bijective_iff_surjective_and_card (Quotient.mk'' : NOrb → NQ)).mpr
            ⟨Quotient.mk''_surjective, show Fintype.card NOrb = Fintype.card NQ by rw [hno, hnq]⟩ |>.1
        have htriv : ∀ x : P₂, actN x = 1 := fun x => Equiv.ext fun o =>
          hinjQ (Quotient.sound' ⟨x, rfl⟩)
        have hP2_1 : Nat.card P₂ ≤ 1 := by
          have : Subsingleton P₂ := ⟨fun x₁ x₂ => hactN_inj ((htriv x₁).trans (htriv x₂).symm)⟩
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_one_iff_subsingleton.mpr this
        omega

/-! === Part 5: Unconditional `14 ≤ H.index` and `24 ≤ Nat.card H` === -/

private lemma index_ge_14 {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤)
    (_hlt : Nat.card T < Nat.card H ^ 2)
    (hidx : H.index < Nat.card H)
    (hnab : ¬ ∀ x y : H, x * y = y * x)
    [Group.IsNilpotent H] : 14 ≤ H.index := by
  obtain ⟨hT_dvd, hH_dvd, hge5⟩ := simple_embed_alt_index hna H ht
  obtain ⟨p, hp, hp3⟩ := nilpotent_nonab_sylow_cube hnab
  have h3p := simple_three_prime_divisors hna
  have hmsq := simple_minFac_sq_dvd hna
  have hT_eq : Nat.card T = H.index * Nat.card H := H.index_mul_card.symm
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hT_pos : 0 < Nat.card T := Nat.card_pos
  by_contra hlt14
  have hle13 : H.index ≤ 13 := by omega
  have hno_pq : ∀ {a b : ℕ}, a.Prime → b.Prime →
      (∀ r ∈ (Nat.card T).primeFactors, r = a ∨ r = b) → False := by
    intro a b _ _ hall
    have hsub : (Nat.card T).primeFactors ⊆ {a, b} := fun r hr => by
      rcases hall r hr with rfl | rfl <;> simp
    have hle2 : (Nat.card T).primeFactors.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  interval_cases hk : H.index
  · -- k = 5: |H| ∣ 12, impossible since p^3 ∣ |H|
    have hp3' : p ^ 3 ∣ 12 := Nat.dvd_trans hp3 hH_dvd
    have : p = 2 := by
      have := hp.two_le; have : p ^ 3 ≤ 12 := Nat.le_of_dvd (by norm_num) hp3'
      by_contra hne; have : 3 ≤ p := by omega
      nlinarith [sq_nonneg p]
    subst this; norm_num at hp3'
  · -- k = 6: |H| ∣ 60, impossible since p^3 ∣ |H|
    have hp3' : p ^ 3 ∣ 60 := Nat.dvd_trans hp3 hH_dvd
    have : p = 2 ∨ p = 3 := by
      have := hp.two_le; have : p ^ 3 ≤ 60 := Nat.le_of_dvd (by norm_num) hp3'
      by_contra h; push Not at h
      have : 4 ≤ p := by omega
      nlinarith [sq_nonneg p]
    rcases this with rfl | rfl <;> norm_num at hp3'
  · -- k = 7: |H| ∣ 360, so p = 2 (8 ∣ |H|). If 3 or 5 ∣ |H|, zh_sylow gives d ∣ 7, d < 7, 5 ≤ d (empty). Else |T| = 7 * 2^a.
    have hH360 : Nat.card H ∣ 360 := by norm_num at hH_dvd; exact hH_dvd
    have hp2 : p = 2 := by
      have hp3' : p ^ 3 ∣ 360 := Nat.dvd_trans hp3 hH360
      have hle : p ^ 3 ≤ 360 := Nat.le_of_dvd (by norm_num) hp3'
      have h2 := hp.two_le
      by_contra hne
      have h3 : 3 ≤ p := by omega
      by_cases h3e : p = 3
      · subst h3e; norm_num at hp3'
      · by_cases h5e : p = 5
        · subst h5e; norm_num at hp3'
        · by_cases h7e : p = 7
          · subst h7e; norm_num at hp3'
          · have h8 : 8 ≤ p := by
              by_contra hlt8
              interval_cases p <;> first | exact hne rfl | exact h3e rfl | exact h5e rfl | exact h7e rfl | (norm_num at hp)
            have h512 : 512 ≤ p ^ 3 := calc
              512 = 8 ^ 3 := by norm_num
              _ ≤ p ^ 3 := Nat.pow_le_pow_left h8 3
            omega
    subst hp2
    by_cases h3 : 3 ∣ Nat.card H
    · obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht 3 (by norm_num) h3 (by rw [hk]; norm_num)
          (fun h27 => by have := Nat.dvd_trans h27 hH360; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    · by_cases h5 : 5 ∣ Nat.card H
      · obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
          simple_zh_sylow_bound hna H ht 5 (by norm_num) h5 (by rw [hk]; norm_num)
            (fun h125 => by have := Nat.dvd_trans h125 hH360; norm_num at this)
        rw [hk] at hdvd hdlt; interval_cases d <;> omega
      · refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 7) fun r hr => ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := (Nat.mem_primeFactors.mp hr).2.1
        rw [hT_eq] at hrd
        rcases hrp.dvd_mul.mp hrd with h7 | hH
        · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h7
        · left
          have h360 := Nat.dvd_trans hH hH360
          have hle : r ≤ 5 := by
            by_contra hgt
            have : ¬ r ∣ 360 := by
              have hfac : (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
              rw [hfac]
              intro hd
              rcases hrp.dvd_mul.mp hd with h1 | h5'
              · rcases hrp.dvd_mul.mp h1 with h2' | h3'
                · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h2'); omega
                · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3'); omega
              · have := Nat.le_of_dvd (by norm_num) h5'; omega
            exact this h360
          have h2 := hrp.two_le
          interval_cases r
          · rfl
          · exact (h3 hH).elim
          · norm_num at hrp
          · exact (h5 hH).elim
  · -- k = 8: |H| ∣ 2520, so p = 2 (8 ∣ |H|). Since 8 < |H|, some odd prime q ∈ {3,5,7} divides |H|, contradicting zh_sylow!
    have hH2520 : Nat.card H ∣ 2520 := by norm_num at hH_dvd; exact hH_dvd
    have hq_no : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → ¬ q ∣ 8 → ¬ q ^ 3 ∣ 2520 → False := by
      intro q hqp hqH hq8 hq3
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht q hqp hqH (by rw [hk]; exact hq8)
          (fun h => hq3 (Nat.dvd_trans h hH2520))
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    have hno3 : ¬ 3 ∣ Nat.card H := fun h => hq_no 3 (by norm_num) h (by norm_num) (by norm_num)
    have hno5 : ¬ 5 ∣ Nat.card H := fun h => hq_no 5 (by norm_num) h (by norm_num) (by norm_num)
    have hno7 : ¬ 7 ∣ Nat.card H := fun h => hq_no 7 (by norm_num) h (by norm_num) (by norm_num)
    refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) fun r hr => ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := (Nat.mem_primeFactors.mp hr).2.1
    rw [hT_eq] at hrd
    rcases hrp.dvd_mul.mp hrd with h8 | hH
    · left; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp (hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 3 from h8))
    · have h2520 := Nat.dvd_trans hH hH2520
      have hle : r ≤ 7 := by
        by_contra hgt
        have hfac : (2520 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
        rw [hfac] at h2520
        rcases hrp.dvd_mul.mp h2520 with h1 | h7'
        · rcases hrp.dvd_mul.mp h1 with h2 | h5'
          · rcases hrp.dvd_mul.mp h2 with h3 | h3'
            · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3'); omega
          · have := Nat.le_of_dvd (by norm_num) h5'; omega
        · have := Nat.le_of_dvd (by norm_num) h7'; omega
      have h2 := hrp.two_le
      interval_cases r
      · left; rfl
      · exact (hno3 hH).elim
      · norm_num at hrp
      · exact (hno5 hH).elim
      · norm_num at hrp
      · exact (hno7 hH).elim
  · -- k = 9: |H| ∣ 20160 = 2^6 * 3^2 * 5 * 7. q ∈ {5, 7} killed by zh_sylow. Else |T| = 2^a * 3^b!
    have hH20 : Nat.card H ∣ 20160 := by norm_num at hH_dvd; exact hH_dvd
    have hno5 : ¬ 5 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht 5 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH20; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    have hno7 : ¬ 7 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht 7 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH20; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) fun r hr => ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := (Nat.mem_primeFactors.mp hr).2.1
    rw [hT_eq] at hrd
    rcases hrp.dvd_mul.mp hrd with h9 | hH
    · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp (hrp.dvd_of_dvd_pow (show r ∣ 3 ^ 2 from h9))
    · have h20 := Nat.dvd_trans hH hH20
      have hle : r ≤ 7 := by
        by_contra hgt
        rw [show (20160 : ℕ) = 2 ^ 6 * 3 ^ 2 * 5 * 7 by norm_num] at h20
        rcases hrp.dvd_mul.mp h20 with h1 | h7'
        · rcases hrp.dvd_mul.mp h1 with h2 | h5'
          · rcases hrp.dvd_mul.mp h2 with h3 | h3'
            · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3'); omega
          · have := Nat.le_of_dvd (by norm_num) h5'; omega
        · have := Nat.le_of_dvd (by norm_num) h7'; omega
      have h2 := hrp.two_le
      interval_cases r
      · left; rfl
      · right; rfl
      · norm_num at hrp
      · exact (hno5 hH).elim
      · norm_num at hrp
      · exact (hno7 hH).elim
  · -- k = 10: |H| ∣ 181440 = 2^6 * 3^4 * 5 * 7.
    have hH18 : Nat.card H ∣ 181440 := by norm_num at hH_dvd; exact hH_dvd
    have h2T : 2 ∣ Nat.card T := by rw [hT_eq]; exact dvd_mul_of_dvd_left (by norm_num) _
    have hmin2 : (Nat.card T).minFac = 2 :=
      le_antisymm (Nat.minFac_le_of_dvd (by norm_num) h2T)
        (Nat.minFac_prime (by omega : Nat.card T ≠ 1)).two_le
    have h4T : 4 ∣ Nat.card T := by rw [hmin2] at hmsq; exact hmsq
    have h2H : 2 ∣ Nat.card H := by
      rw [hT_eq] at h4T; omega
    have hno7 : ¬ 7 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht 7 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH18; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    by_cases h27 : 27 ∣ Nat.card H
    · -- Use nilpotent_prime_pair_perm_bound with p = 3, q = 2, X = 9!
      obtain ⟨m, hm1, hmle, hfac⟩ :=
        nilpotent_prime_pair_perm_bound hna H ht 3 2 (by norm_num) (by norm_num) (by norm_num)
          (by exact Nat.dvd_trans (by norm_num : 3 ∣ 27) h27) h2H
      rw [hk] at hmle hfac
      have h3H : 3 ≤ (Nat.card H).factorization 3 :=
        ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hH_pos.ne').mp h27
      have hne_fac : ∀ a b : ℕ, ¬ 27 ∣ a.factorial * b.factorial →
          a.factorial.factorization 3 + b.factorial.factorization 3 < 3 := fun a b hnd => by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)]
        by_contra hge
        have hle3 : 3 ≤ (a.factorial * b.factorial).factorization 3 := Nat.le_of_not_lt hge
        exact hnd (((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization
          (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))).mpr hle3)
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl
      · have := hne_fac (10 - 1 - 2 * 1) 1 (by norm_num); omega
      · have := hne_fac (10 - 1 - 2 * 2) 2 (by norm_num); omega
      · have := hne_fac (10 - 1 - 2 * 3) 3 (by norm_num); omega
      · have := hne_fac (10 - 1 - 2 * 4) 4 (by norm_num); omega
    · have hno3 : ¬ 3 ∣ Nat.card H := fun h => by
        obtain ⟨d, hdvd, hdlt, hd5, hmod, _⟩ :=
          simple_zh_sylow_bound hna H ht 3 (by norm_num) h (by rw [hk]; norm_num) h27
        rw [hk] at hdvd hdlt; interval_cases d <;> omega
      refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 5) fun r hr => ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := (Nat.mem_primeFactors.mp hr).2.1
      rw [hT_eq] at hrd
      rcases hrp.dvd_mul.mp hrd with h10 | hH
      · rw [show (10 : ℕ) = 2 * 5 by norm_num] at h10
        rcases hrp.dvd_mul.mp h10 with h2' | h5'
        · left; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h2'
        · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h5'
      · have h18 := Nat.dvd_trans hH hH18
        have hle : r ≤ 7 := by
          by_contra hgt
          rw [show (181440 : ℕ) = 2 ^ 6 * 3 ^ 4 * 5 * 7 by norm_num] at h18
          rcases hrp.dvd_mul.mp h18 with h1 | h7'
          · rcases hrp.dvd_mul.mp h1 with h2 | h5'
            · rcases hrp.dvd_mul.mp h2 with h3 | h3'
              · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3); omega
              · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3'); omega
            · have := Nat.le_of_dvd (by norm_num) h5'; omega
          · have := Nat.le_of_dvd (by norm_num) h7'; omega
        have h2 := hrp.two_le
        interval_cases r
        · left; rfl
        · exact (hno3 hH).elim
        · norm_num at hrp
        · right; rfl
        · norm_num at hrp
        · exact (hno7 hH).elim
  · -- k = 11 (prime): every prime q | |H| satisfies q^3 | |H|, so q ∈ {2, 3}. Killed by orbit_3group_12_2group_lt8!
    have hH10 : Nat.card H ∣ 1814400 := by norm_num at hH_dvd; exact hH_dvd
    have hcube : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ^ 3 ∣ Nat.card H := by
      intro q hqp hqH
      by_contra hnq3
      have hq11 : ¬ q ∣ 11 := fun hd => by
        have hqe : q = 11 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hd
        subst hqe; have := Nat.dvd_trans hqH hH10; norm_num at this
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht q hqp hqH (by rw [hk]; exact hq11) hnq3
      rw [hk] at hdvd hdlt
      have : d = 1 := (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd d hdvd |>.resolve_right hdlt.ne
      omega
    have hq_in23 : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q = 2 ∨ q = 3 := by
      intro q hqp hqH
      have hq3 := Nat.dvd_trans (hcube q hqp hqH) hH10
      by_contra hnot; push Not at hnot
      have h5 : 5 ≤ q := by
        have := hqp.two_le; by_contra hlt5; interval_cases q <;> first | exact hnot.1 rfl | exact hnot.2 rfl | (norm_num at hqp)
      have hle7 : q ≤ 7 := by
        rw [show (1814400 : ℕ) = 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 by norm_num] at hq3
        have hq1 : q ∣ 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 := Nat.dvd_trans (dvd_pow_self q (by norm_num)) hq3
        rcases hqp.dvd_mul.mp hq1 with h1 | h7'
        · rcases hqp.dvd_mul.mp h1 with h2 | h5'
          · rcases hqp.dvd_mul.mp h2 with h3 | h3'
            · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h3'); omega
          · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h5'); omega
        · have := Nat.le_of_dvd (by norm_num) h7'; omega
      interval_cases q <;> (try norm_num at hqp) <;> (try norm_num at hq3)
    by_cases h2H : 2 ∣ Nat.card H
    · by_cases h3H : 3 ∣ Nat.card H
      · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
        have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        obtain ⟨P₂⟩ := (inferInstance : Nonempty (Sylow 2 H))
        obtain ⟨P₃⟩ := (inferInstance : Nonempty (Sylow 3 H))
        obtain ⟨φA, hφA_inj⟩ := simple_alt_embedding_H hna H ht
        let φ : H →* Equiv.Perm (Fin (H.index - 1)) := (alternatingGroup _).subtype.comp φA
        have hφ_inj : Function.Injective φ := Subtype.val_injective.comp hφA_inj
        exact orbit_3group_12_2group_lt8 (X := H.index - 1) (by omega)
          P₂.isPGroup' P₃.isPGroup'
          (by
            rw [P₂.card_eq_multiplicity]
            have hle := (by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization hH_pos.ne' |>.mp
              (hcube 2 (by norm_num) h2H)
            exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hle)
          (by
            rw [P₃.card_eq_multiplicity]
            have hle := (by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hH_pos.ne' |>.mp
              (hcube 3 (by norm_num) h3H)
            exact Nat.pow_le_pow_right (by norm_num : 0 < 3) hle)
          (φ.comp P₂.toSubgroup.subtype) (φ.comp P₃.toSubgroup.subtype)
          (hφ_inj.comp Subtype.val_injective) (hφ_inj.comp Subtype.val_injective)
          (fun x y => by
            change φ x.1 * φ y.1 = φ y.1 * φ x.1
            rw [← map_mul, ← map_mul, nilpotent_sylow_comm (by norm_num) P₂ P₃ x.1 y.1 x.2 y.2])
      · refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 11) fun r hr => ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := (Nat.mem_primeFactors.mp hr).2.1
        rw [hT_eq] at hrd
        rcases hrp.dvd_mul.mp hrd with h11 | hH
        · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h11
        · rcases hq_in23 r hrp hH with rfl | rfl
          · left; rfl
          · exact (h3H hH).elim
    · refine hno_pq (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11) fun r hr => ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := (Nat.mem_primeFactors.mp hr).2.1
      rw [hT_eq] at hrd
      rcases hrp.dvd_mul.mp hrd with h11 | hH
      · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h11
      · rcases hq_in23 r hrp hH with rfl | rfl
        · exact (h2H hH).elim
        · left; rfl
  · -- k = 12: |H| ∣ 11!/2 = 19958400 = 2^7 * 3^4 * 5^2 * 7 * 11. Kill 5, 7, 11 via zh_sylow!
    have hH11 : Nat.card H ∣ 19958400 := by norm_num at hH_dvd; exact hH_dvd
    have hno7 : ¬ 7 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, hmod, _⟩ :=
        simple_zh_sylow_bound hna H ht 7 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH11; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    have hno11 : ¬ 11 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, hmod, _⟩ :=
        simple_zh_sylow_bound hna H ht 11 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH11; norm_num at this)
      rw [hk] at hdvd hdlt; interval_cases d <;> omega
    have hno5 : ¬ 5 ∣ Nat.card H := fun h => by
      obtain ⟨d, hdvd, hdlt, hd5, hmod, hTdvd⟩ :=
        simple_zh_sylow_bound hna H ht 5 (by norm_num) h (by rw [hk]; norm_num)
          (fun h3 => by have := Nat.dvd_trans h3 hH11; norm_num at this)
      rw [hk] at hdvd hdlt
      have hd6 : d = 6 := by interval_cases d <;> omega
      rw [hd6] at hTdvd; norm_num at hTdvd
      have hT360 : Nat.card T ≤ 360 := by
        rw [Nat.card_eq_fintype_card]; exact Nat.le_of_dvd (by norm_num) hTdvd
      have hH30 : Nat.card H ≤ 30 := by rw [hT_eq] at hT360; omega
      have hH_ge13 : 13 ≤ Nat.card H := by omega
      have hp_cases : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le; by_contra hnot; push Not at hnot
        have : 4 ≤ p := by omega
        have : p ^ 3 ≤ 30 := (Nat.le_of_dvd hH_pos hp3).trans hH30
        nlinarith [sq_nonneg p]
      rcases hp_cases with rfl | rfl
      · have : 8 ∣ Nat.card H := hp3; omega
      · have : 27 ∣ Nat.card H := hp3; omega
    refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) fun r hr => ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := (Nat.mem_primeFactors.mp hr).2.1
    rw [hT_eq] at hrd
    rcases hrp.dvd_mul.mp hrd with h12 | hH
    · rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num] at h12
      rcases hrp.dvd_mul.mp h12 with h2' | h3'
      · left; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp (hrp.dvd_of_dvd_pow h2')
      · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h3'
    · have h11 := Nat.dvd_trans hH hH11
      have hle : r ≤ 11 := by
        by_contra hgt
        rw [show (19958400 : ℕ) = 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 * 11 by norm_num] at h11
        rcases hrp.dvd_mul.mp h11 with h1 | h11'
        · rcases hrp.dvd_mul.mp h1 with h2 | h7'
          · rcases hrp.dvd_mul.mp h2 with h3 | h5'
            · rcases hrp.dvd_mul.mp h3 with h4 | h3'
              · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h4); omega
              · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3'); omega
            · have := Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h5'); omega
          · have := Nat.le_of_dvd (by norm_num) h7'; omega
        · have := Nat.le_of_dvd (by norm_num) h11'; omega
      have h2 := hrp.two_le
      interval_cases r
      · left; rfl
      · right; rfl
      · norm_num at hrp
      · exact (hno5 hH).elim
      · norm_num at hrp
      · exact (hno7 hH).elim
      · norm_num at hrp
      · norm_num at hrp
      · norm_num at hrp
      · exact (hno11 hH).elim
  · -- k = 13 (prime): identical to k = 11! Every prime q | |H| satisfies q^3 | |H|, so q ∈ {2, 3}, killed by orbit_3group_12_2group_lt8!
    have hH12 : Nat.card H ∣ 239500800 := by norm_num at hH_dvd; exact hH_dvd
    have hcube : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ^ 3 ∣ Nat.card H := by
      intro q hqp hqH
      by_contra hnq3
      have hq13 : ¬ q ∣ 13 := fun hd => by
        have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hd
        subst hqe; have := Nat.dvd_trans hqH hH12; norm_num at this
      obtain ⟨d, hdvd, hdlt, hd5, _, _⟩ :=
        simple_zh_sylow_bound hna H ht q hqp hqH (by rw [hk]; exact hq13) hnq3
      rw [hk] at hdvd hdlt
      have : d = 1 := (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd d hdvd |>.resolve_right hdlt.ne
      omega
    have hq_in23 : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q = 2 ∨ q = 3 := by
      intro q hqp hqH
      have hq3 := Nat.dvd_trans (hcube q hqp hqH) hH12
      by_contra hnot; push Not at hnot
      have hle11 : q ≤ 11 := by
        rw [show (239500800 : ℕ) = 2 ^ 9 * 3 ^ 5 * 5 ^ 2 * 7 * 11 by norm_num] at hq3
        have hq1 : q ∣ 2 ^ 9 * 3 ^ 5 * 5 ^ 2 * 7 * 11 := Nat.dvd_trans (dvd_pow_self q (by norm_num)) hq3
        rcases hqp.dvd_mul.mp hq1 with h1 | h11'
        · rcases hqp.dvd_mul.mp h1 with h2 | h7'
          · rcases hqp.dvd_mul.mp h2 with h3 | h5'
            · rcases hqp.dvd_mul.mp h3 with h4 | h3'
              · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h4); omega
              · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h3'); omega
            · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h5'); omega
          · have := Nat.le_of_dvd (by norm_num) h7'; omega
        · have := Nat.le_of_dvd (by norm_num) h11'; omega
      have h2 := hqp.two_le
      interval_cases q <;> (try exact hnot.1 rfl) <;> (try exact hnot.2 rfl) <;> (try norm_num at hqp) <;> (try norm_num at hq3)
    by_cases h2H : 2 ∣ Nat.card H
    · by_cases h3H : 3 ∣ Nat.card H
      · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
        have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        obtain ⟨P₂⟩ := (inferInstance : Nonempty (Sylow 2 H))
        obtain ⟨P₃⟩ := (inferInstance : Nonempty (Sylow 3 H))
        obtain ⟨φA, hφA_inj⟩ := simple_alt_embedding_H hna H ht
        let φ : H →* Equiv.Perm (Fin (H.index - 1)) := (alternatingGroup _).subtype.comp φA
        have hφ_inj : Function.Injective φ := Subtype.val_injective.comp hφA_inj
        exact orbit_3group_12_2group_lt8 (X := H.index - 1) (by omega)
          P₂.isPGroup' P₃.isPGroup'
          (by
            rw [P₂.card_eq_multiplicity]
            have hle := (by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization hH_pos.ne' |>.mp
              (hcube 2 (by norm_num) h2H)
            exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hle)
          (by
            rw [P₃.card_eq_multiplicity]
            have hle := (by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hH_pos.ne' |>.mp
              (hcube 3 (by norm_num) h3H)
            exact Nat.pow_le_pow_right (by norm_num : 0 < 3) hle)
          (φ.comp P₂.toSubgroup.subtype) (φ.comp P₃.toSubgroup.subtype)
          (hφ_inj.comp Subtype.val_injective) (hφ_inj.comp Subtype.val_injective)
          (fun x y => by
            change φ x.1 * φ y.1 = φ y.1 * φ x.1
            rw [← map_mul, ← map_mul, nilpotent_sylow_comm (by norm_num) P₂ P₃ x.1 y.1 x.2 y.2])
      · refine hno_pq (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 13) fun r hr => ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := (Nat.mem_primeFactors.mp hr).2.1
        rw [hT_eq] at hrd
        rcases hrp.dvd_mul.mp hrd with h13 | hH
        · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h13
        · rcases hq_in23 r hrp hH with rfl | rfl
          · left; rfl
          · exact (h3H hH).elim
    · refine hno_pq (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 13) fun r hr => ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := (Nat.mem_primeFactors.mp hr).2.1
      rw [hT_eq] at hrd
      rcases hrp.dvd_mul.mp hrd with h13 | hH
      · right; exact (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h13
      · rcases hq_in23 r hrp hH with rfl | rfl
        · exact (h2H hH).elim
        · left; rfl

private lemma card_H_ge_24 {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (_ht : H ≠ ⊤)
    (hidx : H.index < Nat.card H) (hidx14 : 14 ≤ H.index)
    (hnab : ¬ ∀ x y : H, x * y = y * x) [Group.IsNilpotent H] :
    24 ≤ Nat.card H := by
  obtain ⟨p, hp, hp3⟩ := nilpotent_nonab_sylow_cube hnab
  have hge15 : 15 ≤ Nat.card H := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have h8 : 8 ∣ Nat.card H := hp3
    obtain ⟨m, hm⟩ := h8
    have hm_ge2 : 2 ≤ m := by omega
    by_cases hm2 : m = 2
    · subst hm2
      have hH16 : Nat.card H = 16 := hm
      have hT_eq : Nat.card T = H.index * 16 := by rw [← hH16]; exact H.index_mul_card.symm
      have hk_cases : H.index = 14 ∨ H.index = 15 := by omega
      rcases hk_cases with hk14 | hk15
      · have hT224 : Nat.card T = 224 := by rw [hT_eq, hk14]
        have h3 := simple_three_prime_divisors hna
        rw [hT224] at h3
        have hsub : (224 : ℕ).primeFactors ⊆ {2, 7} := fun r hr => by
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrd := (Nat.mem_primeFactors.mp hr).2.1
          rw [show (224 : ℕ) = 2 ^ 5 * 7 by norm_num] at hrd
          rcases hrp.dvd_mul.mp hrd with h1 | h7'
          · simp [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp (hrp.dvd_of_dvd_pow h1)]
          · simp [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp h7']
        have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      · -- |T| = 240: n_5 ∣ 48, n_5 ≡ 1 mod 5, n_5 ≥ 5, 240 ∣ n_5!/2 ⇒ n_5 = 16 ⇒ |N_T(P_5)| = 15 ⇒ abelian ⇒ Burnside!
        have hT240 : Nat.card T = 240 := by rw [hT_eq, hk15]
        have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 T))
        have hP5_card : Nat.card P5 = 5 := by
          rw [P5.card_eq_multiplicity, hT240]
          have : (240 : ℕ).factorization 5 = 1 := by
            rw [show (240 : ℕ) = 2 ^ 4 * 3 * 5 by norm_num,
              Nat.factorization_mul (by norm_num) (by norm_num),
              Nat.factorization_mul (by norm_num) (by norm_num),
              Finsupp.add_apply, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num),
              Nat.factorization_eq_zero_of_not_dvd (by norm_num),
              (by norm_num : Nat.Prime 5).factorization_self]
          rw [this, pow_one]
        let N := normalizer (P5 : Set T)
        have hN_ne_top : N ≠ ⊤ := fun htop => by
          have hPn : (P5 : Subgroup T).Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases hPn.eq_bot_or_eq_top with hb | htp
          · rw [hb, Subgroup.card_bot] at hP5_card; norm_num at hP5_card
          · rw [htp, Subgroup.card_top, hT240] at hP5_card; norm_num at hP5_card
        obtain ⟨hT_N, _, h5_N⟩ := simple_embed_alt_index hna N hN_ne_top
        have hN_mod : N.index % 5 = 1 := by
          have h := card_sylow_modEq_one 5 T
          rw [Sylow.card_eq_index_normalizer P5] at h
          simpa [Nat.ModEq] using h
        have hN_dvd48 : N.index ∣ 48 := by
          have hm := N.index_mul_card
          rw [hT240] at hm
          have h5dvd : 5 ∣ Nat.card N := hP5_card ▸ Subgroup.card_dvd_of_le (le_normalizer)
          obtain ⟨j, hj⟩ := h5dvd
          rw [hj] at hm
          exact ⟨j, by linarith⟩
        have hN_le48 : N.index ≤ 48 := Nat.le_of_dvd (by norm_num) hN_dvd48
        have hN_16 : N.index = 16 := by
          by_cases h6 : N.index = 6
          · rw [h6, hT240] at hT_N; norm_num at hT_N
          · interval_cases N.index <;> omega
        have hN_card15 : Nat.card N = 15 := by
          have hm := N.index_mul_card; rw [hT240, hN_16] at hm; omega
        -- Every group of order 15 is abelian (since N / C_N(P5) ↪ Aut(C_5) has order dividing gcd(3, 4) = 1)!
        have hle_C : N ≤ centralizer (P5 : Set T) := by
          have hmod_aut : Nat.card (MulAut P5) = 4 := by
            have : IsCyclic P5 := isCyclic_of_prime_card hP5_card
            rw [IsCyclic.card_mulAut, hP5_card, Nat.totient_prime (by norm_num)]
          have hrel_dvd_4 : (centralizer (P5 : Set T)).relIndex N ∣ 4 := by
            have hd := Subgroup.card_dvd_of_injective _
              (QuotientGroup.kerLift_injective P5.normalizerMonoidHom)
            rw [P5.normalizerMonoidHom_ker, hmod_aut] at hd
            exact hd
          have hrel_dvd_3 : (centralizer (P5 : Set T)).relIndex N ∣ 3 := by
            let CN : Subgroup T := centralizer (P5 : Set T) ⊓ N
            have h5c : 5 ∣ Nat.card CN := by
              have : IsCyclic P5 := isCyclic_of_prime_card hP5_card
              have hP_le : (P5 : Subgroup T) ≤ CN :=
                le_inf (fun x hx => mem_centralizer_iff.mpr fun y hy =>
                  congrArg Subtype.val (IsCyclic.commGroup.mul_comm ⟨y, hy⟩ ⟨x, hx⟩)) le_normalizer
              exact hP5_card ▸ Subgroup.card_dvd_of_le hP_le
            have hcard_mul : (centralizer (P5 : Set T)).relIndex N * Nat.card CN = Nat.card N := by
              have h1 := ((centralizer (P5 : Set T)).subgroupOf N).index_mul_card
              have heq_card : Nat.card ((centralizer (P5 : Set T)).subgroupOf N) = Nat.card CN := by
                have heq_sub : (centralizer (P5 : Set T)).subgroupOf N = CN.subgroupOf N := by
                  ext x; simp [CN]
                rw [heq_sub]
                exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : CN ≤ N)).toEquiv
              rw [heq_card] at h1
              exact h1
            rw [hN_card15] at hcard_mul
            obtain ⟨j, hj⟩ := h5c
            rw [hj] at hcard_mul
            exact ⟨j, by linarith⟩
          have hrel1 : (centralizer (P5 : Set T)).relIndex N = 1 :=
            Nat.eq_one_of_dvd_coprimes (by norm_num) hrel_dvd_3 hrel_dvd_4
          exact Subgroup.relIndex_eq_one.mp hrel1
        exact False.elim (simple_sylow_normalizer_not_le_centralizer hna 5 (by norm_num)
          (by rw [hT240]; norm_num) P5 hle_C)
    · omega
  · have hp3' : 3 ≤ p := by have := hp.two_le; omega
    have h27 : 27 ≤ p ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3' 3
    have := Nat.le_of_dvd Nat.card_pos hp3
    omega

/-! === Part 6: Intersection, center, and permutation-difference bounds === -/

private lemma forall_conj_inter_bound {T : Type} [Group T] [Fintype T] (H : Subgroup T) (g : T) :
    Nat.card H ^ 2 ≤ Nat.card T * Nat.card (H ⊓ H.map (MulAut.conj g).toMonoidHom : Subgroup T) := by
  classical
  let f : H × H → T := fun p => p.1.1 * g * p.2.1
  let I : Subgroup T := H ⊓ H.map (MulAut.conj g).toMonoidHom
  have hfib : ∀ t ∈ Finset.univ.image f, (Finset.univ.filter fun p : H × H => f p = t).card ≤ Nat.card I := by
    intro t ht
    obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp ht
    let inj : {p : H × H // f p = t} → I := fun p =>
      ⟨p₀.1.1⁻¹ * p.1.1.1, by
        refine ⟨H.mul_mem (H.inv_mem p₀.1.2) p.1.1.2, ?_⟩
        have heq : p.1.1.1 * g * p.1.2.1 = p₀.1.1 * g * p₀.2.1 := p.2.trans hp₀.symm
        refine ⟨p₀.2.1 * p.1.2.1⁻¹, H.mul_mem p₀.2.2 (H.inv_mem p.1.2.2), ?_⟩
        change g * (p₀.2.1 * p.1.2.1⁻¹) * g⁻¹ = p₀.1.1⁻¹ * p.1.1.1
        have := congrArg (fun z => p₀.1.1⁻¹ * z * p.1.2.1⁻¹ * g⁻¹) heq
        simpa [mul_assoc] using this.symm⟩
    have hinj : Function.Injective inj := by
      intro p₁ p₂ h
      have h1 : p₀.1.1⁻¹ * p₁.1.1.1 = p₀.1.1⁻¹ * p₂.1.1.1 := congrArg Subtype.val h
      have h1' : p₁.1.1.1 = p₂.1.1.1 := mul_left_cancel h1
      have heq : p₁.1.1.1 * g * p₁.1.2.1 = p₂.1.1.1 * g * p₂.1.2.1 := p₁.2.trans p₂.2.symm
      rw [h1'] at heq
      have h2' : p₁.1.2.1 = p₂.1.2.1 := mul_left_cancel heq
      exact Subtype.ext (Prod.ext (Subtype.ext h1') (Subtype.ext h2'))
    calc (Finset.univ.filter fun p : H × H => f p = t).card
        = Nat.card {p : H × H // f p = t} := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ Nat.card I := Nat.card_le_card_of_injective inj hinj
  have hle := Finset.card_le_mul_card_image (s := (Finset.univ : Finset (H × H))) (f := f)
    (Nat.card I) hfib
  have hdom : (Finset.univ : Finset (H × H)).card = Nat.card H ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card, sq]
  have himg : (Finset.univ.image f).card ≤ Nat.card T := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [hdom] at hle
  exact hle.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ himg)

private lemma center_bounds {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (_ht : H ≠ ⊤)
    (hnab : ¬ ∀ x y : H, x * y = y * x) [Group.IsNilpotent H] :
    1 < Nat.card (center H) ∧ Nat.card (center H) * Nat.card H ≤ Nat.card T := by
  have hnt_H : Nontrivial H := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hnab fun x y => Subsingleton.elim _ _
  have hc_gt1 : 1 < Nat.card (center H) := by
    have hne : center H ≠ ⊥ := @Group.IsNilpotent.center_ne_bot H _ hnt_H _
    have hne1 : Nat.card (center H) ≠ 1 := fun h => hne (Subgroup.card_eq_one.mp h)
    have hpos : 0 < Nat.card (center H) := Nat.card_pos
    omega
  let Z : Subgroup T := (center H).map H.subtype
  have hZ_card : Nat.card Z = Nat.card (center H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hH_le_C : H ≤ centralizer (Z : Set T) := by
    intro h hh
    rw [mem_centralizer_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact (congrArg Subtype.val (mem_center_iff.mp hy ⟨h, hh⟩)).symm
  have hbound := OMA.R_arxiv_2403_17783_R3.simple_centralizer_bound hna Z
  rw [hZ_card] at hbound
  exact ⟨hc_gt1, (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hH_le_C)).trans hbound⟩

private lemma no_perm_diff_fix_bound {T : Type} [Group T] [Fintype T]
    {H : Subgroup T} (hnab : ¬ ∀ x y : H, x * y = y * x)
    (hno : ¬ ∃ (s : ℕ) (c : Fin s → ℝ) (K L : Fin s → Subgroup T),
      (∀ i, 0 ≤ c i) ∧ (∀ i, K i ≤ L i) ∧
      (∀ h ∈ H, h ≠ 1 →
        (∑ i, c i * ((Nat.card {x : T ⧸ K i // h • x = x} : ℝ) -
          (Nat.card {x : T ⧸ L i // h • x = x} : ℝ))) ≤ -1) ∧
      ((∑ i, c i * ((Nat.card T : ℝ) / Nat.card (K i) -
        (Nat.card T : ℝ) / Nat.card (L i))) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H)
    (L : Subgroup T) (_hL : L ≠ ⊤) :
    ∃ h ∈ H, h ≠ 1 ∧ Nat.card {x : T ⧸ L // h • x = x} ^ 2 < H.index := by
  classical
  by_contra! hall
  let S : Finset H := Finset.univ.filter fun h : H => h.1 ≠ 1
  have hSne : S.Nonempty := by
    have : Nontrivial H := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact hnab fun x y => Subsingleton.elim _ _
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hh (Subtype.ext he)⟩⟩
  let f : H → ℕ := fun h => Nat.card {x : T ⧸ L // h.1 • x = x}
  obtain ⟨h₀, hh₀, hmin⟩ := S.exists_min_image f hSne
  let m : ℕ := f h₀
  have hm_sq : H.index ≤ m ^ 2 := hall h₀.1 h₀.2 (Finset.mem_filter.mp hh₀).2
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, zero_pow (by norm_num)] at hm_sq
    exact (Nat.card_pos (α := T ⧸ H)).ne' (Nat.le_zero.mp hm_sq)
  have hm_le_L : m ≤ L.index := by
    calc m = Nat.card {x : T ⧸ L // h₀.1 • x = x} := rfl
      _ ≤ Nat.card (T ⧸ L) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = L.index := rfl
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  apply hno
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => ⊥, fun _ => L,
    fun _ => inv_nonneg.mpr hmR_pos.le,
    fun _ => bot_le, ?_, ?_⟩
  · intro h hh hne
    have hfix_bot : Nat.card {x : T ⧸ (⊥ : Subgroup T) // h • x = x} = 0 := by
      have : IsEmpty {x : T ⧸ (⊥ : Subgroup T) // h • x = x} := ⟨fun ⟨x, hx⟩ => by
        obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
        have hm : (h * t)⁻¹ * t ∈ (⊥ : Subgroup T) := QuotientGroup.eq.mp hx
        have h1 : (h * t)⁻¹ * t = 1 := Subgroup.mem_bot.mp hm
        have ht : h * t = t := inv_mul_eq_one.mp h1
        exact hne (mul_right_cancel (ht.trans (one_mul t).symm))⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    have hle_m : m ≤ Nat.card {x : T ⧸ L // h • x = x} :=
      hmin ⟨h, hh⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hfix_bot,
      Nat.cast_zero, zero_sub]
    rw [mul_neg, neg_le_neg_iff]
    calc (1 : ℝ) = (m : ℝ)⁻¹ * (m : ℝ) := (inv_mul_cancel₀ hmR_pos.ne').symm
      _ ≤ (m : ℝ)⁻¹ * (Nat.card {x : T ⧸ L // h • x = x} : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle_m) (inv_nonneg.mpr hmR_pos.le)
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Subgroup.card_bot, Nat.cast_one, div_one]
    have hLidx_eq : (Nat.card T : ℝ) / Nat.card L = (L.index : ℝ) := by
      have hpos : (Nat.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      exact (div_eq_iff hpos).mpr (by exact_mod_cast L.index_mul_card.symm)
    rw [hLidx_eq]
    have hupper : (m : ℝ)⁻¹ * ((Nat.card T : ℝ) - (L.index : ℝ)) + 1 ≤ (Nat.card T : ℝ) / (m : ℝ) := by
      have hLge : (m : ℝ) ≤ (L.index : ℝ) := Nat.cast_le.mpr hm_le_L
      have h1 : 1 ≤ (L.index : ℝ) / (m : ℝ) := (le_div_iff₀ hmR_pos).mpr (by linarith)
      rw [mul_sub, ← div_eq_inv_mul, ← div_eq_inv_mul]
      linarith
    have hLHS_nn : 0 ≤ (m : ℝ)⁻¹ * ((Nat.card T : ℝ) - (L.index : ℝ)) + 1 := by
      have hle : (L.index : ℝ) ≤ (Nat.card T : ℝ) := by
        exact_mod_cast Nat.le_of_dvd Nat.card_pos ⟨Nat.card L, L.index_mul_card.symm⟩
      nlinarith [inv_nonneg.mpr hmR_pos.le]
    calc ((m : ℝ)⁻¹ * ((Nat.card T : ℝ) - (L.index : ℝ)) + 1) ^ 2
        ≤ ((Nat.card T : ℝ) / (m : ℝ)) ^ 2 := pow_le_pow_left₀ hLHS_nn hupper 2
      _ = (Nat.card T : ℝ) ^ 2 / (m : ℝ) ^ 2 := div_pow _ _ _
      _ ≤ (Nat.card T : ℝ) * Nat.card H := by
        rw [div_le_iff₀ (pow_pos hmR_pos 2)]
        have hT_eq : (Nat.card T : ℝ) = (H.index : ℝ) * Nat.card H := by
          exact_mod_cast H.index_mul_card.symm
        have hmsqR : (H.index : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm_sq
        have hprod := mul_le_mul_of_nonneg_left hmsqR
          (mul_nonneg (Nat.cast_nonneg (Nat.card T)) (Nat.cast_nonneg (Nat.card H)))
        nlinarith

private lemma odd_pgroup_index_bound {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk5 : 5 ≤ k) (hdiv : p ^ 3 ∣ (k - 1).factorial / 2) : 3 * p + 1 ≤ k := by
  have hp3 : p ^ 3 ∣ (k - 1).factorial :=
    Nat.dvd_trans hdiv (Nat.div_dvd_of_dvd (Nat.dvd_factorial (by norm_num) (by omega)))
  by_contra hlt
  have hkm : k - 1 < 3 * p := by omega
  -- Count multiples of p in {1, ..., k - 1}: there are at most 2, and none is divisible by p^2 (since p^2 ≥ 3*p)!
  have hle_fac : (k - 1).factorial.factorization p ≤ 2 := by
    have hprod_eq : (k - 1).factorial = ∏ i ∈ Finset.Icc 1 (k - 1), i := by
      clear hdiv hp3 hlt hkm hodd hp hk5
      induction (k - 1) with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, mul_comm]
    rw [hprod_eq, Nat.factorization_prod (fun i hi => by
      have := (Finset.mem_Icc.mp hi).1; omega), Finsupp.finsetSum_apply]
    have hp_ge3 : 3 ≤ p := by
      obtain ⟨t, ht⟩ := hodd; have := hp.two_le; omega
    have hval : ∀ i ∈ Finset.Icc 1 (k - 1), i.factorization p ≤ if p ∣ i then 1 else 0 := by
      intro i hi
      by_cases hpi : p ∣ i
      · rw [if_pos hpi]
        by_contra hgt
        have h2 : 2 ≤ i.factorization p := by omega
        have hp2dvd : p ^ 2 ∣ i := (hp.pow_dvd_iff_le_factorization (by
          have := (Finset.mem_Icc.mp hi).1; omega)).mpr h2
        have hle_i : p ^ 2 ≤ i := Nat.le_of_dvd (Finset.mem_Icc.mp hi).1 hp2dvd
        have hhi := (Finset.mem_Icc.mp hi).2
        nlinarith
      · rw [if_neg hpi, Nat.factorization_eq_zero_of_not_dvd hpi]
    calc ∑ i ∈ Finset.Icc 1 (k - 1), i.factorization p
        ≤ ∑ i ∈ Finset.Icc 1 (k - 1), if p ∣ i then 1 else 0 := Finset.sum_le_sum hval
      _ = ((Finset.Icc 1 (k - 1)).filter fun i => p ∣ i).card := by simp
      _ ≤ ({p, 2 * p} : Finset ℕ).card := Finset.card_le_card fun i hi => by
          obtain ⟨hmem, ⟨c, rfl⟩⟩ := Finset.mem_filter.mp hi
          have h1 := (Finset.mem_Icc.mp hmem).1
          have h2 := (Finset.mem_Icc.mp hmem).2
          have hc1 : 1 ≤ c := by nlinarith
          have hc2 : c ≤ 2 := by nlinarith
          interval_cases c <;> simp [mul_comm]
      _ ≤ 2 := Finset.card_le_two
  have hge3 : 3 ≤ (k - 1).factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hp3
  omega

private lemma center_involution_of_even {H : Type} [Group H] [Finite H] [Group.IsNilpotent H]
    (heven : Even (Nat.card H)) :
    ∃ z : H, z ∈ center H ∧ orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 H))
  have h2dvd : 2 ∣ Nat.card H := even_iff_two_dvd.mp heven
  have hP2_gt1 : 1 < Nat.card P2 := by
    rw [P2.card_eq_multiplicity]
    have h1 : 1 ≤ (Nat.card H).factorization 2 :=
      ((by norm_num : Nat.Prime 2).dvd_iff_one_le_factorization (Nat.card_pos (α := H)).ne').mp h2dvd
    exact one_lt_pow₀ (by norm_num) (by omega)
  have : Nontrivial P2 := Finite.one_lt_card_iff_nontrivial.mp hP2_gt1
  have : Nontrivial (center P2) := P2.isPGroup'.center_nontrivial
  obtain ⟨w, hw_ne⟩ := exists_ne (1 : center P2)
  obtain ⟨e, he⟩ := P2.isPGroup'.exists_card_eq
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp (he ▸ orderOf_dvd_natCard w.1)
  have hs_pos : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, pow_zero] at hs
    exact hw_ne (Subtype.ext (orderOf_eq_one_iff.mp hs))
  let z : H := w.1.1 ^ 2 ^ (s - 1)
  have hz_mem_P2 : z ∈ P2 := P2.pow_mem w.1.2 _
  have hz_ord : orderOf z = 2 := by
    change orderOf (w.1.1 ^ 2 ^ (s - 1)) = 2
    rw [orderOf_pow, show orderOf w.1.1 = orderOf w.1 from Subgroup.orderOf_coe w.1, hs,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : s - 1 ≤ s)),
      show 2 ^ s / 2 ^ (s - 1) = 2 by
        rw [Nat.pow_div (by omega : s - 1 ≤ s) (by norm_num), show s - (s - 1) = 1 by omega, pow_one]]
  have hz_cent : z ∈ center H := by
    rw [mem_center_iff]
    have hgen := nilpotent_sylow_iSup_eq_top (H := H)
    have hle_c : (⨆ (p : (Nat.card H).primeFactors),
        sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2)) ≤ centralizer ({z} : Set H) := by
      refine iSup_le fun p x hx => ?_
      rw [mem_centralizer_iff]
      intro h hh; rw [Set.mem_singleton_iff.mp hh]
      have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      by_cases hp2 : p.1 = 2
      · have hsub : sylowSub (H := H) p.1 (Nat.prime_of_mem_primeFactors p.2) = (P2 : Subgroup H) := by
          dsimp only [sylowSub]
          cases p with
          | mk pv hpv =>
            dsimp only at hp2 ⊢; subst hp2
            have hU : Unique (Sylow 2 H) := Sylow.unique_of_normal P2 inferInstance
            exact congrArg (fun S : Sylow 2 H => (S : Subgroup H))
              ((hU.uniq (Classical.arbitrary (Sylow 2 H))).trans (hU.uniq P2).symm)
        have hxP2 : x ∈ (P2 : Subgroup H) := by rwa [← hsub]
        have hw_c : (⟨x, hxP2⟩ : P2) * w.1 = w.1 * ⟨x, hxP2⟩ :=
          mem_center_iff.mp w.2 ⟨x, hxP2⟩
        have hxw : Commute x w.1.1 := congrArg Subtype.val hw_c
        exact (hxw.pow_right _).eq.symm
      · exact (nilpotent_sylow_comm hp2 (Classical.arbitrary _) P2 x z hx hz_mem_P2).symm
    intro g
    exact (mem_centralizer_iff.mp (hle_c (hgen ▸ trivial)) z rfl).symm
  exact ⟨z, hz_cent, hz_ord⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2403_17783_R3_H2_R1.H1 := by
  unfold OMA.R_arxiv_2403_17783_R3_H2_R1.H1
  intro h1 h2 h3 h4 T _ _ _ hna H ht hi hpf hlt hcent hidx hnab hcert hnil
  have h3p := simple_three_prime_divisors hna
  have hcl := fun g hg => simple_not_prime_power_class hna g hg
  have hmsq := simple_minFac_sq_dvd hna
  have hburn := simple_sylow_normalizer_not_le_centralizer hna
  obtain ⟨hT_alt, hH_alt, _⟩ := simple_embed_alt_index hna H ht
  have hidx14 := index_ge_14 hna H ht hlt hidx hnab
  have hH24 := card_H_ge_24 hna H ht hidx hidx14 hnab
  have hinter := forall_conj_inter_bound H
  obtain ⟨hZ1, hZH⟩ := center_bounds hna H ht hnab
  have hfix := no_perm_diff_fix_bound hnab hcert
  by_cases hpg : ∃ p : ℕ, p.Prime ∧ IsPGroup p H
  · obtain ⟨p, hp, hP⟩ := hpg
    by_cases hp2 : p = 2
    · subst hp2
      exact h1 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil hidx14 hH24 h3p
        (fun g hg ⟨q, c, hq, hc⟩ => hcl g hg q c hq hc)
        hmsq hburn hT_alt hH_alt hinter hZ1 hZH hfix hP
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have hp3 : p ^ 3 ∣ Nat.card H := by
        obtain ⟨q, hq, hq3⟩ := nilpotent_nonab_sylow_cube hnab
        have hqp : q = p := by
          have : Fact p.Prime := ⟨hp⟩
          obtain ⟨a, ha⟩ := hP.exists_card_eq
          have hdvd := Nat.dvd_trans (Nat.pow_dvd_pow q (by norm_num : 1 ≤ 3)) hq3
          rw [ha] at hdvd
          exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (by simpa using hdvd))
        exact hqp ▸ hq3
      have h3p1 : 3 * p + 1 ≤ H.index :=
        odd_pgroup_index_bound hp hodd (by omega : 5 ≤ H.index) (Nat.dvd_trans hp3 hH_alt)
      exact h2 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil hidx14 hH24 h3p
        (fun g hg ⟨q, c, hq, hc⟩ => hcl g hg q c hq hc)
        hmsq hburn hT_alt hH_alt hinter hZ1 hZH hfix ⟨p, hp, hodd, hP, hp3, h3p1⟩
  · have hzh := fun q hq hqH hqIdx hq3 => simple_zh_sylow_bound hna H ht q hq hqH hqIdx hq3
    have hpair := fun p q hp hq hpq hpH hqH =>
      nilpotent_prime_pair_perm_bound hna H ht p q hp hq hpq hpH hqH
    have hcube := nilpotent_nonab_sylow_cube hnab
    rcases Nat.even_or_odd (Nat.card H) with hev | hodd
    · obtain ⟨z, hzC, hzO⟩ := center_involution_of_even hev
      have hzT : z.1 ∈ centralizer (H : Set T) :=
        mem_centralizer_iff.mpr fun h hh => congrArg Subtype.val (mem_center_iff.mp hzC ⟨h, hh⟩)
      have hzOT : orderOf z.1 = 2 := (Subgroup.orderOf_coe z).trans hzO
      exact h3 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil hidx14 hH24 h3p
        (fun g hg ⟨q, c, hq, hc⟩ => hcl g hg q c hq hc)
        hmsq hburn hT_alt hH_alt hinter hZ1 hZH hfix hzh hpair hcube hpg hev ⟨z.1, z.2, hzT, hzOT⟩
    · exact h4 T hna H ht hi hpf hlt hcent hidx hnab hcert hnil hidx14 hH24 h3p
        (fun g hg ⟨q, c, hq, hc⟩ => hcl g hg q c hq hc)
        hmsq hburn hT_alt hH_alt hinter hZ1 hZH hfix hzh hpair hcube hpg hodd

end OMA.R_arxiv_2403_17783_R3_H2_R1_H1_R1
