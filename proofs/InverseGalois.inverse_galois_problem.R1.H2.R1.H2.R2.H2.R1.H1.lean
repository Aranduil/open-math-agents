import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-
# Inverse Galois Realizability for Non-Solvable Finite Groups of Order ≤ 100

Proves `OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H2_R1.H1`: every finite
non-solvable group `G` with `Nat.card G ≤ 100` is a quotient of (in fact isomorphic to) a
finite Galois group realizable over `ℚ`.

1. Elementary Sylow theory, the `2 · odd` Cayley-sign lemma, and a subgroup-index classification
   show that every finite non-solvable group of order at most `100` is isomorphic to `A₅`.
2. The Bring–Jerrard quintic `f(X) = X⁵ + 20X + 16 ∈ ℚ[X]` is irreducible modulo `3`, has
   square discriminant `Δ² = 32000²` (forcing `Gal(f) ≤ A₅`), and its cyclic `D₅`-invariant
   `α = ∑ rᵢ rᵢ₊₁` satisfies the sextic resolvent `α⁶ - 100α⁴ + 6000α² + 40000 = Δ·α` via
   a `ℤ/5ℤ` Fourier circulant identity in `AdjoinRoot (X⁴ + X³ + X² + X + 1)`. Since neither
   sign of `X⁶ - 100X⁴ + 6000X² ± 32000X + 40000` has a root modulo `7`, `Gal(f) ≃* A₅`.

Author: Xavier Butler (with AI research assistance).
-/

namespace InverseGaloisLe100H1Aux

-- ============================================================================
-- Section 0: Small Arithmetic and Permutation Helpers
-- ============================================================================

private lemma factorization_eq_of_dvd {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) (hnd : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have h1 : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have h2 : ¬ k + 1 ≤ n.factorization p := fun hle =>
    hnd ((hp.pow_dvd_iff_le_factorization hn).mpr hle)
  omega

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a b : α) :
    σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
  ext t
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
  by_cases h1 : t = σ a
  · subst h1; simp only [Equiv.symm_apply_apply, Equiv.swap_apply_left]
  · by_cases h2 : t = σ b
    · subst h2; simp only [Equiv.symm_apply_apply, Equiv.swap_apply_right]
    · have hs1 : σ.symm t ≠ a := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
      have hs2 : σ.symm t ≠ b := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2, Equiv.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Kernel of left-coset action `G →* Perm (G ⧸ H)` is contained in `H`. -/
private lemma toPermHom_quotient_ker_le {G : Type*} [Group G] (H : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ H)).ker ≤ H := by
  intro x hx
  have hfix : (MulAction.toPermHom G (G ⧸ H)) x (QuotientGroup.mk (1 : G)) =
      QuotientGroup.mk (1 : G) := by
    rw [MonoidHom.mem_ker.mp hx]; rfl
  change QuotientGroup.mk (x * 1) = QuotientGroup.mk (1 : G) at hfix
  rw [mul_one, QuotientGroup.eq] at hfix
  simpa using H.inv_mem hfix

/-- Cardinality of `Equiv.Perm α` equals `(Nat.card α)!`. -/
private lemma natCard_perm (α : Type*) [Finite α] :
    Nat.card (Equiv.Perm α) = (Nat.card α).factorial := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]

-- ============================================================================
-- Section 1: The Alternating Group A₅, Simplicity, and Transitive Subgroups
-- ============================================================================

private abbrev A5 : Subgroup (Equiv.Perm (Fin 5)) :=
  (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker

private lemma card_A5 : Nat.card A5 = 60 := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap (0 : Fin 5) 1, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)⟩
  have hmul : Nat.card A5 * Nat.card (Equiv.Perm (Fin 5) ⧸ A5) = Nat.card (Equiv.Perm (Fin 5)) :=
    Subgroup.card_mul_index A5
  have hquot : Nat.card (Equiv.Perm (Fin 5) ⧸ A5) = Nat.card ℤˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
  have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hunits : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hquot, hunits, hperm] at hmul
  omega

private def cycle3 (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) : A5 :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap b c) = 1
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
    decide⟩

private lemma exists_compl_pair : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    ∃ d e : Fin 5, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧
      ∀ x : Fin 5, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  decide

private lemma exists_fifth : ∀ a b d e : Fin 5,
    a ≠ b → d ≠ a → d ≠ b → d ≠ e → e ≠ a → e ≠ b →
    ∃ f : Fin 5, f ≠ a ∧ f ≠ b ∧ f ≠ d ∧ f ≠ e ∧
      ∀ t : Fin 5, t = a ∨ t = b ∨ t = d ∨ t = e ∨ t = f := by
  decide

private lemma swap_mul_swap_eq_cycle3_mul : ∀ a b c d : Fin 5,
    a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    Equiv.swap a b * Equiv.swap c d =
      (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) := by
  intro a b c d hab hcd hac had hbc hbd
  ext t
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hta : t = a
  · subst hta
    simp only [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab hac]
  · by_cases htb : t = b
    · subst htb
      simp only [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    · by_cases htc : t = c
      · subst htc
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
          Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]
      · by_cases htd : t = d
        · subst htd
          simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_left]
        · simp only [Equiv.swap_apply_of_ne_of_ne htc htd, Equiv.swap_apply_of_ne_of_ne hta htb,
            Equiv.swap_apply_of_ne_of_ne htb htc]

private lemma cycle3_conj_in_A5 (a b c x y z : Fin 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ g : A5, g * cycle3 a b c hab hbc * g⁻¹ = cycle3 x y z hxy hyz := by
  obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec, hcov1⟩ :=
    exists_compl_pair a b c hab hbc hac
  obtain ⟨u, v, huv, hux, huy, huz, hvx, hvy, hvz, hcov2⟩ :=
    exists_compl_pair x y z hxy hyz hxz
  let f : Fin 5 → Fin 5 := fun t =>
    if t = a then x else if t = b then y else if t = c then z else if t = d then u else v
  let fi : Fin 5 → Fin 5 := fun t =>
    if t = x then a else if t = y then b else if t = z then c else if t = u then d else e
  have hli : Function.LeftInverse fi f := by
    intro t
    rcases hcov1 t with rfl | rfl | rfl | rfl | rfl
    · simp only [f, fi, ↓reduceIte]
    · simp only [f, fi, hab.symm, hxy.symm, ↓reduceIte]
    · simp only [f, fi, hac.symm, hbc.symm, hxz.symm, hyz.symm, ↓reduceIte]
    · simp only [f, fi, hda, hdb, hdc, hux, huy, huz, ↓reduceIte]
    · simp only [f, fi, hea, heb, hec, hde.symm, hvx, hvy, hvz, huv.symm, ↓reduceIte]
  have hri : Function.RightInverse fi f := by
    intro t
    rcases hcov2 t with rfl | rfl | rfl | rfl | rfl
    · simp only [f, fi, ↓reduceIte]
    · simp only [f, fi, hxy.symm, hab.symm, ↓reduceIte]
    · simp only [f, fi, hxz.symm, hyz.symm, hac.symm, hbc.symm, ↓reduceIte]
    · simp only [f, fi, hux, huy, huz, hda, hdb, hdc, ↓reduceIte]
    · simp only [f, fi, hvx, hvy, hvz, huv.symm, hea, heb, hec, hde.symm, ↓reduceIte]
  let τ : Equiv.Perm (Fin 5) := ⟨f, fi, hli, hri⟩
  have hτa : τ a = x := by simp only [τ, Equiv.coe_fn_mk, f, ↓reduceIte]
  have hτb : τ b = y := by simp only [τ, Equiv.coe_fn_mk, f, hab.symm, ↓reduceIte]
  have hτc : τ c = z := by simp only [τ, Equiv.coe_fn_mk, f, hac.symm, hbc.symm, ↓reduceIte]
  have hconj : ∀ σ : Equiv.Perm (Fin 5), σ a = x → σ b = y → σ c = z →
      σ * (Equiv.swap a b * Equiv.swap b c) * σ⁻¹ = Equiv.swap x y * Equiv.swap y z := by
    intro σ hσa hσb hσc
    have h1 : σ * Equiv.swap a b * σ⁻¹ = Equiv.swap x y := by
      rw [perm_conj_swap, hσa, hσb]
    have h2 : σ * Equiv.swap b c * σ⁻¹ = Equiv.swap y z := by
      rw [perm_conj_swap, hσb, hσc]
    calc σ * (Equiv.swap a b * Equiv.swap b c) * σ⁻¹
        = (σ * Equiv.swap a b * σ⁻¹) * (σ * Equiv.swap b c * σ⁻¹) := by group
      _ = Equiv.swap x y * Equiv.swap y z := by rw [h1, h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hpos | hneg
  · exact ⟨⟨τ, hpos⟩, Subtype.ext (hconj τ hτa hτb hτc)⟩
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap u v * τ
    have hσ_sign : Equiv.Perm.sign σ = 1 := by
      rw [map_mul, Equiv.Perm.sign_swap huv, hneg]; decide
    have hσa : σ a = x := by
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, hτa,
        Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm]
    have hσb : σ b = y := by
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, hτb,
        Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm]
    have hσc : σ c = z := by
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, hτc,
        Equiv.swap_apply_of_ne_of_ne huz.symm hvz.symm]
    exact ⟨⟨σ, hσ_sign⟩, Subtype.ext (hconj σ hσa hσb hσc)⟩

/-- Every subgroup of `A₅` containing all 3-cycles equals `⊤`. -/
private lemma eq_top_of_all_cycle3 (N : Subgroup A5)
    (h3 : ∀ (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c), a ≠ c → cycle3 a b c hab hbc ∈ N) :
    N = ⊤ := by
  have hpair : ∀ (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d),
      (⟨Equiv.swap a b * Equiv.swap c d, by
        change Equiv.Perm.sign _ = 1
        rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) ∈ N := by
    intro a b c d hab hcd
    by_cases hbc : b = c
    · subst hbc
      by_cases had : a = d
      · subst had
        have h1 : (⟨Equiv.swap a b * Equiv.swap b a, by
            change Equiv.Perm.sign _ = 1
            rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab.symm]; decide⟩ : A5) = 1 := by
          apply Subtype.ext
          change Equiv.swap a b * Equiv.swap b a = 1
          rw [Equiv.swap_comm b a]; exact Equiv.swap_mul_self a b
        rw [h1]; exact N.one_mem
      · exact h3 a b d hab hcd had
    · by_cases hbd : b = d
      · subst hbd
        by_cases hac : a = c
        · subst hac
          have h1 : (⟨Equiv.swap a b * Equiv.swap a b, by
              change Equiv.Perm.sign _ = 1
              rw [map_mul, Equiv.Perm.sign_swap hab]; decide⟩ : A5) = 1 :=
            Subtype.ext (Equiv.swap_mul_self a b)
          rw [h1]; exact N.one_mem
        · have hmem := h3 a b c hab hcd.symm hac
          have heq : (⟨Equiv.swap a b * Equiv.swap c b, by
              change Equiv.Perm.sign _ = 1
              rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
              cycle3 a b c hab hcd.symm := by
            apply Subtype.ext; change Equiv.swap a b * Equiv.swap c b = Equiv.swap a b * Equiv.swap b c
            rw [Equiv.swap_comm c b]
          rwa [heq]
      · by_cases hac : a = c
        · subst hac
          have hmem := h3 b a d hab.symm hcd hbd
          have heq : (⟨Equiv.swap a b * Equiv.swap a d, by
              change Equiv.Perm.sign _ = 1
              rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
              cycle3 b a d hab.symm hcd := by
            apply Subtype.ext; change Equiv.swap a b * Equiv.swap a d = Equiv.swap b a * Equiv.swap a d
            rw [Equiv.swap_comm a b]
          rwa [heq]
        · by_cases had : a = d
          · subst had
            have hmem := h3 b a c hab.symm hcd.symm hbc
            have heq : (⟨Equiv.swap a b * Equiv.swap c a, by
                change Equiv.Perm.sign _ = 1
                rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
                cycle3 b a c hab.symm hcd.symm := by
              apply Subtype.ext; change Equiv.swap a b * Equiv.swap c a = Equiv.swap b a * Equiv.swap a c
              rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
            rwa [heq]
          · have hmul := N.mul_mem (h3 a b c hab hbc hac) (h3 b c d hbc hcd hbd)
            have heq : (⟨Equiv.swap a b * Equiv.swap c d, by
                change Equiv.Perm.sign _ = 1
                rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩ : A5) =
                cycle3 a b c hab hbc * cycle3 b c d hbc hcd :=
              Subtype.ext (swap_mul_swap_eq_cycle3_mul a b c d hab hcd hac had hbc hbd)
            rwa [heq]
  have hgen : ∀ (σ : Equiv.Perm (Fin 5)),
      (∀ (hs : Equiv.Perm.sign σ = 1), (⟨σ, hs⟩ : A5) ∈ N) ∧
      (∀ (a b : Fin 5) (hab : a ≠ b) (hs : Equiv.Perm.sign (Equiv.swap a b * σ) = 1),
        (⟨Equiv.swap a b * σ, hs⟩ : A5) ∈ N) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      refine ⟨fun _ => N.one_mem, fun a b hab hs => ?_⟩
      rw [mul_one, Equiv.Perm.sign_swap hab] at hs
      exact absurd hs (by decide)
    | swap_mul f x y hxy ih =>
      refine ⟨fun hs => ih.2 x y hxy hs, fun a b hab hs => ?_⟩
      have hf_sign : Equiv.Perm.sign f = 1 := by
        rw [map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hxy] at hs
        rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h1 | h1
        · exact h1
        · rw [h1] at hs; exact absurd hs (by decide)
      have hmul := N.mul_mem (hpair a b x y hab hxy) (ih.1 hf_sign)
      have heq : (⟨Equiv.swap a b * (Equiv.swap x y * f), hs⟩ : A5) =
          ⟨Equiv.swap a b * Equiv.swap x y, by
            change Equiv.Perm.sign _ = 1
            rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hxy]; decide⟩ *
          ⟨f, hf_sign⟩ := Subtype.ext (by simp only [Subgroup.coe_mul, mul_assoc])
      rwa [heq]
  ext x
  simp only [Subgroup.mem_top, iff_true]
  exact (hgen x.1).1 x.2

/-- Commutator identity for a double transposition `(a b)(d e)` with `(a b f)`. -/
private lemma comm_double_swap (a b d e f : Fin 5) (x : Equiv.Perm (Fin 5))
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hde : d ≠ e) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfd : f ≠ d) (hfe : f ≠ e)
    (hcov : ∀ t : Fin 5, t = a ∨ t = b ∨ t = d ∨ t = e ∨ t = f)
    (hxa : x a = b) (hxb : x b = a) (hxd : x d = e) (hxe : x e = d) (hxf : x f = f) :
    let g := Equiv.swap a b * Equiv.swap b f
    g * x * g⁻¹ * x⁻¹ = Equiv.swap a f * Equiv.swap f b := by
  intro g
  have hx_eq : x = Equiv.swap a b * Equiv.swap d e := by
    ext t
    rcases hcov t with rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm, Equiv.swap_apply_left, hxa]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm, Equiv.swap_apply_right, hxb]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hea heb, hxd]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hda hdb, hxe]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hfd hfe,
        Equiv.swap_apply_of_ne_of_ne hfa hfb, hxf]
  rw [hx_eq]
  have hdec : ∀ a b d e f : Fin 5,
      a ≠ b → d ≠ a → d ≠ b → d ≠ e → e ≠ a → e ≠ b → f ≠ a → f ≠ b → f ≠ d → f ≠ e →
      ∀ t : Fin 5,
      ((Equiv.swap a b * Equiv.swap b f) * (Equiv.swap a b * Equiv.swap d e) *
        (Equiv.swap a b * Equiv.swap b f)⁻¹ * (Equiv.swap a b * Equiv.swap d e)⁻¹) t =
      (Equiv.swap a f * Equiv.swap f b) t := by decide
  exact Equiv.ext (hdec a b d e f hab hda hdb hde hea heb hfa hfb hfd hfe)

/-- Commutator identity for a 5-cycle `(a b c d e)` with `(a b c)`. -/
private lemma comm_five_cycle (a b c d e : Fin 5) (x : Equiv.Perm (Fin 5))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hde : d ≠ e) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c)
    (hcov : ∀ t : Fin 5, t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e)
    (hxa : x a = b) (hxb : x b = c) (hxc : x c = d) (hxd : x d = e) (hxe : x e = a) :
    let g := Equiv.swap a b * Equiv.swap b c
    g * x * g⁻¹ * x⁻¹ = Equiv.swap a b * Equiv.swap b d := by
  intro g
  have hx_eq : x = (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap c d * Equiv.swap d e) := by
    ext t
    rcases hcov t with rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm,
        Equiv.swap_apply_of_ne_of_ne hac hda.symm,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, hxa]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm,
        Equiv.swap_apply_of_ne_of_ne hbc hdb.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hxb]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hdb hdc, Equiv.swap_apply_of_ne_of_ne hda hdb, hxc]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hec hde.symm, Equiv.swap_apply_of_ne_of_ne heb hec,
        Equiv.swap_apply_of_ne_of_ne hea heb, hxd]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right, hxe]
  rw [hx_eq]
  have hdec : ∀ a b c d e : Fin 5,
      a ≠ b → b ≠ c → a ≠ c → d ≠ e → d ≠ a → d ≠ b → d ≠ c → e ≠ a → e ≠ b → e ≠ c →
      ∀ t : Fin 5,
      let g := Equiv.swap a b * Equiv.swap b c
      let x := (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap c d * Equiv.swap d e)
      (g * x * g⁻¹ * x⁻¹) t = (Equiv.swap a b * Equiv.swap b d) t := by decide
  exact Equiv.ext (hdec a b c d e hab hbc hac hde hda hdb hdc hea heb hec)

/-- `A₅` is a simple group. -/
private lemma isSimpleGroup_A5 : IsSimpleGroup A5 := by
  rw [isSimpleGroup_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨⟨1, ⟨cycle3 0 1 2 (by decide) (by decide), ?_⟩⟩⟩
    intro h
    have h0 : (cycle3 0 1 2 (by decide) (by decide)).1 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
      congrArg (fun g : A5 => g.1 0) h.symm
    revert h0; decide
  · intro N hN
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
        by_contra hall
        apply hbot
        ext y
        simp only [Subgroup.mem_bot]
        exact ⟨fun hy => by_contra fun hy1 => hall ⟨y, hy, hy1⟩, fun hy => hy ▸ N.one_mem⟩
      have hhas3 : ∃ (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c), a ≠ c ∧ cycle3 a b c hab hbc ∈ N := by
        obtain ⟨a, ha⟩ : ∃ a : Fin 5, x.1 a ≠ a := by
          by_contra hall; push Not at hall
          exact hx1 (Subtype.ext (Equiv.ext hall))
        set b := x.1 a with hb_def
        have hxa : x.1 a = b := hb_def.symm
        have hab : a ≠ b := ha.symm
        set c := x.1 b with hc_def
        have hxb : x.1 b = c := hc_def.symm
        have hbc : b ≠ c := fun h => hab (x.1.injective (hxa.trans (h.trans hxb.symm)))
        by_cases hca : c = a
        · have hxb' : x.1 b = a := hxb.trans hca
          obtain ⟨d, hda, hdb, hdx⟩ : ∃ d : Fin 5, d ≠ a ∧ d ≠ b ∧ x.1 d ≠ d := by
            by_contra hall; push Not at hall
            have hx_eq : x.1 = Equiv.swap a b := by
              refine Equiv.ext fun t => ?_
              by_cases hta : t = a
              · subst hta; simp only [Equiv.swap_apply_left]; exact hxa
              · by_cases htb : t = b
                · subst htb; simp only [Equiv.swap_apply_right]; exact hxb'
                · simp only [Equiv.swap_apply_of_ne_of_ne hta htb]; exact hall t hta htb
            have hs : Equiv.Perm.sign x.1 = 1 := x.2
            rw [hx_eq, Equiv.Perm.sign_swap hab] at hs
            exact absurd hs (by decide)
          set e := x.1 d with he_def
          have hxd : x.1 d = e := he_def.symm
          have hde : d ≠ e := hdx.symm
          have hea : e ≠ a := fun h => hdb (x.1.injective (hxd.trans (h.trans hxb'.symm)))
          have heb : e ≠ b := fun h => hda (x.1.injective (hxd.trans (h.trans hxa.symm)))
          obtain ⟨f, hfa, hfb, hfd, hfe, hcov5⟩ := exists_fifth a b d e hab hda hdb hde hea heb
          have hxe : x.1 e = d := by
            rcases hcov5 (x.1 e) with h | h | h | h | h
            · exact absurd (x.1.injective (h.trans hxb'.symm)) heb
            · exact absurd (x.1.injective (h.trans hxa.symm)) hea
            · exact h
            · exact absurd (x.1.injective (h.trans hxd.symm)) hde.symm
            · have hxf : x.1 f = d := by
                rcases hcov5 (x.1 f) with h1 | h1 | h1 | h1 | h1
                · exact absurd (x.1.injective (h1.trans hxb'.symm)) hfb
                · exact absurd (x.1.injective (h1.trans hxa.symm)) hfa
                · exact h1
                · exact absurd (x.1.injective (h1.trans hxd.symm)) hfd
                · exact absurd (x.1.injective (h1.trans h.symm)) hfe
              have hx_eq : x.1 = Equiv.swap a b * (Equiv.swap d e * Equiv.swap e f) := by
                ext t
                rcases hcov5 t with rfl | rfl | rfl | rfl | rfl
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_of_ne_of_ne hea.symm hfa.symm,
                    Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm, Equiv.swap_apply_left, hxa]
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_of_ne_of_ne heb.symm hfb.symm,
                    Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm, Equiv.swap_apply_right, hxb']
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_of_ne_of_ne hde hfd.symm, Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne hea heb, hxd]
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hfd hfe,
                    Equiv.swap_apply_of_ne_of_ne hfa hfb, h]
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hda hdb, hxf]
              have hs : Equiv.Perm.sign x.1 = 1 := x.2
              rw [hx_eq, map_mul, map_mul, Equiv.Perm.sign_swap hab,
                Equiv.Perm.sign_swap hde, Equiv.Perm.sign_swap hfe.symm] at hs
              exact absurd hs (by decide)
          have hxf : x.1 f = f := by
            rcases hcov5 (x.1 f) with h1 | h1 | h1 | h1 | h1
            · exact absurd (x.1.injective (h1.trans hxb'.symm)) hfb
            · exact absurd (x.1.injective (h1.trans hxa.symm)) hfa
            · exact absurd (x.1.injective (h1.trans hxe.symm)) hfe
            · exact absurd (x.1.injective (h1.trans hxd.symm)) hfd
            · exact h1
          let g := cycle3 a b f hab hfb.symm
          have hcomm_mem : g * x * g⁻¹ * x⁻¹ ∈ N :=
            N.mul_mem (hN.conj_mem x hxN g) (N.inv_mem hxN)
          have hcomm_eq : g * x * g⁻¹ * x⁻¹ = cycle3 a f b hfa.symm hfb :=
            Subtype.ext (comm_double_swap a b d e f x.1 hab hda hdb hde hea heb hfa hfb hfd hfe
              hcov5 hxa hxb' hxd hxe hxf)
          exact ⟨a, f, b, hfa.symm, hfb, hab, hcomm_eq ▸ hcomm_mem⟩
        · have hac : a ≠ c := fun h => hca h.symm
          obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec, hcov5⟩ :=
            exists_compl_pair a b c hab hbc hac
          by_cases hxc : x.1 c = a
          · have hxd : x.1 d = d := by
              rcases hcov5 (x.1 d) with h | h | h | h | h
              · exact absurd (x.1.injective (h.trans hxc.symm)) hdc
              · exact absurd (x.1.injective (h.trans hxa.symm)) hda
              · exact absurd (x.1.injective (h.trans hxb.symm)) hdb
              · exact h
              · have hxe : x.1 e = d := by
                  rcases hcov5 (x.1 e) with h1 | h1 | h1 | h1 | h1
                  · exact absurd (x.1.injective (h1.trans hxc.symm)) hec
                  · exact absurd (x.1.injective (h1.trans hxa.symm)) hea
                  · exact absurd (x.1.injective (h1.trans hxb.symm)) heb
                  · exact h1
                  · exact absurd (x.1.injective (h1.trans h.symm)) hde.symm
                have hx_eq : x.1 = (Equiv.swap a b * Equiv.swap b c) * Equiv.swap d e := by
                  ext t
                  rcases hcov5 t with rfl | rfl | rfl | rfl | rfl
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm,
                      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, hxa]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm,
                      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hxb]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm, Equiv.swap_apply_right, hxc]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne heb hec,
                      Equiv.swap_apply_of_ne_of_ne hea heb, h]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdb hdc,
                      Equiv.swap_apply_of_ne_of_ne hda hdb, hxe]
                have hs : Equiv.Perm.sign x.1 = 1 := x.2
                rw [hx_eq, map_mul, map_mul, Equiv.Perm.sign_swap hab,
                  Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hde] at hs
                exact absurd hs (by decide)
            have hxe : x.1 e = e := by
              rcases hcov5 (x.1 e) with h | h | h | h | h
              · exact absurd (x.1.injective (h.trans hxc.symm)) hec
              · exact absurd (x.1.injective (h.trans hxa.symm)) hea
              · exact absurd (x.1.injective (h.trans hxb.symm)) heb
              · exact absurd (x.1.injective (h.trans hxd.symm)) hde.symm
              · exact h
            have hx_eq : x = cycle3 a b c hab hbc := by
              apply Subtype.ext; ext t
              rcases hcov5 t with rfl | rfl | rfl | rfl | rfl
              · simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, hxa]
              · simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hxb]
              · simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_right, hxc]
              · simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne hdb hdc, Equiv.swap_apply_of_ne_of_ne hda hdb, hxd]
              · simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne heb hec, Equiv.swap_apply_of_ne_of_ne hea heb, hxe]
            exact ⟨a, b, c, hab, hbc, hac, hx_eq ▸ hxN⟩
          · have hxcd_or : x.1 c = d ∨ x.1 c = e := by
              rcases hcov5 (x.1 c) with h | h | h | h | h
              · exact absurd h hxc
              · exact absurd (x.1.injective (h.trans hxa.symm)) hac.symm
              · exact absurd (x.1.injective (h.trans hxb.symm)) hbc.symm
              · exact Or.inl h
              · exact Or.inr h
            obtain ⟨d', e', hd'e', hd'a, hd'b, hd'c, he'a, he'b, he'c, hcov5', hxc'⟩ :
                ∃ d' e' : Fin 5, d' ≠ e' ∧ d' ≠ a ∧ d' ≠ b ∧ d' ≠ c ∧
                  e' ≠ a ∧ e' ≠ b ∧ e' ≠ c ∧
                  (∀ t : Fin 5, t = a ∨ t = b ∨ t = c ∨ t = d' ∨ t = e') ∧ x.1 c = d' := by
              rcases hxcd_or with h | h
              · exact ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec, hcov5, h⟩
              · refine ⟨e, d, hde.symm, hea, heb, hec, hda, hdb, hdc, fun t => ?_, h⟩
                rcases hcov5 t with rfl | rfl | rfl | rfl | rfl <;> tauto
            have hxd' : x.1 d' = e' := by
              rcases hcov5' (x.1 d') with h | h | h | h | h
              · have hxe' : x.1 e' = e' := by
                  rcases hcov5' (x.1 e') with h1 | h1 | h1 | h1 | h1
                  · exact absurd (x.1.injective (h1.trans h.symm)) hd'e'.symm
                  · exact absurd (x.1.injective (h1.trans hxa.symm)) he'a
                  · exact absurd (x.1.injective (h1.trans hxb.symm)) he'b
                  · exact absurd (x.1.injective (h1.trans hxc'.symm)) he'c
                  · exact h1
                have hx_eq : x.1 = Equiv.swap a b * Equiv.swap b c * Equiv.swap c d' := by
                  ext t
                  rcases hcov5' t with rfl | rfl | rfl | rfl | rfl
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne hac hd'a.symm,
                      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, hxa]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne hbc hd'b.symm,
                      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hxb]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd'b hd'c,
                      Equiv.swap_apply_of_ne_of_ne hd'a hd'b, hxc']
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right, h]
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne he'c hd'e'.symm,
                      Equiv.swap_apply_of_ne_of_ne he'b he'c,
                      Equiv.swap_apply_of_ne_of_ne he'a he'b, hxe']
                have hs : Equiv.Perm.sign x.1 = 1 := x.2
                rw [hx_eq, map_mul, map_mul, Equiv.Perm.sign_swap hab,
                  Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hd'c.symm] at hs
                exact absurd hs (by decide)
              · exact absurd (x.1.injective (h.trans hxa.symm)) hd'a
              · exact absurd (x.1.injective (h.trans hxb.symm)) hd'b
              · exact absurd (x.1.injective (h.trans hxc'.symm)) hd'c
              · exact h
            have hxe' : x.1 e' = a := by
              rcases hcov5' (x.1 e') with h | h | h | h | h
              · exact h
              · exact absurd (x.1.injective (h.trans hxa.symm)) he'a
              · exact absurd (x.1.injective (h.trans hxb.symm)) he'b
              · exact absurd (x.1.injective (h.trans hxc'.symm)) he'c
              · exact absurd (x.1.injective (h.trans hxd'.symm)) hd'e'.symm
            let g := cycle3 a b c hab hbc
            have hcomm_mem : g * x * g⁻¹ * x⁻¹ ∈ N :=
              N.mul_mem (hN.conj_mem x hxN g) (N.inv_mem hxN)
            have hcomm_eq : g * x * g⁻¹ * x⁻¹ = cycle3 a b d' hab hd'b.symm :=
              Subtype.ext (comm_five_cycle a b c d' e' x.1 hab hbc hac hd'e' hd'a hd'b hd'c
                he'a he'b he'c hcov5' hxa hxb hxc' hxd' hxe')
            exact ⟨a, b, d', hab, hd'b.symm, hd'a.symm, hcomm_eq ▸ hcomm_mem⟩
      obtain ⟨a, b, c, hab, hbc, hac, hcN⟩ := hhas3
      apply eq_top_of_all_cycle3 N
      intro x y z hxy hyz hxz
      obtain ⟨g, hg⟩ := cycle3_conj_in_A5 a b c x y z hab hbc hac hxy hyz hxz
      rw [← hg]
      exact hN.conj_mem _ hcN g

/-- If `H ≤ A₅` has `5 ∣ Nat.card H` and `H ≠ ⊤`, then `H` is conjugate in `A₅` to a
subgroup of the dihedral group `D₅` preserving the undirected 5-cycle `0-1-2-3-4-0`. -/
private lemma subgroup_A5_of_five_dvd (H : Subgroup A5) (h5 : 5 ∣ Nat.card H) (hH : H ≠ ⊤) :
    ∃ g : A5, ∀ h ∈ H,
      (∀ i : Fin 5, (g * h * g⁻¹).1 (i + 1) = (g * h * g⁻¹).1 i + 1) ∨
      (∀ i : Fin 5, (g * h * g⁻¹).1 (i + 1) = (g * h * g⁻¹).1 i - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : Nat.card H * H.index = 60 := by
    rw [Subgroup.card_mul_index H, card_A5]
  have hidx_gt4 : 4 < H.index := by
    by_contra hle
    push Not at hle
    have hpos : 0 < H.index := Subgroup.index_ne_zero_of_finite.bot_lt
    have hidx_ne1 : H.index ≠ 1 := fun h1 => hH (Subgroup.index_eq_one.mp h1)
    let φ : A5 →* Equiv.Perm (A5 ⧸ H) := MulAction.toPermHom A5 (A5 ⧸ H)
    have hker_le : φ.ker ≤ H := toPermHom_quotient_ker_le H
    have hker_bot : φ.ker = ⊥ :=
      (isSimpleGroup_A5.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ)).resolve_right
        (fun ht => hH (top_le_iff.mp (ht ▸ hker_le)))
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hdvd : Nat.card A5 ∣ Nat.card (Equiv.Perm (A5 ⧸ H)) := by
      rw [Nat.card_congr (Equiv.ofInjective φ hinj)]
      exact Subgroup.card_subgroup_dvd_card φ.range
    rw [card_A5, natCard_perm] at hdvd
    change 60 ∣ H.index.factorial at hdvd
    have hle24 : H.index.factorial ≤ 24 := by
      interval_cases H.index <;> decide
    have h60_le : 60 ≤ H.index.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    omega
  have hcardH : Nat.card H = 5 ∨ Nat.card H = 10 := by
    rcases h5 with ⟨k, hk⟩
    rw [hk] at hmul
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have : k = 0 := Nat.eq_zero_of_le_zero h0
      rw [this] at hmul; omega
    have hle2 : k ≤ 2 := by nlinarith
    interval_cases k
    · left; omega
    · right; omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 H))
  have hP_card : Nat.card (P : Subgroup H) = 5 := by
    rw [Sylow.card_eq_multiplicity P]
    rcases hcardH with h5' | h10'
    · rw [h5', factorization_eq_of_dvd (by decide) (by decide) (k := 1) (by decide) (by decide)]; decide
    · rw [h10', factorization_eq_of_dvd (by decide) (by decide) (k := 1) (by decide) (by decide)]; decide
  have hP_idx : (P : Subgroup H).index ∣ 2 := by
    have hm := Subgroup.card_mul_index (P : Subgroup H)
    rw [hP_card] at hm
    rcases hcardH with h5' | h10'
    · rw [h5'] at hm; exact ⟨2, by omega⟩
    · rw [h10'] at hm; exact ⟨1, by omega⟩
  have hn5_eq1 : Nat.card (Sylow 5 H) = 1 := by
    have hdvd : Nat.card (Sylow 5 H) ∣ 2 := dvd_trans (Sylow.card_dvd_index P) hP_idx
    have hmod : Nat.card (Sylow 5 H) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 H
    have hle : Nat.card (Sylow 5 H) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 H) := Nat.card_pos
    rw [Nat.ModEq] at hmod; omega
  have hP_norm : (P : Subgroup H).Normal := by
    have : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact Sylow.normal_of_subsingleton P
  let P' : Subgroup A5 := (P : Subgroup H).map H.subtype
  have hP'_card : Nat.card P' = 5 := by
    have h1 : Nat.card (P : Subgroup H) = Nat.card P' :=
      Nat.card_congr (Subgroup.equivMapOfInjective (P : Subgroup H) H.subtype (Subgroup.subtype_injective H)).toEquiv
    rw [← h1, hP_card]
  have h60_fac5 : (Nat.card A5).factorization 5 = 1 := by
    rw [card_A5]; exact factorization_eq_of_dvd (by decide) (by decide) (k := 1) (by decide) (by decide)
  let P1 : Sylow 5 A5 := Sylow.ofCard P' (by rw [hP'_card, h60_fac5]; decide)
  let c5Perm : Equiv.Perm (Fin 5) := Equiv.addRight (1 : Fin 5)
  have hc5_sign : Equiv.Perm.sign c5Perm = 1 := by
    have hfact : c5Perm = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 2 3 * Equiv.swap 3 4) := by
      refine Equiv.ext fun i => ?_; fin_cases i <;> decide
    rw [hfact, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  let c5 : A5 := ⟨c5Perm, hc5_sign⟩
  have hc5_pow : ∀ n : ℕ, ∀ x : Fin 5, (c5 ^ n).1 x = x + Fin.ofNat 5 n := by
    intro n
    induction n with
    | zero => intro x; exact (add_zero x).symm
    | succ n ih =>
      intro x
      rw [pow_succ', Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      change (x + Fin.ofNat 5 n) + (1 : Fin 5) = x + Fin.ofNat 5 (n + 1)
      rw [add_assoc]
      congr 1
      apply Fin.ext
      change ((n % 5) + 1) % 5 = (n + 1) % 5
      omega
  have hc5_ord : orderOf c5 = 5 := by
    have h5pow : c5 ^ 5 = 1 := by
      apply Subtype.ext; refine Equiv.ext fun i => ?_; rw [hc5_pow 5 i]
      have h50 : Fin.ofNat 5 5 = (0 : Fin 5) := by decide
      rw [h50, add_zero]; rfl
    have h1ne : c5 ≠ 1 := by
      intro h; have h0 := congrArg (fun g : A5 => g.1 0) h
      change (0 : Fin 5) + 1 = 0 at h0; revert h0; decide
    have hdvd : orderOf c5 ∣ 5 := orderOf_dvd_of_pow_eq_one h5pow
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5'
    · exact absurd (orderOf_eq_one_iff.mp h1) h1ne
    · exact h5'
  have hP0_card : Nat.card (Subgroup.zpowers c5) = 5 := by
    rw [Nat.card_zpowers, hc5_ord]
  let P0 : Sylow 5 A5 := Sylow.ofCard (Subgroup.zpowers c5) (by rw [hP0_card, h60_fac5]; decide)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A5 P1 P0
  refine ⟨g, fun h hh => ?_⟩
  have hconj_c5 : (g * h * g⁻¹) * c5 * (g * h * g⁻¹)⁻¹ ∈ (P0 : Subgroup A5) := by
    have hc5_P0 : c5 ∈ (P0 : Subgroup A5) := Subgroup.mem_zpowers c5
    rw [← hg] at hc5_P0
    have hconj_eq : ∀ u : A5, u ∈ ((g • P1 : Sylow 5 A5) : Subgroup A5) ↔ g⁻¹ * u * g ∈ (P1 : Subgroup A5) := by
      intro u
      change u ∈ (P1 : Subgroup A5).map (MulAut.conj g).toMonoidHom ↔ _
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        change g⁻¹ * (g * w * g⁻¹) * g ∈ (P1 : Subgroup A5)
        simpa [mul_assoc] using hw
      · intro hu
        refine ⟨g⁻¹ * u * g, hu, ?_⟩
        change g * (g⁻¹ * u * g) * g⁻¹ = u
        group
    have hc5_in_P1 : g⁻¹ * c5 * g ∈ (P1 : Subgroup A5) := (hconj_eq c5).mp hc5_P0
    rcases hc5_in_P1 with ⟨z, hzP, hzeq⟩
    have hhz : ⟨h, hh⟩ * z * ⟨h, hh⟩⁻¹ ∈ (P : Subgroup H) := hP_norm.conj_mem z hzP ⟨h, hh⟩
    have hmemP1 : H.subtype (⟨h, hh⟩ * z * ⟨h, hh⟩⁻¹) ∈ (P1 : Subgroup A5) :=
      ⟨⟨h, hh⟩ * z * ⟨h, hh⟩⁻¹, hhz, rfl⟩
    have htarget : g⁻¹ * ((g * h * g⁻¹) * c5 * (g * h * g⁻¹)⁻¹) * g =
        H.subtype (⟨h, hh⟩ * z * ⟨h, hh⟩⁻¹) := by
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv] at hzeq ⊢
      have hz' : z.1 = g⁻¹ * c5 * g := hzeq
      rw [hz']; group
    rw [← hg]
    exact (hconj_eq _).mpr (htarget.symm ▸ hmemP1)
  have hmem_zpow : (g * h * g⁻¹) * c5 * (g * h * g⁻¹)⁻¹ ∈ Subgroup.zpowers c5 := hconj_c5
  rw [Subgroup.mem_zpowers_iff] at hmem_zpow
  rcases hmem_zpow with ⟨k, hk⟩
  set τ : A5 := g * h * g⁻¹
  have hpow_mod : c5 ^ k = c5 ^ ((k % 5).toNat) := by
    have hmod : c5 ^ k = c5 ^ (k % (5 : ℤ)) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 5, zpow_add, zpow_mul]
      have h5z : c5 ^ (5 : ℤ) = 1 := by
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
        have h5' : c5 ^ 5 = 1 := by
          apply Subtype.ext; refine Equiv.ext fun i => ?_; rw [hc5_pow 5 i]
          have h50 : Fin.ofNat 5 5 = (0 : Fin 5) := by decide
          rw [h50, add_zero]; rfl
        exact h5'
      rw [h5z, one_zpow, one_mul]
    rw [hmod]
    have hnn : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rw [hpow_mod] at hk
  set m : ℕ := (k % 5).toNat
  have hm_lt : m < 5 := by
    have hlt : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
    have hnn : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
    omega
  have hstep : ∀ i : Fin 5, τ.1 (i + 1) = τ.1 i + Fin.ofNat 5 m := by
    intro i
    have h1 : (τ * c5 * τ⁻¹).1 (τ.1 i) = (c5 ^ m).1 (τ.1 i) :=
      congrArg (fun u : A5 => u.1 (τ.1 i)) hk.symm
    have hlhs : (τ * c5 * τ⁻¹).1 (τ.1 i) = τ.1 (i + 1) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rfl
    rw [hlhs, hc5_pow m (τ.1 i)] at h1
    exact h1
  interval_cases m
  · exfalso
    have h01 := hstep 0
    have h00 : Fin.ofNat 5 0 = (0 : Fin 5) := by decide
    rw [h00, add_zero] at h01
    exact absurd (τ.1.injective h01) (by decide)
  · left; intro i; exact hstep i
  · exfalso
    have hform : ∀ i : Fin 5, τ.1 i = τ.1 0 + 2 * i := by
      have h0 : τ.1 1 = τ.1 0 + 2 := hstep 0
      have h1 : τ.1 2 = τ.1 1 + 2 := hstep 1
      have h2 : τ.1 3 = τ.1 2 + 2 := hstep 2
      have h3 : τ.1 4 = τ.1 3 + 2 := hstep 3
      intro i; fin_cases i
      · simp
      · simpa using h0
      · change τ.1 2 = τ.1 0 + 2 * 2; rw [h1, h0, add_assoc]; rfl
      · change τ.1 3 = τ.1 0 + 2 * 3; rw [h2, h1, h0, add_assoc, add_assoc]; rfl
      · change τ.1 4 = τ.1 0 + 2 * 4; rw [h3, h2, h1, h0, add_assoc, add_assoc, add_assoc]; rfl
    have hsign_bad : ∀ a : Fin 5, ∀ σ : Equiv.Perm (Fin 5), (∀ i, σ i = a + 2 * i) →
        Equiv.Perm.sign σ ≠ 1 := by
      intro a σ hσ
      let p : Equiv.Perm (Fin 5) := Equiv.addLeft a * ⟨fun i => 2 * i, fun i => 3 * i,
        by intro i; fin_cases i <;> decide, by intro i; fin_cases i <;> decide⟩
      have hpeq : σ = p := Equiv.ext fun i => hσ i
      rw [hpeq]; fin_cases a <;> decide
    exact hsign_bad (τ.1 0) τ.1 hform τ.2
  · exfalso
    have hform : ∀ i : Fin 5, τ.1 i = τ.1 0 + 3 * i := by
      have h0 : τ.1 1 = τ.1 0 + 3 := hstep 0
      have h1 : τ.1 2 = τ.1 1 + 3 := hstep 1
      have h2 : τ.1 3 = τ.1 2 + 3 := hstep 2
      have h3 : τ.1 4 = τ.1 3 + 3 := hstep 3
      intro i; fin_cases i
      · simp
      · simpa using h0
      · change τ.1 2 = τ.1 0 + 3 * 2; rw [h1, h0, add_assoc]; rfl
      · change τ.1 3 = τ.1 0 + 3 * 3; rw [h2, h1, h0, add_assoc, add_assoc]; rfl
      · change τ.1 4 = τ.1 0 + 3 * 4; rw [h3, h2, h1, h0, add_assoc, add_assoc, add_assoc]; rfl
    have hsign_bad : ∀ a : Fin 5, ∀ σ : Equiv.Perm (Fin 5), (∀ i, σ i = a + 3 * i) →
        Equiv.Perm.sign σ ≠ 1 := by
      intro a σ hσ
      let p : Equiv.Perm (Fin 5) := Equiv.addLeft a * ⟨fun i => 3 * i, fun i => 2 * i,
        by intro i; fin_cases i <;> decide, by intro i; fin_cases i <;> decide⟩
      have hpeq : σ = p := Equiv.ext fun i => hσ i
      rw [hpeq]; fin_cases a <;> decide
    exact hsign_bad (τ.1 0) τ.1 hform τ.2
  · right
    intro i
    have hi := hstep i
    have h4 : Fin.ofNat 5 4 = -(1 : Fin 5) := by decide
    rw [h4, ← sub_eq_add_neg] at hi
    exact hi

-- ============================================================================
-- Section 2: Every Non-Solvable Group of Order ≤ 100 is Isomorphic to A₅
-- ============================================================================

/-- Fixed-point-free involution on a finite type of size `2m` has sign `(-1)^m`. -/
private lemma sign_involution_of_no_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : ∀ x, σ (σ x) = x) (hnofix : ∀ x, σ x ≠ x) :
    2 ∣ Fintype.card α ∧ Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α / 2) := by
  suffices h : ∀ (n : ℕ) (S : Finset α) (ρ : Equiv.Perm α), S.card = n →
      (∀ x ∈ S, ρ x ∈ S ∧ ρ x ≠ x) → (∀ x, ρ (ρ x) = x) → (∀ x ∉ S, ρ x = x) →
      2 ∣ n ∧ Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (n / 2) by
    exact h (Fintype.card α) Finset.univ σ rfl
      (fun x _ => ⟨Finset.mem_univ _, hnofix x⟩) hinv
      (fun x hx => absurd (Finset.mem_univ x) hx)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S ρ hcard hS hρ_inv hout
    by_cases hempty : S = ∅
    · subst hempty
      have hn0 : n = 0 := by simpa using hcard.symm
      subst hn0
      refine ⟨⟨0, rfl⟩, ?_⟩
      have hρ1 : ρ = 1 := Equiv.ext fun x => hout x (by simp)
      rw [hρ1, map_one]; rfl
    · obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set b := ρ a
      have hbS : b ∈ S := (hS a haS).1
      have hab : a ≠ b := (hS a haS).2.symm
      let τ : Equiv.Perm α := Equiv.swap a b * ρ
      let S' : Finset α := (S.erase a).erase b
      have hcard' : S'.card + 2 = n := by
        have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_in
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
        omega
      have hτ_on : ∀ x ∈ S', τ x = ρ x := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hρxa : ρ x ≠ a := fun h => hxb (by rw [← hρ_inv x, h])
        have hρxb : ρ x ≠ b := fun h => hxa (ρ.injective h)
        simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hρxa hρxb]
      have hτ_S' : ∀ x ∈ S', τ x ∈ S' ∧ τ x ≠ x := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        rw [hτ_on x hx]
        have hρxa : ρ x ≠ a := fun h => hxb (by rw [← hρ_inv x, h])
        have hρxb : ρ x ≠ b := fun h => hxa (ρ.injective h)
        exact ⟨Finset.mem_erase.mpr ⟨hρxb, Finset.mem_erase.mpr ⟨hρxa, (hS x hxS).1⟩⟩,
          (hS x hxS).2⟩
      have hτ_out : ∀ x ∉ S', τ x = x := by
        intro x hx
        simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hxa : x = a
        · subst hxa; exact Equiv.swap_apply_right x b
        · by_cases hxb : x = b
          · rw [hxb, hρ_inv a]; exact Equiv.swap_apply_left a b
          · have hxS : x ∉ S := fun hmem =>
              hx (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hmem⟩⟩)
            rw [hout x hxS, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      have hτ_inv : ∀ x, τ (τ x) = x := by
        intro x
        by_cases hx : x ∈ S'
        · rw [hτ_on (τ x) (hτ_S' x hx).1, hτ_on x hx, hρ_inv x]
        · rw [hτ_out x hx, hτ_out x hx]
      have ⟨h2', hsign'⟩ := ih S'.card (by omega) S' τ rfl hτ_S' hτ_inv hτ_out
      have hsign_ρ : Equiv.Perm.sign ρ = (-1 : ℤˣ) * Equiv.Perm.sign τ := by
        have hmul : Equiv.Perm.sign τ = Equiv.Perm.sign (Equiv.swap a b) * Equiv.Perm.sign ρ :=
          map_mul Equiv.Perm.sign (Equiv.swap a b) ρ
        rw [Equiv.Perm.sign_swap hab] at hmul
        rw [hmul, ← mul_assoc]; simp
      refine ⟨?_, ?_⟩
      · rcases h2' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · rw [hsign_ρ, hsign']
        have hdiv : n / 2 = S'.card / 2 + 1 := by omega
        rw [hdiv, pow_succ, mul_comm]

/-- No finite simple group has order `n > 2` with `n % 4 = 2` (Cayley regular sign homomorphism). -/
private lemma not_simple_of_card_mod_four_eq_two {G : Type} [Group G] [Finite G]
    (hsimp : IsSimpleGroup G) (hgt : 2 < Nat.card G) (hmod : Nat.card G % 4 = 2) : False := by
  have : Fintype G := Fintype.ofFinite G
  classical
  have h2dvd : 2 ∣ Nat.card G := by omega
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 (by simpa [Nat.card_eq_fintype_card] using h2dvd)
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hinv : ∀ x : G, φ g (φ g x) = x := by
    intro x
    change g * (g * x) = x
    rw [← mul_assoc, ← sq, ← hg, pow_orderOf_eq_one, one_mul]
  have hnofix : ∀ x : G, φ g x ≠ x := by
    intro x hx
    change g * x = x at hx
    have hg1 : g = 1 := mul_right_cancel (hx.trans (one_mul x).symm)
    rw [hg1, orderOf_one] at hg
    omega
  have ⟨_, hsign_g⟩ := sign_involution_of_no_fixed (φ g) hinv hnofix
  have hodd : Odd (Fintype.card G / 2) := by
    rw [← Nat.card_eq_fintype_card]
    exact ⟨Nat.card G / 4, by omega⟩
  have hsign_neg : Equiv.Perm.sign (φ g) = -1 := by
    rw [hsign_g]; exact hodd.neg_one_pow
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro ht
    have h1 : ψ g = 1 := MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g)
    change Equiv.Perm.sign (φ g) = 1 at h1
    rw [hsign_neg] at h1
    exact absurd h1 (by decide)
  have hker_bot : ψ.ker = ⊥ :=
    (hsimp.eq_bot_or_eq_top_of_normal ψ.ker (MonoidHom.normal_ker ψ)).resolve_right hker_ne_top
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hinj
  have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  omega

/-- No finite simple group has order `56` (counting 48 elements of order 7 forces a unique Sylow 2). -/
private lemma not_simple_of_card_eq_56 {G : Type} [Group G] [Finite G]
    (hsimp : IsSimpleGroup G) (h56 : Nat.card G = 56) : False := by
  have : Fintype G := Fintype.ofFinite G
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h56_f7 : (56 : ℕ).factorization 7 = 1 :=
    factorization_eq_of_dvd (by decide) (by decide) (k := 1) (by decide) (by decide)
  have h56_f2 : (56 : ℕ).factorization 2 = 3 :=
    factorization_eq_of_dvd (by decide) (by decide) (k := 3) (by decide) (by decide)
  obtain ⟨P7⟩ := (inferInstance : Nonempty (Sylow 7 G))
  have hP7_card : ∀ Q : Sylow 7 G, Nat.card (Q : Subgroup G) = 7 := fun Q => by
    rw [Sylow.card_eq_multiplicity Q, h56, h56_f7]; decide
  have hP2_card : ∀ Q : Sylow 2 G, Nat.card (Q : Subgroup G) = 8 := fun Q => by
    rw [Sylow.card_eq_multiplicity Q, h56, h56_f2]; decide
  have hP7_idx : (P7 : Subgroup G).index = 8 := by
    have hm := Subgroup.card_mul_index (P7 : Subgroup G)
    rw [hP7_card P7, h56] at hm; omega
  have hn7_ne1 : Nat.card (Sylow 7 G) ≠ 1 := by
    intro h1
    have : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hnorm : (P7 : Subgroup G).Normal := Sylow.normal_of_subsingleton P7
    rcases hsimp.eq_bot_or_eq_top_of_normal (P7 : Subgroup G) hnorm with hb | ht
    · have hc := hP7_card P7; rw [hb, Nat.card_eq_fintype_card] at hc; simp at hc
    · have hc := hP7_card P7; rw [ht, Subgroup.card_top, h56] at hc; omega
  have hn7 : Nat.card (Sylow 7 G) = 8 := by
    have hdvd : Nat.card (Sylow 7 G) ∣ 8 := hP7_idx ▸ Sylow.card_dvd_index P7
    have hmod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
    have hle : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    rw [Nat.ModEq] at hmod; omega
  have hdisj : ∀ Q₁ Q₂ : Sylow 7 G, Q₁ ≠ Q₂ →
      Disjoint (Finset.univ.filter (fun x : G => x ∈ (Q₁ : Subgroup G) ∧ x ≠ 1))
               (Finset.univ.filter (fun x : G => x ∈ (Q₂ : Subgroup G) ∧ x ≠ 1)) := by
    intro Q₁ Q₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2.1
    have h2 := (Finset.mem_filter.mp hx2).2.1
    have hxne := (Finset.mem_filter.mp hx1).2.2
    let I : Subgroup G := (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G)
    have hle1 : I ≤ (Q₁ : Subgroup G) := inf_le_left
    have hle2 : I ≤ (Q₂ : Subgroup G) := inf_le_right
    have hdvd : Nat.card I ∣ 7 := by
      have h := Subgroup.card_dvd_of_le hle1; rwa [hP7_card Q₁] at h
    have hgt1 : 1 < Nat.card I := by
      have : Nontrivial I := ⟨⟨⟨x, h1, h2⟩, 1, fun h => hxne (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have hcard7 : Nat.card I = 7 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h | h <;> omega
    have heq1 : I = (Q₁ : Subgroup G) := Subgroup.eq_of_le_of_card_ge hle1 (by rw [hcard7, hP7_card Q₁])
    have heq2 : I = (Q₂ : Subgroup G) := Subgroup.eq_of_le_of_card_ge hle2 (by rw [hcard7, hP7_card Q₂])
    exact hne (Sylow.ext (heq1.symm.trans heq2))
  let S7 : Finset G :=
    Finset.univ.biUnion (fun Q : Sylow 7 G =>
      Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1))
  have hS7_card : S7.card = 48 := by
    rw [Finset.card_biUnion (fun Q₁ _ Q₂ _ hne => hdisj Q₁ Q₂ hne)]
    have hterm : ∀ Q : Sylow 7 G,
        (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)).card = 6 := by
      intro Q
      have hsub : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)) =
          (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).erase 1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Q : Subgroup G).one_mem⟩)]
      have hfull : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).card = 7 := by
        have h := hP7_card Q; rw [Nat.card_eq_fintype_card] at h
        simpa only [Fintype.card_subtype] using h
      rw [hfull]
    rw [Finset.sum_congr rfl (fun Q _ => hterm Q), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hn7]
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hP2_eq : ∀ Q2 : Sylow 2 G,
      (Finset.univ.filter (fun x : G => x ∈ (Q2 : Subgroup G))) = Finset.univ \ S7 := by
    intro Q2
    have hQ2_card : (Finset.univ.filter (fun x : G => x ∈ (Q2 : Subgroup G))).card = 8 := by
      have h := hP2_card Q2; rw [Nat.card_eq_fintype_card] at h
      simpa only [Fintype.card_subtype] using h
    have hsub : Finset.univ.filter (fun x : G => x ∈ (Q2 : Subgroup G)) ⊆ Finset.univ \ S7 := by
      intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hx7 => ?_⟩
      rcases Finset.mem_biUnion.mp hx7 with ⟨Q7, _, hxQ7⟩
      have hx_in_Q2 := (Finset.mem_filter.mp hx).2
      have hx_in_Q7 := (Finset.mem_filter.mp hxQ7).2.1
      have hx_ne1 := (Finset.mem_filter.mp hxQ7).2.2
      have hd2 : orderOf x ∣ 8 := by
        have h := orderOf_dvd_natCard (⟨x, hx_in_Q2⟩ : (Q2 : Subgroup G))
        rw [Subgroup.orderOf_mk, hP2_card Q2] at h; exact h
      have hd7 : orderOf x ∣ 7 := by
        have h := orderOf_dvd_natCard (⟨x, hx_in_Q7⟩ : (Q7 : Subgroup G))
        rw [Subgroup.orderOf_mk, hP7_card Q7] at h; exact h
      have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd2 hd7)
      exact hx_ne1 (orderOf_eq_one_iff.mp h1)
    have hcompl_card : (Finset.univ \ S7).card = 8 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        h56, hS7_card]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have : Subsingleton (Sylow 2 G) := by
    refine ⟨fun Q₁ Q₂ => Sylow.ext (Subgroup.ext fun x => ?_)⟩
    have hx := Finset.ext_iff.mp ((hP2_eq Q₁).trans (hP2_eq Q₂).symm) x
    simpa [Finset.mem_filter] using hx
  have hnorm2 : (P2 : Subgroup G).Normal := Sylow.normal_of_subsingleton P2
  rcases hsimp.eq_bot_or_eq_top_of_normal (P2 : Subgroup G) hnorm2 with hb | ht
  · have hc := hP2_card P2; rw [hb, Nat.card_eq_fintype_card] at hc; simp at hc
  · have hc := hP2_card P2; rw [ht, Subgroup.card_top, h56] at hc; omega

/-- Computably strip all factors of `p` from `n` (for `n ≤ 100`, 7 steps suffice). -/
private def stripPrimeAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, p, n => if p ≤ 1 then n else if p ∣ n then stripPrimeAux fuel p (n / p) else n

private def stripPrime (p n : ℕ) : ℕ := stripPrimeAux 7 p n

private lemma stripPrime_eq_div_ordProj {p n : ℕ} (hp : p.Prime) (hn0 : 0 < n) (hle : n ≤ 100) :
    stripPrime p n = n / p ^ (n.factorization p) := by
  have hpow : ∀ f : ℕ, ∀ m : ℕ, 0 < m → m.factorization p ≤ f →
      stripPrimeAux f p m = m / p ^ (m.factorization p) := by
    intro f
    induction f with
    | zero =>
      intro m _ hle0
      have hz : m.factorization p = 0 := Nat.eq_zero_of_le_zero hle0
      simp only [stripPrimeAux, hz, pow_zero, Nat.div_one]
    | succ f ih =>
      intro m hm hlef
      unfold stripPrimeAux
      have hgt1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      simp only [hgt1, ↓reduceIte]
      by_cases hpd : p ∣ m
      · simp only [hpd, ↓reduceIte]
        have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpd) hp.pos
        have hfac : m.factorization p = (m / p).factorization p + 1 := by
          have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hpd).symm
          conv_lhs => rw [hm_eq]
          rw [Nat.factorization_mul hp.ne_zero (ne_of_gt hm'), Finsupp.add_apply,
            hp.factorization_self, add_comm]
        rw [ih (m / p) hm' (by omega), hfac, pow_succ', Nat.div_div_eq_div_mul]
      · simp only [hpd, ↓reduceIte]
        have hz : m.factorization p = 0 :=
          (Nat.factorization_eq_zero_iff m p).mpr (Or.inr (Or.inl hpd))
        rw [hz, pow_zero, Nat.div_one]
  apply hpow 7 n hn0
  have h2le : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left hp.two_le _
  have hdvd : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn0 (Nat.ordProj_dvd n p)
  by_contra hgt; push Not at hgt
  have h128 : 2 ^ 8 ≤ 2 ^ (n.factorization p) := Nat.pow_le_pow_right (by decide) hgt
  have : 2 ^ 8 = 256 := by decide
  omega

/-- Compute `k! mod m` without big-integer blowup. -/
private def facMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => ((k + 1) * facMod m k) % m

private lemma facMod_eq (m k : ℕ) : facMod m k = Nat.factorial k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [facMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

/-- Fast primality check exact for all `p ≤ 100`. -/
private def isPrimeLe100 (p : ℕ) : Bool :=
  (2 ≤ p) && ([2, 3, 5, 7].all fun d => (p == d) || !(d ∣ p))

private lemma isPrimeLe100_iff {p : ℕ} (hle : p ≤ 100) :
    isPrimeLe100 p = true ↔ Nat.Prime p := by
  unfold isPrimeLe100
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun d hd_ge2 hdl hd => ?_⟩
    set q := (min d (p / d)).minFac
    have hmin_ge2 : 2 ≤ min d (p / d) := by
      have hq2 : 2 ≤ p / d := by
        have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
        nlinarith
      exact le_min hd_ge2 hq2
    have hmin_sq : (min d (p / d)) ^ 2 ≤ p := by
      have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
      rcases le_total d (p / d) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_min : q ∣ min d (p / d) := Nat.minFac_dvd _
    have hq_le_min : q ≤ min d (p / d) := Nat.le_of_dvd (by omega) hq_dvd_min
    have hq_dvd_p : q ∣ p := by
      rcases le_total d (p / d) with h | h
      · rw [min_eq_left h] at hq_dvd_min; exact dvd_trans hq_dvd_min hd
      · rw [min_eq_right h] at hq_dvd_min; exact dvd_trans hq_dvd_min (Nat.div_dvd_of_dvd hd)
    have hq_lt_p : q < p := by
      have hle_d : q ≤ d := le_trans hq_le_min (min_le_left _ _)
      omega
    have hq_le10 : q ≤ 10 := by nlinarith
    have hq_mem : q ∈ ([2, 3, 5, 7] : List ℕ) := by
      have hq2 : 2 ≤ q := hq_prime.two_le
      interval_cases q
      all_goals first | decide | (exfalso; revert hq_prime; decide)
    rcases hall q (by simpa using hq_mem) with hqp | hnd
    · omega
    · exact hnd hq_dvd_p
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hpd : p = d
    · exact Or.inl hpd
    · right
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · rcases hd with rfl | rfl | rfl | rfl <;> omega
      · exact hpd hself.symm

/-- Arithmetic filter on composite simple group orders `n ≤ 100`: only `n = 60` survives. -/
private def sylowFilterBool (n : ℕ) : Bool :=
  (4 ≤ n) &&
  !(isPrimeLe100 n) &&
  !([2, 3, 5, 7].any fun p => [2, 3, 4, 5, 6].any fun k => n == p ^ k) &&
  (n % 4 != 2) &&
  (n != 56) &&
  ((List.range (n + 1)).all fun p =>
    if isPrimeLe100 p && (p ∣ n) then
      let m := stripPrime p n
      (List.range (m + 1)).any fun k =>
        (2 ≤ k) && (k ∣ m) && (k % p == 1) && (facMod (2 * n) k == 0)
    else true)

private lemma sylowFilterBool_only_60 :
    ∀ n : Fin 101, sylowFilterBool n.1 = true → n.1 = 60 := by
  decide

/-- Every non-abelian (i.e., composite-order) finite simple group of order `≤ 100` has order `60`. -/
private lemma simple_card_eq_60_of_le_100 {G : Type} [Group G] [Finite G]
    (hsimp : IsSimpleGroup G) (hle : Nat.card G ≤ 100) (hnotp : ¬ (Nat.card G).Prime) :
    Nat.card G = 60 := by
  have : Fintype G := Fintype.ofFinite G
  classical
  set n := Nat.card G
  have hgt1 : 1 < n := Finite.one_lt_card
  have hge4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    interval_cases n
    · exact hnotp (by decide)
    · exact hnotp (by decide)
  have hnot_ppow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, n ≠ p ^ k := by
    intro p hp k heq
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card heq
    have hcent : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hb | ht
    · rw [hb] at hcent
      exact absurd hcent (not_nontrivial _)
    · have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at heq; omega
      have hpdvd : p ∣ Fintype.card G := by
        rw [← Nat.card_eq_fintype_card]
        refine ⟨p ^ (k - 1), ?_⟩
        change n = _
        rw [heq, ← pow_succ', Nat.sub_add_cancel hk1]
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hpdvd
      let H := Subgroup.zpowers g
      have hH_norm : H.Normal := by
        constructor
        intro x hx y
        have hyc : y ∈ Subgroup.center G := ht ▸ Subgroup.mem_top y
        have hcomm : y * x = x * y := (Subgroup.mem_center_iff.mp hyc x).symm
        rw [hcomm, mul_inv_cancel_right]
        exact hx
      have hH_card : Nat.card H = p := by rw [Nat.card_zpowers, hg]
      rcases hsimp.eq_bot_or_eq_top_of_normal H hH_norm with hHb | hHt
      · rw [hHb, Nat.card_eq_fintype_card] at hH_card; simp at hH_card
        exact absurd hH_card.symm hp.ne_one
      · have htop : Nat.card H = n := by rw [hHt]; exact Subgroup.card_top
        rw [htop] at hH_card; exact hnotp (hH_card ▸ hp)
  have hsylow_ok : ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ k : ℕ, 2 ≤ k ∧ k ∣ (n / p ^ (n.factorization p)) ∧ k % p = 1 ∧ (2 * n) ∣ k.factorial := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    set k := Nat.card (Sylow p G)
    have hP_card : Nat.card (P : Subgroup G) = p ^ (n.factorization p) := Sylow.card_eq_multiplicity P
    have hP_idx : (P : Subgroup G).index = n / p ^ (n.factorization p) := by
      have hm := Subgroup.card_mul_index (P : Subgroup G)
      rw [hP_card] at hm
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt (pow_pos hp.pos _)) hm
    have hk_dvd : k ∣ (n / p ^ (n.factorization p)) := hP_idx ▸ Sylow.card_dvd_index P
    have hk_mod : k % p = 1 := by
      have h := card_sylow_modEq_one p G
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h; exact h
    have hk_ge2 : 2 ≤ k := by
      have hpos : 0 < k := Nat.card_pos
      by_contra hlt; push Not at hlt
      have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hnorm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
      rcases hsimp.eq_bot_or_eq_top_of_normal (P : Subgroup G) hnorm with hb | ht
      · have h1 : Nat.card (P : Subgroup G) = 1 := by rw [hb, Nat.card_eq_fintype_card]; simp
        rw [hP_card] at h1
        have hpos_v : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (by omega) hdvd
        have : 1 < p ^ (n.factorization p) := one_lt_pow₀ hp.one_lt (by omega)
        omega
      · have htop : Nat.card (P : Subgroup G) = n := by rw [ht]; exact Subgroup.card_top
        rw [htop] at hP_card
        exact hnot_ppow p hp (n.factorization p) hP_card
    let φ : G →* Equiv.Perm (Sylow p G) := MulAction.toPermHom G (Sylow p G)
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro ht
      have htrans : ∀ Q : Sylow p G, Q = P := fun Q => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
        have hfix : φ g P = P := by rw [MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g)]; rfl
        exact hg.symm.trans hfix
      have hle1 : k ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => (htrans a).trans (htrans b).symm⟩
      omega
    have hker_bot : φ.ker = ⊥ :=
      (hsimp.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ)).resolve_right hker_ne_top
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hsign_triv : ∀ g : G, Equiv.Perm.sign (φ g) = 1 := by
      let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
      have hker_top : ψ.ker = ⊤ := by
        rcases hsimp.eq_bot_or_eq_top_of_normal ψ.ker (MonoidHom.normal_ker ψ) with hb | ht
        · exfalso
          have hle2 : n ≤ Nat.card ℤˣ :=
            Nat.card_le_card_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).mp hb)
          have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
          omega
        · exact ht
      intro g
      have hg_ker : g ∈ ψ.ker := hker_top ▸ Subgroup.mem_top g
      exact MonoidHom.mem_ker.mp hg_ker
    let A := (Equiv.Perm.sign : Equiv.Perm (Sylow p G) →* ℤˣ).ker
    have hrange_le : φ.range ≤ A := by rintro _ ⟨g, rfl⟩; exact hsign_triv g
    have hsurj_sign : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Sylow p G) →* ℤˣ) := by
      have : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨q1, q2, hqne⟩ := exists_pair_ne (Sylow p G)
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap q1 q2, Equiv.Perm.sign_swap hqne⟩
    have hA_mul : Nat.card A * 2 = k.factorial := by
      have hm := Subgroup.card_mul_index A
      have hq : A.index = Nat.card ℤˣ :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj_sign).toEquiv
      have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      rw [hq, hu, natCard_perm] at hm; exact hm
    have hn_dvd_A : n ∣ Nat.card A := by
      have h1 : n = Nat.card φ.range := Nat.card_congr (Equiv.ofInjective φ hinj)
      rw [h1]; exact Subgroup.card_dvd_of_le hrange_le
    have h2n_dvd : (2 * n) ∣ k.factorial := by
      rw [← hA_mul, mul_comm 2 n]; exact Nat.mul_dvd_mul_right hn_dvd_A 2
    exact ⟨k, hk_ge2, hk_dvd, hk_mod, h2n_dvd⟩
  have hmod4 : n % 4 ≠ 2 := fun hm => not_simple_of_card_mod_four_eq_two hsimp (by omega) hm
  have hne56 : n ≠ 56 := fun h56 => not_simple_of_card_eq_56 hsimp h56
  have hfilt : sylowFilterBool n = true := by
    unfold sylowFilterBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.any_eq_false, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨hge4, ?_⟩, ?_⟩, hmod4⟩, hne56⟩, ?_⟩
    · cases h : isPrimeLe100 n
      · rfl
      · exact absurd ((isPrimeLe100_iff hle).mp h) hnotp
    · intro p hp_mem
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
      intro k _ heq
      have hp_prime : p.Prime := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
        rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
      exact hnot_ppow p hp_prime k heq
    · intro p hp_lt
      split_ifs with hpd
      · have hp_prime : p.Prime := (isPrimeLe100_iff (by omega)).mp hpd.1
        obtain ⟨k, hk2, hkdvd, hkmod, hkfac⟩ := hsylow_ok p hp_prime hpd.2
        have hstrip : stripPrime p n = n / p ^ (n.factorization p) :=
          stripPrime_eq_div_ordProj hp_prime (by omega) hle
        rw [hstrip]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hm_pos : 0 < n / p ^ (n.factorization p) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) (pow_pos hp_prime.pos _)
        refine ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd hm_pos hkdvd), ⟨⟨⟨hk2, hkdvd⟩, hkmod⟩, ?_⟩⟩
        rw [facMod_eq]
        exact Nat.mod_eq_zero_of_dvd hkfac
      · rfl
  exact sylowFilterBool_only_60 ⟨n, Nat.lt_succ_of_le hle⟩ hfilt

/-- Every finite group of order `< 60` is solvable. -/
private lemma isSolvable_of_card_lt_60 :
    ∀ n : ℕ, n < 60 → ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hlt G _ _ hcard
    by_cases hle1 : n ≤ 1
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
    · have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      by_cases hsimp : IsSimpleGroup G
      · have hp : (Nat.card G).Prime := by
          by_contra hnotp
          have h60 := simple_card_eq_60_of_le_100 hsimp (by omega) hnotp
          omega
        have : Fact (Nat.card G).Prime := ⟨hp⟩
        have : IsCyclic G := isCyclic_of_prime_card rfl
        exact Group.isSolvable_of_comm (IsCyclic.commGroup.mul_comm)
      · rw [isSimpleGroup_iff] at hsimp
        push Not at hsimp
        obtain ⟨N, hN_norm, hN_ne_bot, hN_ne_top⟩ := hsimp inferInstance
        have hN_gt1 : 1 < Nat.card N := by
          have : Nontrivial N := by
            by_contra hnt; apply hN_ne_bot; ext x
            simp only [Subgroup.mem_bot]
            exact ⟨fun hx => congrArg Subtype.val ((not_nontrivial_iff_subsingleton.mp hnt).elim ⟨x, hx⟩ 1),
              fun hx => hx ▸ N.one_mem⟩
          exact Finite.one_lt_card
        have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
          have hidx : N.index ≠ 1 := fun h1 => hN_ne_top (Subgroup.index_eq_one.mp h1)
          have hpos : 0 < N.index := Subgroup.index_ne_zero_of_finite.bot_lt
          change 1 < N.index; omega
        have hmul : Nat.card N * Nat.card (G ⧸ N) = n := hcard ▸ Subgroup.card_mul_index N
        have hN_lt : Nat.card N < n := by nlinarith
        have hQ_lt : Nat.card (G ⧸ N) < n := by nlinarith
        have : Group.IsSolvable N := ih (Nat.card N) hN_lt (by omega) N rfl
        have : Group.IsSolvable (G ⧸ N) := ih (Nat.card (G ⧸ N)) hQ_lt (by omega) (G ⧸ N) rfl
        exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by
          intro x hx
          rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
          exact ⟨⟨x, hx⟩, rfl⟩)

/-- Every non-solvable finite group of order `≤ 100` is isomorphic to `A₅`. -/
private lemma iso_A5_of_nonSolvable_le_100 {G : Type} [Group G] [Finite G]
    (hle : Nat.card G ≤ 100) (hns : ¬ Group.IsSolvable G) : Nonempty (G ≃* A5) := by
  have : Fintype G := Fintype.ofFinite G
  classical
  have hge60 : 60 ≤ Nat.card G := by
    by_contra hlt; push Not at hlt
    exact hns (isSolvable_of_card_lt_60 (Nat.card G) hlt G rfl)
  have hsimp : IsSimpleGroup G := by
    rw [isSimpleGroup_iff]
    refine ⟨Finite.one_lt_card_iff_nontrivial.mp (by omega), fun N hN_norm => ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hN_ne_bot, hN_ne_top⟩ := hboth
    have hN_gt1 : 1 < Nat.card N := by
      have : Nontrivial N := by
        by_contra hnt; apply hN_ne_bot; ext x
        simp only [Subgroup.mem_bot]
        exact ⟨fun hx => congrArg Subtype.val ((not_nontrivial_iff_subsingleton.mp hnt).elim ⟨x, hx⟩ 1),
          fun hx => hx ▸ N.one_mem⟩
      exact Finite.one_lt_card
    have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
      have hidx : N.index ≠ 1 := fun h1 => hN_ne_top (Subgroup.index_eq_one.mp h1)
      have hpos : 0 < N.index := Subgroup.index_ne_zero_of_finite.bot_lt
      change 1 < N.index; omega
    have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := Subgroup.card_mul_index N
    have hN_lt60 : Nat.card N < 60 := by nlinarith
    have hQ_lt60 : Nat.card (G ⧸ N) < 60 := by nlinarith
    have : Group.IsSolvable N := isSolvable_of_card_lt_60 _ hN_lt60 N rfl
    have : Group.IsSolvable (G ⧸ N) := isSolvable_of_card_lt_60 _ hQ_lt60 (G ⧸ N) rfl
    exact hns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by
      intro x hx
      rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
      exact ⟨⟨x, hx⟩, rfl⟩))
  have hnotp : ¬ (Nat.card G).Prime := by
    intro hp
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card rfl
    exact hns (Group.isSolvable_of_comm (IsCyclic.commGroup.mul_comm))
  have h60 : Nat.card G = 60 := simple_card_eq_60_of_le_100 hsimp hle hnotp
  have iso_of_hom : ∀ (α : Type) [Finite α], Nat.card α = 5 →
      ∀ (φ : G →* Equiv.Perm α), φ.ker ≠ ⊤ → Nonempty (G ≃* A5) := by
    intro α _ hα5 φ hker_ne_top
    have hker_bot : φ.ker = ⊥ :=
      (hsimp.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ)).resolve_right hker_ne_top
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    obtain ⟨e⟩ : Nonempty (α ≃ Fin 5) :=
      Finite.card_eq.mp (by rw [hα5, Nat.card_eq_fintype_card, Fintype.card_fin])
    let conjHom : Equiv.Perm α →* Equiv.Perm (Fin 5) :=
      { toFun := fun σ => (e.symm.trans σ).trans e
        map_one' := by refine Equiv.ext fun i => ?_; simp
        map_mul' := fun σ τ => by refine Equiv.ext fun i => ?_; simp }
    have hconj_inj : Function.Injective conjHom := by
      intro σ τ h
      refine Equiv.ext fun a => ?_
      have h1 := congrArg (fun p : Equiv.Perm (Fin 5) => e.symm (p (e a))) h
      simpa [conjHom] using h1
    let ψ : G →* Equiv.Perm (Fin 5) := conjHom.comp φ
    have hψ_inj : Function.Injective ψ := hconj_inj.comp hinj
    have hsign1 : ∀ g : G, ψ g ∈ A5 := by
      let sgn : G →* ℤˣ := Equiv.Perm.sign.comp ψ
      have hkt : sgn.ker = ⊤ := by
        rcases hsimp.eq_bot_or_eq_top_of_normal sgn.ker (MonoidHom.normal_ker sgn) with hb | ht
        · exfalso
          have hle2 : Nat.card G ≤ Nat.card ℤˣ :=
            Nat.card_le_card_of_injective sgn ((MonoidHom.ker_eq_bot_iff sgn).mp hb)
          have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
          omega
        · exact ht
      intro g
      have hg_ker : g ∈ sgn.ker := hkt ▸ Subgroup.mem_top g
      exact MonoidHom.mem_ker.mp hg_ker
    let θ : G →* A5 := ψ.codRestrict A5 hsign1
    have hθ_inj : Function.Injective θ := fun x y h => hψ_inj (congrArg Subtype.val h)
    obtain ⟨eGA⟩ : Nonempty (G ≃ A5) := Finite.card_eq.mp (by rw [h60, card_A5])
    have hθ_bij : Function.Bijective θ :=
      ⟨hθ_inj, (Finite.injective_iff_surjective_of_equiv eGA).mp hθ_inj⟩
    exact ⟨MulEquiv.ofBijective θ hθ_bij⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h60_f2 : (60 : ℕ).factorization 2 = 2 :=
    factorization_eq_of_dvd (by decide) (by decide) (k := 2) (by decide) (by decide)
  have h60_f5 : (60 : ℕ).factorization 5 = 1 :=
    factorization_eq_of_dvd (by decide) (by decide) (k := 1) (by decide) (by decide)
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hP2_card : ∀ Q : Sylow 2 G, Nat.card (Q : Subgroup G) = 4 := fun Q => by
    rw [Sylow.card_eq_multiplicity Q, h60, h60_f2]; decide
  have hP2_idx : (P2 : Subgroup G).index = 15 := by
    have hm := Subgroup.card_mul_index (P2 : Subgroup G)
    rw [hP2_card P2, h60] at hm; omega
  have hn2_dvd : Nat.card (Sylow 2 G) ∣ 15 := hP2_idx ▸ Sylow.card_dvd_index P2
  have hn2_ne1 : Nat.card (Sylow 2 G) ≠ 1 := by
    intro h1
    have : Subsingleton (Sylow 2 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    rcases hsimp.eq_bot_or_eq_top_of_normal (P2 : Subgroup G) (Sylow.normal_of_subsingleton P2) with hb | ht
    · have hc := hP2_card P2; rw [hb, Nat.card_eq_fintype_card] at hc; simp at hc
    · have hc := hP2_card P2; rw [ht, Subgroup.card_top, h60] at hc; omega
  have hn2_ne3 : Nat.card (Sylow 2 G) ≠ 3 := by
    intro h3
    let φ : G →* Equiv.Perm (Sylow 2 G) := MulAction.toPermHom G (Sylow 2 G)
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro ht
      have hsub : ∀ Q : Sylow 2 G, Q = P2 := fun Q => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P2 Q
        have hfix : φ g P2 = P2 := by rw [MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g)]; rfl
        exact hg.symm.trans hfix
      have : Nat.card (Sylow 2 G) ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hsub a).trans (hsub b).symm⟩
      omega
    have hker_bot : φ.ker = ⊥ :=
      (hsimp.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ)).resolve_right hker_ne_top
    have hle6 : Nat.card G ≤ Nat.card (Equiv.Perm (Sylow 2 G)) :=
      Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hker_bot)
    rw [natCard_perm, h3] at hle6
    have : Nat.factorial 3 = 6 := by decide
    omega
  have hn2_cases : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    have hle15 : Nat.card (Sylow 2 G) ≤ 15 := Nat.le_of_dvd (by decide) hn2_dvd
    have hpos : 0 < Nat.card (Sylow 2 G) := Nat.card_pos
    set k := Nat.card (Sylow 2 G)
    interval_cases k
    all_goals first | left; rfl | right; rfl | omega
  rcases hn2_cases with hn2_5 | hn2_15
  · let φ : G →* Equiv.Perm (Sylow 2 G) := MulAction.toPermHom G (Sylow 2 G)
    refine iso_of_hom (Sylow 2 G) hn2_5 φ (fun ht => ?_)
    have hsub : ∀ Q : Sylow 2 G, Q = P2 := fun Q => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P2 Q
      have hfix : φ g P2 = P2 := by rw [MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g)]; rfl
      exact hg.symm.trans hfix
    have : Nat.card (Sylow 2 G) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hsub a).trans (hsub b).symm⟩
    omega
  · have hex_inter : ∃ Q₁ Q₂ : Sylow 2 G, Q₁ ≠ Q₂ ∧ ∃ x : G, x ∈ (Q₁ : Subgroup G) ∧
        x ∈ (Q₂ : Subgroup G) ∧ x ≠ 1 := by
      by_contra hdisj_all
      push Not at hdisj_all
      let S2 : Finset G := Finset.univ.biUnion (fun Q : Sylow 2 G =>
        Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1))
      have hS2_card : S2.card = 45 := by
        rw [Finset.card_biUnion]
        · have hterm : ∀ Q : Sylow 2 G,
              (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)).card = 3 := fun Q => by
            have hsub : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)) =
                (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).erase 1 := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
            rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Q : Subgroup G).one_mem⟩)]
            have hfull : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).card = 4 := by
              have h := hP2_card Q; rw [Nat.card_eq_fintype_card] at h
              simpa only [Fintype.card_subtype] using h
            rw [hfull]
          rw [Finset.sum_congr rfl (fun Q _ => hterm Q), Finset.sum_const, smul_eq_mul,
            Finset.card_univ, ← Nat.card_eq_fintype_card, hn2_15]
        · intro Q₁ _ Q₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_filter.mp hx1).2.2
            (hdisj_all Q₁ Q₂ hne x (Finset.mem_filter.mp hx1).2.1 (Finset.mem_filter.mp hx2).2.1)
      obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 G))
      have hP5_card : ∀ Q : Sylow 5 G, Nat.card (Q : Subgroup G) = 5 := fun Q => by
        rw [Sylow.card_eq_multiplicity Q, h60, h60_f5]; decide
      have hP5_idx : (P5 : Subgroup G).index = 12 := by
        have hm := Subgroup.card_mul_index (P5 : Subgroup G)
        rw [hP5_card P5, h60] at hm; omega
      have hn5 : Nat.card (Sylow 5 G) = 6 := by
        have hdvd : Nat.card (Sylow 5 G) ∣ 12 := hP5_idx ▸ Sylow.card_dvd_index P5
        have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
        have hne1 : Nat.card (Sylow 5 G) ≠ 1 := by
          intro h1
          have : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
          rcases hsimp.eq_bot_or_eq_top_of_normal (P5 : Subgroup G) (Sylow.normal_of_subsingleton P5) with hb | ht
          · have hc := hP5_card P5; rw [hb, Nat.card_eq_fintype_card] at hc; simp at hc
          · have hc := hP5_card P5; rw [ht, Subgroup.card_top, h60] at hc; omega
        have hle12 : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
        rw [Nat.ModEq] at hmod
        set k := Nat.card (Sylow 5 G)
        interval_cases k
        all_goals first | rfl | omega
      let S5 : Finset G := Finset.univ.biUnion (fun Q : Sylow 5 G =>
        Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1))
      have hS5_card : S5.card = 24 := by
        rw [Finset.card_biUnion]
        · have hterm : ∀ Q : Sylow 5 G,
              (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)).card = 4 := fun Q => by
            have hsub : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G) ∧ x ≠ 1)) =
                (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).erase 1 := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
            rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Q : Subgroup G).one_mem⟩)]
            have hfull : (Finset.univ.filter (fun x : G => x ∈ (Q : Subgroup G))).card = 5 := by
              have h := hP5_card Q; rw [Nat.card_eq_fintype_card] at h
              simpa only [Fintype.card_subtype] using h
            rw [hfull]
          rw [Finset.sum_congr rfl (fun Q _ => hterm Q), Finset.sum_const, smul_eq_mul,
            Finset.card_univ, ← Nat.card_eq_fintype_card, hn5]
        · intro Q₁ _ Q₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2.1
          have h2 := (Finset.mem_filter.mp hx2).2.1
          have hxne := (Finset.mem_filter.mp hx1).2.2
          let I : Subgroup G := (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G)
          have hdvd : Nat.card I ∣ 5 := by
            have h := Subgroup.card_dvd_of_le (inf_le_left : I ≤ (Q₁ : Subgroup G))
            rwa [hP5_card Q₁] at h
          have hgt1 : 1 < Nat.card I := by
            have : Nontrivial I := ⟨⟨⟨x, h1, h2⟩, 1, fun h => hxne (congrArg Subtype.val h)⟩⟩
            exact Finite.one_lt_card
          have hc5 : Nat.card I = 5 := by
            rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h <;> omega
          have heq1 : I = (Q₁ : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hc5, hP5_card Q₁])
          have heq2 : I = (Q₂ : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hc5, hP5_card Q₂])
          exact hne (Sylow.ext (heq1.symm.trans heq2))
      have hdisj25 : Disjoint S2 S5 := by
        rw [Finset.disjoint_left]
        intro x hx2 hx5
        rcases Finset.mem_biUnion.mp hx2 with ⟨Q2, _, hQ2⟩
        rcases Finset.mem_biUnion.mp hx5 with ⟨Q5, _, hQ5⟩
        have hxne := (Finset.mem_filter.mp hQ2).2.2
        have hd4 : orderOf x ∣ 4 := by
          have h := orderOf_dvd_natCard (⟨x, (Finset.mem_filter.mp hQ2).2.1⟩ : (Q2 : Subgroup G))
          rw [Subgroup.orderOf_mk, hP2_card Q2] at h; exact h
        have hd5 : orderOf x ∣ 5 := by
          have h := orderOf_dvd_natCard (⟨x, (Finset.mem_filter.mp hQ5).2.1⟩ : (Q5 : Subgroup G))
          rw [Subgroup.orderOf_mk, hP5_card Q5] at h; exact h
        have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd4 hd5)
        exact hxne (orderOf_eq_one_iff.mp h1)
      have hcard_union : (S2 ∪ S5).card ≤ 60 := by
        have hle' := Finset.card_le_univ (S2 ∪ S5)
        rw [← Nat.card_eq_fintype_card, h60] at hle'; exact hle'
      rw [Finset.card_union_of_disjoint hdisj25, hS2_card, hS5_card] at hcard_union
      omega
    obtain ⟨Q₁, Q₂, hQne, x, hx1, hx2, hxne1⟩ := hex_inter
    let C : Subgroup G := Subgroup.centralizer {x}
    have hcomm_card4 : ∀ (H : Subgroup G), Nat.card H = 4 → ∀ a b : G, a ∈ H → b ∈ H → a * b = b * a := by
      intro H hH4 a b ha hb
      by_cases hex4 : ∃ g : H, orderOf g = 4
      · obtain ⟨g, hg4⟩ := hex4
        have htop : Subgroup.zpowers g = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg4, hH4])
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨a, ha⟩ : H))
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨b, hb⟩ : H))
        have hmul : (⟨a, ha⟩ : H) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := by
          rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
        exact congrArg Subtype.val hmul
      · push Not at hex4
        have hsq : ∀ u : G, u ∈ H → u * u = 1 := by
          intro u hu
          have hdvd : orderOf (⟨u, hu⟩ : H) ∣ 4 := by rw [← hH4]; exact orderOf_dvd_natCard _
          have hne4 : orderOf (⟨u, hu⟩ : H) ≠ 4 := hex4 ⟨u, hu⟩
          have hle4 : orderOf (⟨u, hu⟩ : H) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
          have hpos : 0 < orderOf (⟨u, hu⟩ : H) := orderOf_pos _
          have hpow2 : (⟨u, hu⟩ : H) ^ 2 = 1 := by
            have h12 : orderOf (⟨u, hu⟩ : H) = 1 ∨ orderOf (⟨u, hu⟩ : H) = 2 := by
              set k := orderOf (⟨u, hu⟩ : H)
              interval_cases k
              · left; rfl
              · right; rfl
              · exfalso; revert hdvd; decide
              · exact absurd rfl hne4
            rcases h12 with h1 | h2
            · rw [orderOf_eq_one_iff.mp h1, one_pow]
            · rw [← h2]; exact pow_orderOf_eq_one _
          have hval := congrArg Subtype.val hpow2
          simpa [sq] using hval
        have h1 := hsq a ha
        have h2 := hsq b hb
        calc a * b = (b * b) * (a * b) * (a * a) := by rw [h1, h2, one_mul, mul_one]
          _ = b * ((b * a) * (b * a)) * a := by group
          _ = b * 1 * a := by rw [hsq (b * a) (H.mul_mem hb ha)]
          _ = b * a := by rw [mul_one]
    have hQ1_le : (Q₁ : Subgroup G) ≤ C := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact hcomm_card4 (Q₁ : Subgroup G) (hP2_card Q₁) z y hx1 hy
    have hQ2_le : (Q₂ : Subgroup G) ≤ C := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact hcomm_card4 (Q₂ : Subgroup G) (hP2_card Q₂) z y hx2 hy
    have hC_gt4 : 4 < Nat.card C := by
      by_contra hle4; push Not at hle4
      have heq1 : (Q₁ : Subgroup G) = C := Subgroup.eq_of_le_of_card_ge hQ1_le (by rw [hP2_card Q₁]; omega)
      have heq2 : (Q₂ : Subgroup G) = C := Subgroup.eq_of_le_of_card_ge hQ2_le (by rw [hP2_card Q₂]; omega)
      exact hQne (Sylow.ext (heq1.trans heq2.symm))
    have hC_ne_top : C ≠ ⊤ := by
      intro ht
      have hxc : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hgC : g ∈ C := ht ▸ Subgroup.mem_top g
        exact (Subgroup.mem_centralizer_iff.mp hgC x (Set.mem_singleton x)).symm
      rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hb | hct
      · rw [hb, Subgroup.mem_bot] at hxc; exact hxne1 hxc
      · exact hns (Group.isSolvable_of_comm fun a b =>
          (Subgroup.mem_center_iff.mp (hct ▸ Subgroup.mem_top a) b).symm)
    have h4_dvd_C : 4 ∣ Nat.card C := by
      rw [← hP2_card Q₁]; exact Subgroup.card_dvd_of_le hQ1_le
    have hC_lt60 : Nat.card C < 60 := by
      have hdvd : Nat.card C ∣ 60 := by rw [← h60]; exact Subgroup.card_subgroup_dvd_card C
      have hle' : Nat.card C ≤ 60 := Nat.le_of_dvd (by decide) hdvd
      by_contra hge; push Not at hge
      exact hC_ne_top (Subgroup.eq_top_of_card_eq C (by rw [h60]; omega))
    have hC_idx : C.index = 5 ∨ C.index = 3 := by
      have hm := Subgroup.card_mul_index C
      rw [h60] at hm
      rcases h4_dvd_C with ⟨m, hm4⟩
      rw [hm4] at hm hC_gt4 hC_lt60
      have hm_lo : 2 ≤ m := by omega
      have hm_hi : m ≤ 14 := by omega
      have hidx_pos : 0 < C.index := Subgroup.index_ne_zero_of_finite.bot_lt
      interval_cases m <;> omega
    have hC_idx5 : C.index = 5 := by
      rcases hC_idx with h5 | h3
      · exact h5
      · exfalso
        let φ : G →* Equiv.Perm (G ⧸ C) := MulAction.toPermHom G (G ⧸ C)
        have hker_le : φ.ker ≤ C := toPermHom_quotient_ker_le C
        have hker_bot : φ.ker = ⊥ :=
          (hsimp.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ)).resolve_right
            (fun ht => hC_ne_top (top_le_iff.mp (ht ▸ hker_le)))
        have hle6 : Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ C)) :=
          Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hker_bot)
        rw [natCard_perm] at hle6
        change Nat.card G ≤ C.index.factorial at hle6
        rw [h60, h3] at hle6
        have : Nat.factorial 3 = 6 := by decide
        omega
    let φ : G →* Equiv.Perm (G ⧸ C) := MulAction.toPermHom G (G ⧸ C)
    exact iso_of_hom (G ⧸ C) hC_idx5 φ (fun ht => hC_ne_top (top_le_iff.mp (ht ▸ toPermHom_quotient_ker_le C)))

-- ============================================================================
-- Section 3: Irreducibility of f(X) = X⁵ + 20X + 16 and Bring–Jerrard Resolvent
-- ============================================================================

open Polynomial

private noncomputable def fZ : ℤ[X] := X ^ 5 + C 20 * X + C 16

private noncomputable def fQ : ℚ[X] := fZ.map (Int.castRingHom ℚ)

private lemma fZ_monic : fZ.Monic := by
  unfold fZ
  have h1 : (X ^ 5 : ℤ[X]).Monic := monic_X_pow 5
  have hlt : (C (20 : ℤ) * X + C 16).degree < (X ^ 5 : ℤ[X]).degree := by
    rw [degree_X_pow]
    have h2 : (C (20 : ℤ) * X).degree ≤ 1 := by
      calc (C (20 : ℤ) * X).degree ≤ (C (20 : ℤ)).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
        _ = 1 := by norm_num
    have h3 : (C (16 : ℤ)).degree ≤ 0 := degree_C_le
    calc (C (20 : ℤ) * X + C 16).degree
        ≤ max (C (20 : ℤ) * X).degree (C (16 : ℤ)).degree := degree_add_le _ _
      _ ≤ max 1 0 := max_le_max h2 h3
      _ < (5 : WithBot ℕ) := by decide
  rw [add_assoc]
  exact h1.add_of_left hlt

private lemma fZ_natDegree : fZ.natDegree = 5 := by
  unfold fZ
  rw [add_assoc]
  have hlt : (C (20 : ℤ) * X + C 16).natDegree < (X ^ 5 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    have h2 : (C (20 : ℤ) * X).natDegree ≤ 1 := by
      calc (C (20 : ℤ) * X).natDegree ≤ (C (20 : ℤ)).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by rw [natDegree_C, natDegree_X]
        _ = 1 := rfl
    have h3 : (C (16 : ℤ)).natDegree ≤ 0 := by rw [natDegree_C]
    calc (C (20 : ℤ) * X + C 16).natDegree
        ≤ max (C (20 : ℤ) * X).natDegree (C (16 : ℤ)).natDegree := natDegree_add_le _ _
      _ ≤ 1 := max_le h2 (by omega)
      _ < 5 := by decide
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma fQ_monic : fQ.Monic := fZ_monic.map _

private lemma fQ_natDegree : fQ.natDegree = 5 := by
  unfold fQ
  rw [fZ_monic.natDegree_map, fZ_natDegree]

private lemma fQ_eq : fQ = X ^ 5 + C (20 : ℚ) * X + C 16 := by
  unfold fQ fZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C]
  norm_num

/-- `X⁵ + 2X + 1` has no linear or quadratic factor over `ZMod 3`, so `fZ` is irreducible. -/
private lemma fZ_irreducible : Irreducible fZ := by
  have hsq1 : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by decide
  have hf3_eq : fZ.map (Int.castRingHom (ZMod 3)) = X ^ 5 + C (2 : ZMod 3) * X + C 1 := by
    unfold fZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C]
    have h20 : (Int.castRingHom (ZMod 3)) 20 = 2 := by decide
    have h16 : (Int.castRingHom (ZMod 3)) 16 = 1 := by decide
    rw [h20, h16]
  have hno_root3 : ∀ x : ZMod 3, (fZ.map (Int.castRingHom (ZMod 3))).eval x ≠ 0 := by
    intro x
    rw [hf3_eq]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    fin_cases x <;> decide
  have hno_deg2 : ∀ a b : ZMod 3,
      ¬ (X ^ 2 + C b * X + C a) ∣ (fZ.map (Int.castRingHom (ZMod 3))) := by
    intro a b hdvd
    rw [hf3_eq] at hdvd
    let g : (ZMod 3)[X] := X ^ 2 + C b * X + C a
    let q : (ZMod 3)[X] := X ^ 3 - C b * X ^ 2 + C (b ^ 2 - a) * X + C (2 * a * b - b ^ 3)
    let r1 : ZMod 3 := a ^ 2 - 3 * a * b ^ 2 + b ^ 4 + 2
    let r0 : ZMod 3 := a * b ^ 3 - 2 * a ^ 2 * b + 1
    let rem : (ZMod 3)[X] := C r1 * X + C r0
    have hdiv_id : X ^ 5 + C (2 : ZMod 3) * X + C 1 = q * g + rem := by
      simp only [q, g, rem, r1, r0, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hdvd_rem : g ∣ rem := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k - q, ?_⟩
      linear_combination hk - hdiv_id
    have hrem0 : rem = 0 := by
      by_contra hne
      have hg_monic : g.Monic := by
        change (X ^ 2 + C b * X + C a).Monic
        rw [add_assoc]
        refine (monic_X_pow 2).add_of_left ?_
        rw [degree_X_pow]
        have hc1 : (C b * X).degree ≤ 1 :=
          le_trans (degree_mul_le _ _) (by rw [degree_X]; exact add_le_add degree_C_le le_rfl)
        have hc0 : (C a).degree ≤ 0 := degree_C_le
        exact lt_of_le_of_lt (degree_add_le _ _) (lt_of_le_of_lt (max_le_max hc1 hc0) (by decide))
      have hg_deg : g.natDegree = 2 := by
        have h1 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := natDegree_X_pow 2
        have hlt : (C b * X + C a).natDegree < (X ^ 2 : (ZMod 3)[X]).natDegree := by
          rw [h1]
          have hc1 : (C b * X).natDegree ≤ 1 :=
            le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
          have hc2 : (C a).natDegree ≤ 0 := by rw [natDegree_C]
          exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
        change (X ^ 2 + C b * X + C a).natDegree = 2
        rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, h1]
      have hrem_deg : rem.natDegree ≤ 1 := by
        have hc1 : (C r1 * X).natDegree ≤ 1 :=
          le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
        have hc2 : (C r0).natDegree ≤ 0 := by rw [natDegree_C]
        exact le_trans (natDegree_add_le _ _) (by omega)
      rcases hdvd_rem with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun hk0 => hne (by rw [hk, hk0, mul_zero])
      have hdeg_eq : rem.natDegree = g.natDegree + k.natDegree := by
        rw [hk, hg_monic.natDegree_mul' hk_ne]
      omega
    have hr0 : r0 = 0 := by
      have := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) hrem0
      simpa [rem] using this
    have hr1 : r1 = 0 := by
      have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) hrem0
      simpa [rem] using this
    have hbad : ∀ x y : ZMod 3,
        ¬ (x ^ 2 - 3 * x * y ^ 2 + y ^ 4 + 2 = 0 ∧ x * y ^ 3 - 2 * x ^ 2 * y + 1 = 0) := by
      decide
    exact hbad a b ⟨hr1, hr0⟩
  -- Deduce Irreducible fZ from absence of degree 1 or 2 factors mod 3.
  have hunit_of_deg0 : ∀ p : ℤ[X], p ∣ fZ → p.natDegree = 0 → IsUnit p := by
    intro p ⟨q, hq⟩ hp0
    have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp0
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hq
      rw [fZ_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at h1
      exact h1.symm
    have hpu : IsUnit p.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlc⟩
    have hpu0 : IsUnit (p.coeff 0) := by rwa [hp_eq, Polynomial.leadingCoeff_C] at hpu
    rw [hp_eq]
    exact hpu0.map C
  constructor
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [fZ_natDegree] at hd; omega
  · intro p q hpq
    by_cases hp0 : p.natDegree = 0
    · exact Or.inl (hunit_of_deg0 p ⟨q, hpq⟩ hp0)
    · by_cases hq0 : q.natDegree = 0
      · exact Or.inr (hunit_of_deg0 q ⟨p, by rw [mul_comm, hpq]⟩ hq0)
      · exfalso
        have hp_ne : p ≠ 0 := fun h => by rw [h, zero_mul] at hpq; exact fZ_monic.ne_zero hpq
        have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hpq; exact fZ_monic.ne_zero hpq
        have hdeg : p.natDegree + q.natDegree = 5 := by
          rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hpq, fZ_natDegree]
        -- Pick the factor r ∈ {p, q} with natDegree ∈ {1, 2}.
        have hex_small : ∃ r : ℤ[X], r ∣ fZ ∧ (r.natDegree = 1 ∨ r.natDegree = 2) := by
          by_cases hle2 : p.natDegree ≤ 2
          · exact ⟨p, ⟨q, hpq⟩, by omega⟩
          · exact ⟨q, ⟨p, by rw [mul_comm, hpq]⟩, by omega⟩
        obtain ⟨r, ⟨s, hrs⟩, hr_deg⟩ := hex_small
        -- Leading coeff of r is ±1, so its image mod 3 has the same degree 1 or 2!
        have hlc_mul : r.leadingCoeff * s.leadingCoeff = 1 := by
          have h1 := congrArg Polynomial.leadingCoeff hrs
          rw [fZ_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at h1
          exact h1.symm
        have hrlc_ne : (Int.castRingHom (ZMod 3)) r.leadingCoeff ≠ 0 := by
          intro hz
          have h1 := congrArg (Int.castRingHom (ZMod 3)) hlc_mul
          rw [map_mul, map_one, hz, zero_mul] at h1
          exact zero_ne_one h1
        let r3 : (ZMod 3)[X] := r.map (Int.castRingHom (ZMod 3))
        have hr3_dvd : r3 ∣ fZ.map (Int.castRingHom (ZMod 3)) :=
          ⟨s.map (Int.castRingHom (ZMod 3)), by rw [← Polynomial.map_mul, ← hrs]⟩
        have hr3_deg : r3.natDegree = r.natDegree := by
          apply le_antisymm Polynomial.natDegree_map_le
          apply Polynomial.le_natDegree_of_ne_zero
          rw [Polynomial.coeff_map]
          exact hrlc_ne
        have hr3_lc : r3.leadingCoeff ≠ 0 := by
          rw [Polynomial.leadingCoeff, hr3_deg, Polynomial.coeff_map]; exact hrlc_ne
        rcases hr_deg with h1 | h2
        · rw [h1] at hr3_deg
          have hform : r3 = C (r3.coeff 1) * X + C (r3.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hc1 : r3.coeff 1 ≠ 0 := by rwa [← hr3_deg]
          let root3 : ZMod 3 := -(r3.coeff 0) * r3.coeff 1
          have heval0 : r3.eval root3 = 0 := by
            rw [hform]
            simp only [eval_add, eval_mul, eval_C, eval_X, root3]
            have hinv : r3.coeff 1 * r3.coeff 1 = 1 := hsq1 _ hc1
            linear_combination -(r3.coeff 0) * hinv
          rcases hr3_dvd with ⟨t, ht⟩
          have hf0 : (fZ.map (Int.castRingHom (ZMod 3))).eval root3 = 0 := by
            rw [ht, eval_mul, heval0, zero_mul]
          exact hno_root3 root3 hf0
        · rw [h2] at hr3_deg
          let invc : ZMod 3 := r3.leadingCoeff
          let g3 : (ZMod 3)[X] := C invc * r3
          have hinv_sq : invc * r3.leadingCoeff = 1 := hsq1 _ hr3_lc
          have hg3_dvd : g3 ∣ fZ.map (Int.castRingHom (ZMod 3)) := by
            rcases hr3_dvd with ⟨t, ht⟩
            refine ⟨C r3.leadingCoeff * t, ?_⟩
            calc fZ.map (Int.castRingHom (ZMod 3)) = r3 * t := ht
              _ = C (invc * r3.leadingCoeff) * (r3 * t) := by
                rw [hinv_sq, map_one, one_mul]
              _ = (C invc * r3) * (C r3.leadingCoeff * t) := by
                rw [map_mul]; ring
          have hg3_eq : g3 = X ^ 2 + C (g3.coeff 1) * X + C (g3.coeff 0) := by
            ext n
            rcases lt_or_ge n 3 with hlt | hge
            · interval_cases n
              · simp [coeff_add, coeff_C]
              · simp [coeff_add, coeff_C]
              · simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, coeff_X,
                  coeff_C, show (2 : ℕ) ≠ 0 by decide, add_zero]
                change (C invc * r3).coeff 2 = 1 + g3.coeff 1 * 0
                rw [mul_zero, add_zero, coeff_C_mul, ← hr3_deg, ← Polynomial.leadingCoeff]
                exact hinv_sq
            · have h1' : g3.coeff n = 0 := by
                change (C invc * r3).coeff n = 0
                rw [coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
              have h2' : (X ^ 2 + C (g3.coeff 1) * X + C (g3.coeff 0)).coeff n = 0 := by
                simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
                have hn0 : n ≠ 0 := by omega
                have hn1 : n ≠ 1 := by omega
                have hn2 : n ≠ 2 := by omega
                simp [hn0, hn1.symm, hn2]
              rw [h1', h2']
          rw [hg3_eq] at hg3_dvd
          exact hno_deg2 (g3.coeff 0) (g3.coeff 1) hg3_dvd

private lemma fQ_irreducible : Irreducible fQ :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive).mp
    fZ_irreducible

private lemma fQ_separable : fQ.Separable := fQ_irreducible.separable

/-- Vandermonde alternating product of 5 elements `x : Fin 5 → R`. -/
private def vander5 {R : Type*} [CommRing R] (x : Fin 5 → R) : R :=
  (x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) * (x 0 - x 4) *
  (x 1 - x 2) * (x 1 - x 3) * (x 1 - x 4) *
  (x 2 - x 3) * (x 2 - x 4) * (x 3 - x 4)

private lemma vander5_swap_01 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    vander5 (x ∘ Equiv.swap (0 : Fin 5) 1) = -vander5 x := by
  unfold vander5
  have h0 : Equiv.swap (0 : Fin 5) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 5) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 5) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 5) 1 3 = 3 := by decide
  have h4 : Equiv.swap (0 : Fin 5) 1 4 = 4 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, h4]
  have hneg : x 1 - x 0 = -(x 0 - x 1) := by ring
  rw [hneg]
  set d01 := x 0 - x 1; set d02 := x 0 - x 2; set d03 := x 0 - x 3; set d04 := x 0 - x 4
  set d12 := x 1 - x 2; set d13 := x 1 - x 3; set d14 := x 1 - x 4
  set d23 := x 2 - x 3; set d24 := x 2 - x 4; set d34 := x 3 - x 4
  ring

private lemma vander5_swap_12 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    vander5 (x ∘ Equiv.swap (1 : Fin 5) 2) = -vander5 x := by
  unfold vander5
  have h0 : Equiv.swap (1 : Fin 5) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 5) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 5) 2 2 = 1 := by decide
  have h3 : Equiv.swap (1 : Fin 5) 2 3 = 3 := by decide
  have h4 : Equiv.swap (1 : Fin 5) 2 4 = 4 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, h4]
  have hneg : x 2 - x 1 = -(x 1 - x 2) := by ring
  rw [hneg]
  set d01 := x 0 - x 1; set d02 := x 0 - x 2; set d03 := x 0 - x 3; set d04 := x 0 - x 4
  set d12 := x 1 - x 2; set d13 := x 1 - x 3; set d14 := x 1 - x 4
  set d23 := x 2 - x 3; set d24 := x 2 - x 4; set d34 := x 3 - x 4
  ring

private lemma vander5_swap_23 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    vander5 (x ∘ Equiv.swap (2 : Fin 5) 3) = -vander5 x := by
  unfold vander5
  have h0 : Equiv.swap (2 : Fin 5) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 5) 3 1 = 1 := by decide
  have h2 : Equiv.swap (2 : Fin 5) 3 2 = 3 := by decide
  have h3 : Equiv.swap (2 : Fin 5) 3 3 = 2 := by decide
  have h4 : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, h4]
  have hneg : x 3 - x 2 = -(x 2 - x 3) := by ring
  rw [hneg]
  set d01 := x 0 - x 1; set d02 := x 0 - x 2; set d03 := x 0 - x 3; set d04 := x 0 - x 4
  set d12 := x 1 - x 2; set d13 := x 1 - x 3; set d14 := x 1 - x 4
  set d23 := x 2 - x 3; set d24 := x 2 - x 4; set d34 := x 3 - x 4
  ring

private lemma vander5_swap_34 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    vander5 (x ∘ Equiv.swap (3 : Fin 5) 4) = -vander5 x := by
  unfold vander5
  have h0 : Equiv.swap (3 : Fin 5) 4 0 = 0 := by decide
  have h1 : Equiv.swap (3 : Fin 5) 4 1 = 1 := by decide
  have h2 : Equiv.swap (3 : Fin 5) 4 2 = 2 := by decide
  have h3 : Equiv.swap (3 : Fin 5) 4 3 = 4 := by decide
  have h4 : Equiv.swap (3 : Fin 5) 4 4 = 3 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, h4]
  have hneg : x 4 - x 3 = -(x 3 - x 4) := by ring
  rw [hneg]
  set d01 := x 0 - x 1; set d02 := x 0 - x 2; set d03 := x 0 - x 3; set d04 := x 0 - x 4
  set d12 := x 1 - x 2; set d13 := x 1 - x 3; set d14 := x 1 - x 4
  set d23 := x 2 - x 3; set d24 := x 2 - x 4; set d34 := x 3 - x 4
  ring

private lemma vander5_swap_neg {R : Type*} [CommRing R] (x : Fin 5 → R)
    (a b : Fin 5) (hab : a ≠ b) :
    vander5 (x ∘ Equiv.swap a b) = -vander5 x := by
  have hconj : ∀ (p q : Equiv.Perm (Fin 5)),
      (∀ y : Fin 5 → R, vander5 (y ∘ p) = -vander5 y) →
      (∀ y : Fin 5 → R, vander5 (y ∘ q) = -vander5 y) →
      ∀ y : Fin 5 → R, vander5 (y ∘ (p * q * p : Equiv.Perm (Fin 5))) = -vander5 y := by
    intro p q hp hq y
    have hcomp : y ∘ ⇑(p * q * p : Equiv.Perm (Fin 5)) = ((y ∘ p) ∘ q) ∘ p := rfl
    rw [hcomp, hp, hq, hp]; ring
  have h02 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (0 : Fin 5) 2) = -vander5 y := by
    have heq : Equiv.swap (0 : Fin 5) 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_01 vander5_swap_12
  have h13 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (1 : Fin 5) 3) = -vander5 y := by
    have heq : Equiv.swap (1 : Fin 5) 3 =
        Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_12 vander5_swap_23
  have h24 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (2 : Fin 5) 4) = -vander5 y := by
    have heq : Equiv.swap (2 : Fin 5) 4 =
        Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 2 3 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_23 vander5_swap_34
  have h03 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (0 : Fin 5) 3) = -vander5 y := by
    have heq : Equiv.swap (0 : Fin 5) 3 =
        Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 0 1 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_01 h13
  have h14 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (1 : Fin 5) 4) = -vander5 y := by
    have heq : Equiv.swap (1 : Fin 5) 4 =
        Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 1 2 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_12 h24
  have h04 : ∀ y : Fin 5 → R, vander5 (y ∘ Equiv.swap (0 : Fin 5) 4) = -vander5 y := by
    have heq : Equiv.swap (0 : Fin 5) 4 =
        Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 0 1 :=
      Equiv.ext fun i => by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [heq]; exact hconj _ _ vander5_swap_01 h14
  have hlt : ∀ u v : Fin 5, u < v → vander5 (x ∘ Equiv.swap u v) = -vander5 x := by
    intro u v huv
    match u, v with
    | 0, 1 => exact vander5_swap_01 x
    | 0, 2 => exact h02 x
    | 0, 3 => exact h03 x
    | 0, 4 => exact h04 x
    | 1, 2 => exact vander5_swap_12 x
    | 1, 3 => exact h13 x
    | 1, 4 => exact h14 x
    | 2, 3 => exact vander5_swap_23 x
    | 2, 4 => exact h24 x
    | 3, 4 => exact vander5_swap_34 x
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => exfalso; revert huv; decide
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt a b h
  · rw [Equiv.swap_comm]; exact hlt b a h

private lemma vander5_comp_perm {R : Type*} [CommRing R] (x : Fin 5 → R)
    (σ : Equiv.Perm (Fin 5)) :
    vander5 (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) * vander5 x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one =>
    simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    rfl
  | swap_mul f a b hab ih =>
    have hcomp : x ∘ ⇑(Equiv.swap a b * f : Equiv.Perm (Fin 5)) = (x ∘ Equiv.swap a b) ∘ f := rfl
    rw [hcomp, ih (x ∘ Equiv.swap a b), vander5_swap_neg x a b hab, map_mul,
      Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    ring

/-- The 5×5 circulant determinant product identity over any commutative ring with `w⁴+w³+w²+w+1 = 0`. -/
private lemma circulant_prod_five {R : Type*} [CommRing R] (w x1 x2 x3 x4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (x1 + x2 + x3 + x4) *
    (x1 * w ^ 4 + x2 * w ^ 3 + x3 * w ^ 2 + x4 * w) *
    (x1 * w ^ 3 + x2 * w + x3 * w ^ 4 + x4 * w ^ 2) *
    (x1 * w ^ 2 + x2 * w ^ 4 + x3 * w + x4 * w ^ 3) *
    (x1 * w + x2 * w ^ 2 + x3 * w ^ 3 + x4 * w ^ 4) =
    x1 ^ 5 - 5 * x1 ^ 3 * x3 * x4 + 5 * x1 ^ 2 * x2 ^ 2 * x4 + 5 * x1 ^ 2 * x2 * x3 ^ 2 -
    5 * x1 * x2 ^ 3 * x3 - 5 * x1 * x2 * x4 ^ 3 + 5 * x1 * x3 ^ 2 * x4 ^ 2 + x2 ^ 5 +
    5 * x2 ^ 2 * x3 * x4 ^ 2 - 5 * x2 * x3 ^ 3 * x4 + x3 ^ 5 + x4 ^ 5 := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  let c0 := x1 + x2 + x3 + x4
  let c1 := x1 * w ^ 4 + x2 * w ^ 3 + x3 * w ^ 2 + x4 * w
  let c2 := x1 * w ^ 3 + x2 * w + x3 * w ^ 4 + x4 * w ^ 2
  let c3 := x1 * w ^ 2 + x2 * w ^ 4 + x3 * w + x4 * w ^ 3
  let c4 := x1 * w + x2 * w ^ 2 + x3 * w ^ 3 + x4 * w ^ 4
  let t1 := w + w ^ 4
  let t2 := w ^ 2 + w ^ 3
  have ht12 : t1 + t2 = -1 := by linear_combination hw
  have ht1mul : t1 * t2 = -1 := by
    change (w + w ^ 4) * (w ^ 2 + w ^ 3) = -1
    linear_combination (w ^ 3 - w + 1) * hw
  have ht1sq : t1 ^ 2 = t2 + 2 := by
    change (w + w ^ 4) ^ 2 = w ^ 2 + w ^ 3 + 2
    linear_combination (w ^ 3 + 2) * hw5
  have ht2sq : t2 ^ 2 = t1 + 2 := by
    change (w ^ 2 + w ^ 3) ^ 2 = w + w ^ 4 + 2
    linear_combination (w + 2) * hw5
  have h14 : c1 * c4 = (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
      t1 * (x1 * x2 + x2 * x3 + x3 * x4) + t2 * (x1 * x3 + x2 * x4 + x1 * x4) := by
    dsimp only [c1, c4, t1, t2]
    linear_combination
      (w ^ 3 * x1 * x4 + w ^ 2 * (x1 * x3 + x2 * x4) +
       w * (x1 * x2 + x2 * x3 + x3 * x4) + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) * hw5
  have h23 : c2 * c3 = (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
      t2 * (x1 * x2 + x2 * x3 + x3 * x4) + t1 * (x1 * x3 + x2 * x4 + x1 * x4) := by
    dsimp only [c2, c3, t1, t2]
    linear_combination
      (w ^ 3 * x2 * x3 + w ^ 2 * (x1 * x2 + x3 * x4) +
       w * (x1 * x3 + x1 * x4 + x2 * x4) + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) * hw5
  have hprod4 : (c1 * c4) * (c2 * c3) =
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) ^ 2 -
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) * (x1 * x2 + x2 * x3 + x3 * x4 + x1 * x3 + x2 * x4 + x1 * x4) -
      (x1 * x2 + x2 * x3 + x3 * x4) ^ 2 - (x1 * x3 + x2 * x4 + x1 * x4) ^ 2 +
      3 * (x1 * x2 + x2 * x3 + x3 * x4) * (x1 * x3 + x2 * x4 + x1 * x4) := by
    rw [h14, h23]
    set S := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    set U := x1 * x2 + x2 * x3 + x3 * x4
    set V := x1 * x3 + x2 * x4 + x1 * x4
    linear_combination (S * U + S * V + U * V) * ht12 + (U ^ 2 + V ^ 2) * ht1mul +
      U * V * ht1sq + U * V * ht2sq
  calc c0 * c1 * c2 * c3 * c4 = c0 * ((c1 * c4) * (c2 * c3)) := by ring
    _ = c0 * ((x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) ^ 2 -
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) * (x1 * x2 + x2 * x3 + x3 * x4 + x1 * x3 + x2 * x4 + x1 * x4) -
      (x1 * x2 + x2 * x3 + x3 * x4) ^ 2 - (x1 * x3 + x2 * x4 + x1 * x4) ^ 2 +
      3 * (x1 * x2 + x2 * x3 + x3 * x4) * (x1 * x3 + x2 * x4 + x1 * x4)) := by rw [hprod4]
    _ = _ := by dsimp only [c0]; ring

private lemma w_pow_mod5 {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (k : ℕ) : w ^ k = w ^ (k % 5) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hw5, one_pow, one_mul]

private lemma sum_w_single {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (m : ℕ) (hm : m % 5 ≠ 0) :
    1 + w ^ m + w ^ (2 * m) + w ^ (3 * m) + w ^ (4 * m) = 0 := by
  have h1 : w ^ m = w ^ (m % 5) := w_pow_mod5 w hw m
  have h2 : w ^ (2 * m) = w ^ ((2 * (m % 5)) % 5) := by rw [w_pow_mod5 w hw (2 * m)]; congr 1; omega
  have h3 : w ^ (3 * m) = w ^ ((3 * (m % 5)) % 5) := by rw [w_pow_mod5 w hw (3 * m)]; congr 1; omega
  have h4 : w ^ (4 * m) = w ^ ((4 * (m % 5)) % 5) := by rw [w_pow_mod5 w hw (4 * m)]; congr 1; omega
  rw [h1, h2, h3, h4]
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  set r := m % 5
  interval_cases r
  · exact absurd rfl hm
  · linear_combination hw
  · linear_combination hw
  · linear_combination hw
  · linear_combination hw

private lemma sum_w_mult5 {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (m : ℕ) (hm : m % 5 = 0) :
    1 + w ^ m + w ^ (2 * m) + w ^ (3 * m) + w ^ (4 * m) = 5 := by
  have h0 : w ^ m = 1 := by rw [w_pow_mod5 w hw m, hm, pow_zero]
  have h2 : w ^ (2 * m) = 1 := by rw [mul_comm, pow_mul, h0, one_pow]
  have h3 : w ^ (3 * m) = 1 := by rw [mul_comm, pow_mul, h0, one_pow]
  have h4 : w ^ (4 * m) = 1 := by rw [mul_comm, pow_mul, h0, one_pow]
  rw [h0, h2, h3, h4]; ring

/-- Quadratic Fourier power sum. -/
private lemma fourier_p2 {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    R0 ^ 2 + R1 ^ 2 + R2 ^ 2 + R3 ^ 2 + R4 ^ 2 = 10 * (z1 * z4 + z2 * z3) := by
  let X0 := z1 + z4; let X1 := z1 * w ^ 4 + z4 * w; let X2 := z1 * w ^ 3 + z4 * w ^ 2
  let X3 := z1 * w ^ 2 + z4 * w ^ 3; let X4 := z1 * w + z4 * w ^ 4
  let Y0 := z2 + z3; let Y1 := z2 * w ^ 3 + z3 * w ^ 2; let Y2 := z2 * w + z3 * w ^ 4
  let Y3 := z2 * w ^ 4 + z3 * w; let Y4 := z2 * w ^ 2 + z3 * w ^ 3
  have hX2 : X0 ^ 2 + X1 ^ 2 + X2 ^ 2 + X3 ^ 2 + X4 ^ 2 = 10 * (z1 * z4) := by
    dsimp only [X0, X1, X2, X3, X4]
    linear_combination (w ^ 4 * (z1 ^ 2 + z4 ^ 2) + w ^ 3 * (-z1 ^ 2 - z4 ^ 2) +
      w ^ 2 * (z1 ^ 2 + z4 ^ 2) + w * (-z1 ^ 2 + 8 * z1 * z4 - z4 ^ 2) +
      z1 ^ 2 - 8 * z1 * z4 + z4 ^ 2) * hw
  have hY2 : Y0 ^ 2 + Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 + Y4 ^ 2 = 10 * (z2 * z3) := by
    dsimp only [Y0, Y1, Y2, Y3, Y4]
    linear_combination (w ^ 4 * (z2 ^ 2 + z3 ^ 2) + w ^ 3 * (-z2 ^ 2 - z3 ^ 2) +
      w ^ 2 * (z2 ^ 2 + z3 ^ 2) + w * (-z2 ^ 2 + 8 * z2 * z3 - z3 ^ 2) +
      z2 ^ 2 - 8 * z2 * z3 + z3 ^ 2) * hw
  have hXY : X0 * Y0 + X1 * Y1 + X2 * Y2 + X3 * Y3 + X4 * Y4 = 0 := by
    dsimp only [X0, X1, X2, X3, X4, Y0, Y1, Y2, Y3, Y4]
    linear_combination (w ^ 3 * (z1 * z2 + z1 * z3 + z2 * z4 + z3 * z4) +
      w * (-z1 * z2 - z1 * z3 - z2 * z4 - z3 * z4) + z1 * z2 + z1 * z3 + z2 * z4 + z3 * z4) * hw
  linear_combination hX2 + 2 * hXY + hY2

/-- Cubic Fourier power sum. -/
private lemma fourier_p3 {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    R0 ^ 3 + R1 ^ 3 + R2 ^ 3 + R3 ^ 3 + R4 ^ 3 =
      15 * (z1 ^ 2 * z3 + z2 * z4 ^ 2 + z1 * z2 ^ 2 + z3 ^ 2 * z4) := by
  let X0 := z1 + z4; let X1 := z1 * w ^ 4 + z4 * w; let X2 := z1 * w ^ 3 + z4 * w ^ 2
  let X3 := z1 * w ^ 2 + z4 * w ^ 3; let X4 := z1 * w + z4 * w ^ 4
  let Y0 := z2 + z3; let Y1 := z2 * w ^ 3 + z3 * w ^ 2; let Y2 := z2 * w + z3 * w ^ 4
  let Y3 := z2 * w ^ 4 + z3 * w; let Y4 := z2 * w ^ 2 + z3 * w ^ 3
  have hX3 : X0 ^ 3 + X1 ^ 3 + X2 ^ 3 + X3 ^ 3 + X4 ^ 3 = 0 := by
    dsimp only [X0, X1, X2, X3, X4]
    linear_combination (w ^ 8 * (z1 ^ 3 + z4 ^ 3) + w ^ 7 * (-z1 ^ 3 - z4 ^ 3) +
      w ^ 5 * (z1 ^ 3 + 3 * z1 ^ 2 * z4 + 3 * z1 * z4 ^ 2 + z4 ^ 3) + w ^ 4 * (-z1 ^ 3 - z4 ^ 3) +
      w ^ 3 * (z1 ^ 3 + z4 ^ 3) + w * (-z1 ^ 3 - 3 * z1 ^ 2 * z4 - 3 * z1 * z4 ^ 2 - z4 ^ 3) +
      z1 ^ 3 + 3 * z1 ^ 2 * z4 + 3 * z1 * z4 ^ 2 + z4 ^ 3) * hw
  have hY3 : Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 + Y4 ^ 3 = 0 := by
    dsimp only [Y0, Y1, Y2, Y3, Y4]
    linear_combination (w ^ 8 * (z2 ^ 3 + z3 ^ 3) + w ^ 7 * (-z2 ^ 3 - z3 ^ 3) +
      w ^ 5 * (z2 ^ 3 + 3 * z2 ^ 2 * z3 + 3 * z2 * z3 ^ 2 + z3 ^ 3) + w ^ 4 * (-z2 ^ 3 - z3 ^ 3) +
      w ^ 3 * (z2 ^ 3 + z3 ^ 3) + w * (-z2 ^ 3 - 3 * z2 ^ 2 * z3 - 3 * z2 * z3 ^ 2 - z3 ^ 3) +
      z2 ^ 3 + 3 * z2 ^ 2 * z3 + 3 * z2 * z3 ^ 2 + z3 ^ 3) * hw
  have heqX : X0 = z1 * w ^ (4 * 0) + z4 * w ^ 0 ∧ X1 = z1 * w ^ (4 * 1) + z4 * w ^ 1 ∧
      X2 = z1 * w ^ (4 * 2) + z4 * w ^ 2 ∧ X3 = z1 * w ^ (4 * 3) + z4 * w ^ 3 ∧
      X4 = z1 * w ^ (4 * 4) + z4 * w ^ 4 :=
    ⟨by dsimp [X0]; ring, by dsimp [X1]; ring,
     by dsimp [X2]; rw [w_pow_mod5 w hw 8], by dsimp [X3]; rw [w_pow_mod5 w hw 12],
     by dsimp [X4]; rw [w_pow_mod5 w hw 16]; simp only [Nat.reduceMod, pow_one]⟩
  have heqY : Y0 = z2 * w ^ (3 * 0) + z3 * w ^ (2 * 0) ∧ Y1 = z2 * w ^ (3 * 1) + z3 * w ^ (2 * 1) ∧
      Y2 = z2 * w ^ (3 * 2) + z3 * w ^ (2 * 2) ∧ Y3 = z2 * w ^ (3 * 3) + z3 * w ^ (2 * 3) ∧
      Y4 = z2 * w ^ (3 * 4) + z3 * w ^ (2 * 4) :=
    ⟨by dsimp [Y0]; ring, by dsimp [Y1],
     by dsimp [Y2]; rw [w_pow_mod5 w hw 6]; simp only [Nat.reduceMod, pow_one],
     by dsimp [Y3]; rw [w_pow_mod5 w hw 9, w_pow_mod5 w hw 6]; simp only [Nat.reduceMod, pow_one],
     by dsimp [Y4]; rw [w_pow_mod5 w hw 12, w_pow_mod5 w hw 8]⟩
  have hX2Y : X0 ^ 2 * Y0 + X1 ^ 2 * Y1 + X2 ^ 2 * Y2 + X3 ^ 2 * Y3 + X4 ^ 2 * Y4 =
      5 * (z1 ^ 2 * z3 + z2 * z4 ^ 2) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) ^ 2 * (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) =
        z1 ^ 2 * z2 * w ^ (11 * j) + z1 ^ 2 * z3 * w ^ (10 * j) +
        2 * z1 * z4 * z2 * w ^ (8 * j) + 2 * z1 * z4 * z3 * w ^ (7 * j) +
        z4 ^ 2 * z2 * w ^ (5 * j) + z4 ^ 2 * z3 * w ^ (4 * j) := fun j => by
      have hp1 : (w ^ (4 * j)) ^ 2 * w ^ (3 * j) = w ^ (11 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : (w ^ (4 * j)) ^ 2 * w ^ (2 * j) = w ^ (10 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp3 : w ^ (4 * j) * w ^ j * w ^ (3 * j) = w ^ (8 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
      have hp4 : w ^ (4 * j) * w ^ j * w ^ (2 * j) = w ^ (7 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
      have hp5 : (w ^ j) ^ 2 * w ^ (3 * j) = w ^ (5 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp6 : (w ^ j) ^ 2 * w ^ (2 * j) = w ^ (4 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      linear_combination (z1 ^ 2 * z2) * hp1 + (z1 ^ 2 * z3) * hp2 + (2 * z1 * z4 * z2) * hp3 +
        (2 * z1 * z4 * z3) * hp4 + (z4 ^ 2 * z2) * hp5 + (z4 ^ 2 * z3) * hp6
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 ^ 2 * z2) * sum_w_single w hw 11 (by decide) +
      (z1 ^ 2 * z3) * sum_w_mult5 w hw 10 (by decide) +
      (2 * z1 * z4 * z2) * sum_w_single w hw 8 (by decide) +
      (2 * z1 * z4 * z3) * sum_w_single w hw 7 (by decide) +
      (z4 ^ 2 * z2) * sum_w_mult5 w hw 5 (by decide) +
      (z4 ^ 2 * z3) * sum_w_single w hw 4 (by decide)
  have hXY2 : X0 * Y0 ^ 2 + X1 * Y1 ^ 2 + X2 * Y2 ^ 2 + X3 * Y3 ^ 2 + X4 * Y4 ^ 2 =
      5 * (z1 * z2 ^ 2 + z3 ^ 2 * z4) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) * (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) ^ 2 =
        z1 * z2 ^ 2 * w ^ (10 * j) + 2 * z1 * z2 * z3 * w ^ (9 * j) +
        z1 * z3 ^ 2 * w ^ (8 * j) + z4 * z2 ^ 2 * w ^ (7 * j) +
        2 * z4 * z2 * z3 * w ^ (6 * j) + z4 * z3 ^ 2 * w ^ (5 * j) := fun j => by
      have hp1 : w ^ (4 * j) * (w ^ (3 * j)) ^ 2 = w ^ (10 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : w ^ (4 * j) * w ^ (3 * j) * w ^ (2 * j) = w ^ (9 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
      have hp3 : w ^ (4 * j) * (w ^ (2 * j)) ^ 2 = w ^ (8 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp4 : w ^ j * (w ^ (3 * j)) ^ 2 = w ^ (7 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp5 : w ^ j * w ^ (3 * j) * w ^ (2 * j) = w ^ (6 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
      have hp6 : w ^ j * (w ^ (2 * j)) ^ 2 = w ^ (5 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      linear_combination (z1 * z2 ^ 2) * hp1 + (2 * z1 * z2 * z3) * hp2 + (z1 * z3 ^ 2) * hp3 +
        (z4 * z2 ^ 2) * hp4 + (2 * z4 * z2 * z3) * hp5 + (z4 * z3 ^ 2) * hp6
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 * z2 ^ 2) * sum_w_mult5 w hw 10 (by decide) +
      (2 * z1 * z2 * z3) * sum_w_single w hw 9 (by decide) +
      (z1 * z3 ^ 2) * sum_w_single w hw 8 (by decide) +
      (z4 * z2 ^ 2) * sum_w_single w hw 7 (by decide) +
      (2 * z4 * z2 * z3) * sum_w_single w hw 6 (by decide) +
      (z4 * z3 ^ 2) * sum_w_mult5 w hw 5 (by decide)
  linear_combination hX3 + 3 * hX2Y + 3 * hXY2 + hY3

/-- Quartic Fourier power sum. -/
private lemma fourier_p4 {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    R0 ^ 4 + R1 ^ 4 + R2 ^ 4 + R3 ^ 4 + R4 ^ 4 =
      20 * (z1 ^ 3 * z2 + z1 * z3 ^ 3 + z2 ^ 3 * z4 + z3 * z4 ^ 3) +
      30 * (z1 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2) + 120 * (z1 * z2 * z3 * z4) := by
  let X0 := z1 + z4; let X1 := z1 * w ^ 4 + z4 * w; let X2 := z1 * w ^ 3 + z4 * w ^ 2
  let X3 := z1 * w ^ 2 + z4 * w ^ 3; let X4 := z1 * w + z4 * w ^ 4
  let Y0 := z2 + z3; let Y1 := z2 * w ^ 3 + z3 * w ^ 2; let Y2 := z2 * w + z3 * w ^ 4
  let Y3 := z2 * w ^ 4 + z3 * w; let Y4 := z2 * w ^ 2 + z3 * w ^ 3
  have heqX : X0 = z1 * w ^ (4 * 0) + z4 * w ^ 0 ∧ X1 = z1 * w ^ (4 * 1) + z4 * w ^ 1 ∧
      X2 = z1 * w ^ (4 * 2) + z4 * w ^ 2 ∧ X3 = z1 * w ^ (4 * 3) + z4 * w ^ 3 ∧
      X4 = z1 * w ^ (4 * 4) + z4 * w ^ 4 :=
    ⟨by dsimp [X0]; ring, by dsimp [X1]; ring,
     by dsimp [X2]; rw [w_pow_mod5 w hw 8], by dsimp [X3]; rw [w_pow_mod5 w hw 12],
     by dsimp [X4]; rw [w_pow_mod5 w hw 16]; simp only [Nat.reduceMod, pow_one]⟩
  have heqY : Y0 = z2 * w ^ (3 * 0) + z3 * w ^ (2 * 0) ∧ Y1 = z2 * w ^ (3 * 1) + z3 * w ^ (2 * 1) ∧
      Y2 = z2 * w ^ (3 * 2) + z3 * w ^ (2 * 2) ∧ Y3 = z2 * w ^ (3 * 3) + z3 * w ^ (2 * 3) ∧
      Y4 = z2 * w ^ (3 * 4) + z3 * w ^ (2 * 4) :=
    ⟨by dsimp [Y0]; ring, by dsimp [Y1],
     by dsimp [Y2]; rw [w_pow_mod5 w hw 6]; simp only [Nat.reduceMod, pow_one],
     by dsimp [Y3]; rw [w_pow_mod5 w hw 9, w_pow_mod5 w hw 6]; simp only [Nat.reduceMod, pow_one],
     by dsimp [Y4]; rw [w_pow_mod5 w hw 12, w_pow_mod5 w hw 8]⟩
  have hX4 : X0 ^ 4 + X1 ^ 4 + X2 ^ 4 + X3 ^ 4 + X4 ^ 4 = 30 * (z1 ^ 2 * z4 ^ 2) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) ^ 4 =
        z1 ^ 4 * w ^ (16 * j) + 4 * z1 ^ 3 * z4 * w ^ (13 * j) +
        6 * z1 ^ 2 * z4 ^ 2 * w ^ (10 * j) + 4 * z1 * z4 ^ 3 * w ^ (7 * j) +
        z4 ^ 4 * w ^ (4 * j) := fun j => by
      have hp1 : (w ^ (4 * j)) ^ 4 = w ^ (16 * j) := by rw [← pow_mul]; congr 1; ring
      have hp2 : (w ^ (4 * j)) ^ 3 * w ^ j = w ^ (13 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp3 : (w ^ (4 * j)) ^ 2 * (w ^ j) ^ 2 = w ^ (10 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have hp4 : w ^ (4 * j) * (w ^ j) ^ 3 = w ^ (7 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp5 : (w ^ j) ^ 4 = w ^ (4 * j) := by rw [← pow_mul]; congr 1; ring
      linear_combination (z1 ^ 4) * hp1 + (4 * z1 ^ 3 * z4) * hp2 +
        (6 * z1 ^ 2 * z4 ^ 2) * hp3 + (4 * z1 * z4 ^ 3) * hp4 + (z4 ^ 4) * hp5
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 ^ 4) * sum_w_single w hw 16 (by decide) +
      (4 * z1 ^ 3 * z4) * sum_w_single w hw 13 (by decide) +
      (6 * z1 ^ 2 * z4 ^ 2) * sum_w_mult5 w hw 10 (by decide) +
      (4 * z1 * z4 ^ 3) * sum_w_single w hw 7 (by decide) +
      (z4 ^ 4) * sum_w_single w hw 4 (by decide)
  have hY4 : Y0 ^ 4 + Y1 ^ 4 + Y2 ^ 4 + Y3 ^ 4 + Y4 ^ 4 = 30 * (z2 ^ 2 * z3 ^ 2) := by
    have h0 : ∀ j : ℕ, (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) ^ 4 =
        z2 ^ 4 * w ^ (12 * j) + 4 * z2 ^ 3 * z3 * w ^ (11 * j) +
        6 * z2 ^ 2 * z3 ^ 2 * w ^ (10 * j) + 4 * z2 * z3 ^ 3 * w ^ (9 * j) +
        z3 ^ 4 * w ^ (8 * j) := fun j => by
      have hp1 : (w ^ (3 * j)) ^ 4 = w ^ (12 * j) := by rw [← pow_mul]; congr 1; ring
      have hp2 : (w ^ (3 * j)) ^ 3 * w ^ (2 * j) = w ^ (11 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp3 : (w ^ (3 * j)) ^ 2 * (w ^ (2 * j)) ^ 2 = w ^ (10 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have hp4 : w ^ (3 * j) * (w ^ (2 * j)) ^ 3 = w ^ (9 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp5 : (w ^ (2 * j)) ^ 4 = w ^ (8 * j) := by rw [← pow_mul]; congr 1; ring
      linear_combination (z2 ^ 4) * hp1 + (4 * z2 ^ 3 * z3) * hp2 +
        (6 * z2 ^ 2 * z3 ^ 2) * hp3 + (4 * z2 * z3 ^ 3) * hp4 + (z3 ^ 4) * hp5
    rw [heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z2 ^ 4) * sum_w_single w hw 12 (by decide) +
      (4 * z2 ^ 3 * z3) * sum_w_single w hw 11 (by decide) +
      (6 * z2 ^ 2 * z3 ^ 2) * sum_w_mult5 w hw 10 (by decide) +
      (4 * z2 * z3 ^ 3) * sum_w_single w hw 9 (by decide) +
      (z3 ^ 4) * sum_w_single w hw 8 (by decide)
  have hX3Y : X0 ^ 3 * Y0 + X1 ^ 3 * Y1 + X2 ^ 3 * Y2 + X3 ^ 3 * Y3 + X4 ^ 3 * Y4 =
      5 * (z1 ^ 3 * z2 + z3 * z4 ^ 3) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) ^ 3 * (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) =
        z1 ^ 3 * z2 * w ^ (15 * j) + z1 ^ 3 * z3 * w ^ (14 * j) +
        3 * z1 ^ 2 * z4 * z2 * w ^ (12 * j) + 3 * z1 ^ 2 * z4 * z3 * w ^ (11 * j) +
        3 * z1 * z4 ^ 2 * z2 * w ^ (9 * j) + 3 * z1 * z4 ^ 2 * z3 * w ^ (8 * j) +
        z4 ^ 3 * z2 * w ^ (6 * j) + z4 ^ 3 * z3 * w ^ (5 * j) := fun j => by
      have hp1 : (w ^ (4 * j)) ^ 3 * w ^ (3 * j) = w ^ (15 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : (w ^ (4 * j)) ^ 3 * w ^ (2 * j) = w ^ (14 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp3 : (w ^ (4 * j)) ^ 2 * w ^ j * w ^ (3 * j) = w ^ (12 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp4 : (w ^ (4 * j)) ^ 2 * w ^ j * w ^ (2 * j) = w ^ (11 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp5 : w ^ (4 * j) * (w ^ j) ^ 2 * w ^ (3 * j) = w ^ (9 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp6 : w ^ (4 * j) * (w ^ j) ^ 2 * w ^ (2 * j) = w ^ (8 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp7 : (w ^ j) ^ 3 * w ^ (3 * j) = w ^ (6 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp8 : (w ^ j) ^ 3 * w ^ (2 * j) = w ^ (5 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      linear_combination (z1 ^ 3 * z2) * hp1 + (z1 ^ 3 * z3) * hp2 +
        (3 * z1 ^ 2 * z4 * z2) * hp3 + (3 * z1 ^ 2 * z4 * z3) * hp4 +
        (3 * z1 * z4 ^ 2 * z2) * hp5 + (3 * z1 * z4 ^ 2 * z3) * hp6 +
        (z4 ^ 3 * z2) * hp7 + (z4 ^ 3 * z3) * hp8
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 ^ 3 * z2) * sum_w_mult5 w hw 15 (by decide) +
      (z1 ^ 3 * z3) * sum_w_single w hw 14 (by decide) +
      (3 * z1 ^ 2 * z4 * z2) * sum_w_single w hw 12 (by decide) +
      (3 * z1 ^ 2 * z4 * z3) * sum_w_single w hw 11 (by decide) +
      (3 * z1 * z4 ^ 2 * z2) * sum_w_single w hw 9 (by decide) +
      (3 * z1 * z4 ^ 2 * z3) * sum_w_single w hw 8 (by decide) +
      (z4 ^ 3 * z2) * sum_w_single w hw 6 (by decide) +
      (z4 ^ 3 * z3) * sum_w_mult5 w hw 5 (by decide)
  have hXY3 : X0 * Y0 ^ 3 + X1 * Y1 ^ 3 + X2 * Y2 ^ 3 + X3 * Y3 ^ 3 + X4 * Y4 ^ 3 =
      5 * (z1 * z3 ^ 3 + z2 ^ 3 * z4) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) * (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) ^ 3 =
        z1 * z2 ^ 3 * w ^ (13 * j) + 3 * z1 * z2 ^ 2 * z3 * w ^ (12 * j) +
        3 * z1 * z2 * z3 ^ 2 * w ^ (11 * j) + z1 * z3 ^ 3 * w ^ (10 * j) +
        z4 * z2 ^ 3 * w ^ (10 * j) + 3 * z4 * z2 ^ 2 * z3 * w ^ (9 * j) +
        3 * z4 * z2 * z3 ^ 2 * w ^ (8 * j) + z4 * z3 ^ 3 * w ^ (7 * j) := fun j => by
      have hp1 : w ^ (4 * j) * (w ^ (3 * j)) ^ 3 = w ^ (13 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : w ^ (4 * j) * (w ^ (3 * j)) ^ 2 * w ^ (2 * j) = w ^ (12 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp3 : w ^ (4 * j) * w ^ (3 * j) * (w ^ (2 * j)) ^ 2 = w ^ (11 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp4 : w ^ (4 * j) * (w ^ (2 * j)) ^ 3 = w ^ (10 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp5 : w ^ j * (w ^ (3 * j)) ^ 3 = w ^ (10 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp6 : w ^ j * (w ^ (3 * j)) ^ 2 * w ^ (2 * j) = w ^ (9 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp7 : w ^ j * w ^ (3 * j) * (w ^ (2 * j)) ^ 2 = w ^ (8 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp8 : w ^ j * (w ^ (2 * j)) ^ 3 = w ^ (7 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      linear_combination (z1 * z2 ^ 3) * hp1 + (3 * z1 * z2 ^ 2 * z3) * hp2 +
        (3 * z1 * z2 * z3 ^ 2) * hp3 + (z1 * z3 ^ 3) * hp4 +
        (z4 * z2 ^ 3) * hp5 + (3 * z4 * z2 ^ 2 * z3) * hp6 +
        (3 * z4 * z2 * z3 ^ 2) * hp7 + (z4 * z3 ^ 3) * hp8
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 * z2 ^ 3) * sum_w_single w hw 13 (by decide) +
      (3 * z1 * z2 ^ 2 * z3) * sum_w_single w hw 12 (by decide) +
      (3 * z1 * z2 * z3 ^ 2) * sum_w_single w hw 11 (by decide) +
      (z1 * z3 ^ 3 + z4 * z2 ^ 3) * sum_w_mult5 w hw 10 (by decide) +
      (3 * z4 * z2 ^ 2 * z3) * sum_w_single w hw 9 (by decide) +
      (3 * z4 * z2 * z3 ^ 2) * sum_w_single w hw 8 (by decide) +
      (z4 * z3 ^ 3) * sum_w_single w hw 7 (by decide)
  have hX2Y2 : X0 ^ 2 * Y0 ^ 2 + X1 ^ 2 * Y1 ^ 2 + X2 ^ 2 * Y2 ^ 2 + X3 ^ 2 * Y3 ^ 2 + X4 ^ 2 * Y4 ^ 2 =
      20 * (z1 * z2 * z3 * z4) := by
    have h0 : ∀ j : ℕ, (z1 * w ^ (4 * j) + z4 * w ^ j) ^ 2 * (z2 * w ^ (3 * j) + z3 * w ^ (2 * j)) ^ 2 =
        z1 ^ 2 * z2 ^ 2 * w ^ (14 * j) + 2 * z1 ^ 2 * z2 * z3 * w ^ (13 * j) +
        z1 ^ 2 * z3 ^ 2 * w ^ (12 * j) + 2 * z1 * z4 * z2 ^ 2 * w ^ (11 * j) +
        4 * z1 * z2 * z3 * z4 * w ^ (10 * j) + 2 * z1 * z4 * z3 ^ 2 * w ^ (9 * j) +
        z4 ^ 2 * z2 ^ 2 * w ^ (8 * j) + 2 * z4 ^ 2 * z2 * z3 * w ^ (7 * j) +
        z4 ^ 2 * z3 ^ 2 * w ^ (6 * j) := fun j => by
      have hp1 : (w ^ (4 * j)) ^ 2 * (w ^ (3 * j)) ^ 2 = w ^ (14 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have hp2 : (w ^ (4 * j)) ^ 2 * w ^ (3 * j) * w ^ (2 * j) = w ^ (13 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp3 : (w ^ (4 * j)) ^ 2 * (w ^ (2 * j)) ^ 2 = w ^ (12 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have hp4 : w ^ (4 * j) * w ^ j * (w ^ (3 * j)) ^ 2 = w ^ (11 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp5 : w ^ (4 * j) * w ^ j * w ^ (3 * j) * w ^ (2 * j) = w ^ (10 * j) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have hp6 : w ^ (4 * j) * w ^ j * (w ^ (2 * j)) ^ 2 = w ^ (9 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp7 : (w ^ j) ^ 2 * (w ^ (3 * j)) ^ 2 = w ^ (8 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have hp8 : (w ^ j) ^ 2 * w ^ (3 * j) * w ^ (2 * j) = w ^ (7 * j) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hp9 : (w ^ j) ^ 2 * (w ^ (2 * j)) ^ 2 = w ^ (6 * j) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      linear_combination (z1 ^ 2 * z2 ^ 2) * hp1 + (2 * z1 ^ 2 * z2 * z3) * hp2 +
        (z1 ^ 2 * z3 ^ 2) * hp3 + (2 * z1 * z4 * z2 ^ 2) * hp4 +
        (4 * z1 * z2 * z3 * z4) * hp5 + (2 * z1 * z4 * z3 ^ 2) * hp6 +
        (z4 ^ 2 * z2 ^ 2) * hp7 + (2 * z4 ^ 2 * z2 * z3) * hp8 + (z4 ^ 2 * z3 ^ 2) * hp9
    rw [heqX.1, heqX.2.1, heqX.2.2.1, heqX.2.2.2.1, heqX.2.2.2.2,
      heqY.1, heqY.2.1, heqY.2.2.1, heqY.2.2.2.1, heqY.2.2.2.2,
      h0 0, h0 1, h0 2, h0 3, h0 4]
    linear_combination (z1 ^ 2 * z2 ^ 2) * sum_w_single w hw 14 (by decide) +
      (2 * z1 ^ 2 * z2 * z3) * sum_w_single w hw 13 (by decide) +
      (z1 ^ 2 * z3 ^ 2) * sum_w_single w hw 12 (by decide) +
      (2 * z1 * z4 * z2 ^ 2) * sum_w_single w hw 11 (by decide) +
      (4 * z1 * z2 * z3 * z4) * sum_w_mult5 w hw 10 (by decide) +
      (2 * z1 * z4 * z3 ^ 2) * sum_w_single w hw 9 (by decide) +
      (z4 ^ 2 * z2 ^ 2) * sum_w_single w hw 8 (by decide) +
      (2 * z4 ^ 2 * z2 * z3) * sum_w_single w hw 7 (by decide) +
      (z4 ^ 2 * z3 ^ 2) * sum_w_single w hw 6 (by decide)
  linear_combination hX4 + 4 * hX3Y + 6 * hX2Y2 + 4 * hXY3 + hY4

/-- Cyclic Fourier neighbor product sum. -/
private lemma fourier_cyc {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    R0 * R1 + R1 * R2 + R2 * R3 + R3 * R4 + R4 * R0 =
      5 * (w + w ^ 4) * (z1 * z4) + 5 * (w ^ 2 + w ^ 3) * (z2 * z3) := by
  let Rj : ℕ → R := fun j =>
    z1 * w ^ (4 * j) + z2 * w ^ (3 * j) + z3 * w ^ (2 * j) + z4 * w ^ j
  have hpair : ∀ j : ℕ, Rj j * Rj (j + 1) =
      z1 ^ 2 * w ^ 4 * w ^ (8 * j) + z1 * z2 * (w ^ 3 + w ^ 4) * w ^ (7 * j) +
      (z1 * z3 * (w ^ 2 + w ^ 4) + z2 ^ 2 * w ^ 3) * w ^ (6 * j) +
      (z1 * z4 * (w + w ^ 4) + z2 * z3 * (w ^ 2 + w ^ 3)) * w ^ (5 * j) +
      (z2 * z4 * (w + w ^ 3) + z3 ^ 2 * w ^ 2) * w ^ (4 * j) +
      z3 * z4 * (w + w ^ 2) * w ^ (3 * j) + z4 ^ 2 * w * w ^ (2 * j) := fun j => by
    dsimp only [Rj]
    have p1 : w ^ (4 * j) * w ^ (4 * (j + 1)) = w ^ 4 * w ^ (8 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p2 : w ^ (4 * j) * w ^ (3 * (j + 1)) = w ^ 3 * w ^ (7 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p3 : w ^ (3 * j) * w ^ (4 * (j + 1)) = w ^ 4 * w ^ (7 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p4 : w ^ (4 * j) * w ^ (2 * (j + 1)) = w ^ 2 * w ^ (6 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p5 : w ^ (2 * j) * w ^ (4 * (j + 1)) = w ^ 4 * w ^ (6 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p6 : w ^ (3 * j) * w ^ (3 * (j + 1)) = w ^ 3 * w ^ (6 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p7 : w ^ (4 * j) * w ^ (j + 1) = w * w ^ (5 * j) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    have p8 : w ^ j * w ^ (4 * (j + 1)) = w ^ 4 * w ^ (5 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p9 : w ^ (3 * j) * w ^ (2 * (j + 1)) = w ^ 2 * w ^ (5 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p10 : w ^ (2 * j) * w ^ (3 * (j + 1)) = w ^ 3 * w ^ (5 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p11 : w ^ (3 * j) * w ^ (j + 1) = w * w ^ (4 * j) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    have p12 : w ^ j * w ^ (3 * (j + 1)) = w ^ 3 * w ^ (4 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p13 : w ^ (2 * j) * w ^ (2 * (j + 1)) = w ^ 2 * w ^ (4 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p14 : w ^ (2 * j) * w ^ (j + 1) = w * w ^ (3 * j) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    have p15 : w ^ j * w ^ (2 * (j + 1)) = w ^ 2 * w ^ (3 * j) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p16 : w ^ j * w ^ (j + 1) = w * w ^ (2 * j) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    linear_combination (z1 ^ 2) * p1 + (z1 * z2) * (p2 + p3) + (z1 * z3) * (p4 + p5) +
      (z2 ^ 2) * p6 + (z1 * z4) * (p7 + p8) + (z2 * z3) * (p9 + p10) +
      (z2 * z4) * (p11 + p12) + (z3 ^ 2) * p13 + (z3 * z4) * (p14 + p15) + (z4 ^ 2) * p16
  have hr0 : z1 + z2 + z3 + z4 = Rj 0 := by dsimp [Rj]; ring
  have hr1 : z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w = Rj 1 := by dsimp [Rj]; ring
  have hr2 : z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2 = Rj 2 := by
    dsimp [Rj]; rw [w_pow_mod5 w hw 8, w_pow_mod5 w hw 6]; simp only [Nat.reduceMod, pow_one]
  have hr3 : z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3 = Rj 3 := by
    dsimp [Rj]; rw [w_pow_mod5 w hw 12, w_pow_mod5 w hw 9, w_pow_mod5 w hw 6]
    simp only [Nat.reduceMod, pow_one]
  have hr4 : z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4 = Rj 4 := by
    dsimp [Rj]; rw [w_pow_mod5 w hw 16, w_pow_mod5 w hw 12, w_pow_mod5 w hw 8]
    simp only [Nat.reduceMod, pow_one]
  have hr5 : Rj 5 = Rj 0 := by
    dsimp [Rj]; rw [w_pow_mod5 w hw 20, w_pow_mod5 w hw 15, w_pow_mod5 w hw 10, w_pow_mod5 w hw 5]
  dsimp only
  rw [hr0, hr1, hr2, hr3, hr4]
  have hlast : Rj 4 * Rj 0 = Rj 4 * Rj 5 := by rw [hr5]
  rw [hlast, hpair 0, hpair 1, hpair 2, hpair 3, hpair 4]
  linear_combination (z1 ^ 2 * w ^ 4) * sum_w_single w hw 8 (by decide) +
    (z1 * z2 * (w ^ 3 + w ^ 4)) * sum_w_single w hw 7 (by decide) +
    (z1 * z3 * (w ^ 2 + w ^ 4) + z2 ^ 2 * w ^ 3) * sum_w_single w hw 6 (by decide) +
    (z1 * z4 * (w + w ^ 4) + z2 * z3 * (w ^ 2 + w ^ 3)) * sum_w_mult5 w hw 5 (by decide) +
    (z2 * z4 * (w + w ^ 3) + z3 ^ 2 * w ^ 2) * sum_w_single w hw 4 (by decide) +
    (z3 * z4 * (w + w ^ 2)) * sum_w_single w hw 3 (by decide) +
    (z4 ^ 2 * w) * sum_w_single w hw 2 (by decide)

/-- Helper: collapsing `-P_u * Q_u = 25 * sq5 * (t^3 + 84 t^2 v - 148 t v^2 + 1952 v^3)`. -/
private lemma pq_product_collapse {R : Type*} [CommRing R] (w a b c d u : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0)
    (habcd : a + b + c + d = 0) (hab : a * b = -u ^ 3) (hcd : c * d = u ^ 3) :
    let v := u ^ 3
    let M := a ^ 2 * c - b ^ 2 * d
    let N := b * c ^ 2 - a * d ^ 2
    let p1 := a - b
    let p2 := c - d
    let P_u := (5 * M + 10 * N - 50 * v * p1 + 25 * v * p2) +
      w * (10 * M + 20 * N - 100 * v * p1 + 50 * v * p2) +
      w ^ 2 * (-5 * M + 15 * N - 25 * v * p1 + 75 * v * p2) +
      w ^ 3 * (15 * M + 5 * N - 75 * v * p1 - 25 * v * p2)
    let Q_u := (10 * M - 5 * N - 25 * v * p1 - 50 * v * p2) +
      w * (20 * M - 10 * N - 50 * v * p1 - 100 * v * p2) +
      w ^ 2 * (15 * M + 5 * N - 75 * v * p1 - 25 * v * p2) +
      w ^ 3 * (5 * M - 15 * N + 25 * v * p1 - 75 * v * p2)
    let t := p1 * p2
    let sq5 := -2 * w ^ 3 - 2 * w ^ 2 - 1
    4 * (-P_u * Q_u) = 4 * (25 * sq5 * (t ^ 3 + 84 * t ^ 2 * v - 148 * t * v ^ 2 + 1952 * v ^ 3)) := by
  intro v M N p1 p2 P_u Q_u t sq5
  let s : R := a + b
  have hcs : c + d = -s := by dsimp [s]; linear_combination habcd
  have hp1_sq : p1 ^ 2 = s ^ 2 + 4 * v := by dsimp [p1, s, v]; linear_combination -4 * hab
  have hp2_sq : p2 ^ 2 = s ^ 2 - 4 * v := by dsimp [p2, v]; linear_combination (c + d - s) * hcs - 4 * hcd
  have ht_sq : t ^ 2 = s ^ 4 - 16 * v ^ 2 := by
    dsimp only [t]
    calc (p1 * p2) ^ 2 = p1 ^ 2 * p2 ^ 2 := by ring
      _ = (s ^ 2 + 4 * v) * (s ^ 2 - 4 * v) := by rw [hp1_sq, hp2_sq]
      _ = s ^ 4 - 16 * v ^ 2 := by ring
  have h2M : 2 * M = -p1 * s ^ 2 + p2 * s ^ 2 + 2 * p2 * v := by
    dsimp only [M, p1, p2, s, v]
    have hid : 2 * (a ^ 2 * c - b ^ 2 * d) = (a - b) * (a + b) * (c + d) + ((a + b) ^ 2 - 2 * (a * b)) * (c - d) := by ring
    rw [hid, hcs, hab]
    ring
  have h2N : 2 * N = -p1 * s ^ 2 + 2 * p1 * v - p2 * s ^ 2 := by
    dsimp only [N, p1, p2, s, v]
    have hid : 2 * (b * c ^ 2 - a * d ^ 2) = (b - a) * ((c + d) ^ 2 - 2 * (c * d)) + (a + b) * (c + d) * (c - d) := by ring
    rw [hid, hcs, hcd]
    ring
  let A1 : R := (4 * w ^ 3 + 2 * w ^ 2 + 6 * w + 3) * s ^ 2 + (28 * w ^ 3 + 4 * w ^ 2 + 32 * w + 16) * v
  let A2 : R := (2 * w ^ 3 - 4 * w ^ 2 - 2 * w - 1) * s ^ 2 + (-4 * w ^ 3 + 28 * w ^ 2 + 24 * w + 12) * v
  let B1 : R := (2 * w ^ 3 - 4 * w ^ 2 - 2 * w - 1) * s ^ 2 + (4 * w ^ 3 - 28 * w ^ 2 - 24 * w - 12) * v
  let B2 : R := (4 * w ^ 3 + 2 * w ^ 2 + 6 * w + 3) * s ^ 2 + (-28 * w ^ 3 - 4 * w ^ 2 - 32 * w - 16) * v
  have h2P : 2 * P_u = 5 * (-A1 * p1 + A2 * p2) := by
    dsimp only [P_u, A1, A2]
    linear_combination (5 + 10 * w - 5 * w ^ 2 + 15 * w ^ 3) * h2M +
      (10 + 20 * w + 15 * w ^ 2 + 5 * w ^ 3) * h2N
  have h2Q : 2 * Q_u = 5 * (B1 * p1 + B2 * p2) := by
    dsimp only [Q_u, B1, B2]
    linear_combination (10 + 20 * w + 15 * w ^ 2 + 5 * w ^ 3) * h2M +
      (-5 - 10 * w + 5 * w ^ 2 - 15 * w ^ 3) * h2N
  have heven : A1 * B1 * (s ^ 2 + 4 * v) - A2 * B2 * (s ^ 2 - 4 * v) =
      4 * sq5 * (84 * s ^ 4 * v + 608 * v ^ 3) := by
    dsimp only [A1, A2, B1, B2, sq5]
    linear_combination
      (s ^ 4 * (208 * v * w ^ 2 - 720 * v * w + 208 * v) +
       v ^ 3 * (896 * w ^ 2 - 7040 * w + 896)) * hw
  have hodd : A1 * B2 - A2 * B1 = 4 * sq5 * (s ^ 4 - 164 * v ^ 2) := by
    dsimp only [A1, A2, B1, B2, sq5]
    linear_combination
      (s ^ 4 * (12 * w ^ 2 + 20 * w + 12) + v ^ 2 * (-768 * w ^ 2 + 320 * w - 768)) * hw
  have h4PQ : 4 * (-P_u * Q_u) =
      4 * (25 * sq5 * (t ^ 3 + 84 * t ^ 2 * v - 148 * t * v ^ 2 + 1952 * v ^ 3)) := by
    have hmul : 4 * (-P_u * Q_u) = -(2 * P_u) * (2 * Q_u) := by ring
    rw [hmul, h2P, h2Q]
    have hexp : -(5 * (-A1 * p1 + A2 * p2)) * (5 * (B1 * p1 + B2 * p2)) =
        25 * (A1 * B1 * p1 ^ 2 - A2 * B2 * p2 ^ 2 + (A1 * B2 - A2 * B1) * (p1 * p2)) := by ring
    rw [hexp, hp1_sq, hp2_sq, heven, hodd]
    change 25 * (4 * sq5 * (84 * s ^ 4 * v + 608 * v ^ 3) + 4 * sq5 * (s ^ 4 - 164 * v ^ 2) * t) = _
    linear_combination -(100 * sq5 * (t + 84 * v)) * ht_sq
  exact h4PQ

/-- Helper: shared cyclotomic power identities for `1 - w^k` modulo `Φ₅(w) = 0`. -/
private lemma cyclotomic_diff_identities {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    ((1 - w ^ 4) ^ 5 = 15 * w ^ 3 - 5 * w ^ 2 + 10 * w + 5) ∧
    ((1 - w ^ 3) ^ 5 = 5 * w ^ 3 + 15 * w ^ 2 + 20 * w + 10) ∧
    ((1 - w ^ 2) ^ 5 = -5 * w ^ 3 - 15 * w ^ 2 - 20 * w - 10) ∧
    ((1 - w) ^ 5 = -15 * w ^ 3 + 5 * w ^ 2 - 10 * w - 5) ∧
    (-5 * (1 - w ^ 4) ^ 3 * (1 - w ^ 2) * (1 - w) = -50 * w ^ 3 - 50 * w - 25) ∧
    (5 * (1 - w ^ 4) ^ 2 * (1 - w ^ 3) ^ 2 * (1 - w) = -25 * w ^ 3 + 25 * w ^ 2) ∧
    (5 * (1 - w ^ 4) ^ 2 * (1 - w ^ 3) * (1 - w ^ 2) ^ 2 = 25 * w ^ 3 + 25 * w ^ 2 + 50 * w + 25) ∧
    (-5 * (1 - w ^ 4) * (1 - w ^ 3) ^ 3 * (1 - w ^ 2) = -50 * w ^ 2 - 50 * w - 25) ∧
    (-5 * (1 - w ^ 4) * (1 - w ^ 3) * (1 - w) ^ 3 = 50 * w ^ 3 + 50 * w + 25) ∧
    (5 * (1 - w ^ 4) * (1 - w ^ 2) ^ 2 * (1 - w) ^ 2 = 25 * w ^ 3 - 25 * w ^ 2) ∧
    (5 * (1 - w ^ 3) ^ 2 * (1 - w ^ 2) * (1 - w) ^ 2 = -25 * w ^ 3 - 25 * w ^ 2 - 50 * w - 25) ∧
    (-5 * (1 - w ^ 3) * (1 - w ^ 2) ^ 3 * (1 - w) = 50 * w ^ 2 + 50 * w + 25) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-w ^ 16 + w ^ 15 + 5 * w ^ 12 - 6 * w ^ 11 + w ^ 10 - 10 * w ^ 8 +
      15 * w ^ 7 - 6 * w ^ 6 + w ^ 5 + 10 * w ^ 4 - 20 * w ^ 3 + 15 * w ^ 2 - 6 * w - 4) * hw
  · linear_combination (-w ^ 11 + w ^ 10 + 5 * w ^ 8 - 5 * w ^ 7 - w ^ 6 - 9 * w ^ 5 +
      10 * w ^ 4 + 5 * w ^ 3 + 5 * w ^ 2 - 11 * w - 9) * hw
  · linear_combination (-w ^ 6 + w ^ 5 + 5 * w ^ 4 - 5 * w ^ 3 - 10 * w ^ 2 + 9 * w + 11) * hw
  · linear_combination (6 - w) * hw
  · linear_combination (5 * w ^ 11 - 10 * w ^ 10 + 10 * w ^ 8 - 20 * w ^ 7 + 35 * w ^ 6 -
      10 * w ^ 5 - 30 * w ^ 4 + 40 * w ^ 3 - 50 * w ^ 2 + 35 * w + 20) * hw
  · linear_combination (-5 * w ^ 11 + 10 * w ^ 10 - 5 * w ^ 9 + 10 * w ^ 8 - 10 * w ^ 7 -
      15 * w ^ 6 + 15 * w ^ 5 - 15 * w ^ 4 + 40 * w ^ 3 - 20 * w ^ 2 - 10 * w + 5) * hw
  · linear_combination (-5 * w ^ 11 + 5 * w ^ 10 + 10 * w ^ 9 - 5 * w ^ 8 - 20 * w ^ 6 -
      5 * w ^ 5 + 25 * w ^ 4 + 5 * w ^ 3 + 15 * w ^ 2 - 30 * w - 20) * hw
  · linear_combination (5 * w ^ 11 - 5 * w ^ 10 - 5 * w ^ 9 - 10 * w ^ 8 + 10 * w ^ 7 +
      25 * w ^ 6 - 10 * w ^ 4 - 40 * w ^ 3 + 5 * w ^ 2 + 30 * w + 20) * hw
  · linear_combination (5 * w ^ 6 - 20 * w ^ 5 + 30 * w ^ 4 - 25 * w ^ 3 + 20 * w ^ 2 - 5 * w - 30) * hw
  · linear_combination (-5 * w ^ 6 + 15 * w ^ 5 - 5 * w ^ 4 - 25 * w ^ 3 + 30 * w ^ 2 - 15 * w + 5) * hw
  · linear_combination (-5 * w ^ 6 + 15 * w ^ 5 - 10 * w ^ 4 - 15 * w ^ 2 + 10 * w + 30) * hw
  · linear_combination (5 * w ^ 6 - 10 * w ^ 5 - 10 * w ^ 4 + 25 * w ^ 3 + 10 * w ^ 2 - 15 * w - 30) * hw

/-- Helper: Fourier monomial reductions under `z2 * z3 = -(z1 * z4)`. -/
private lemma fourier_monomial_identities {R : Type*} [CommRing R] (z1 z2 z3 z4 : R)
    (hz23 : z2 * z3 = -(z1 * z4)) :
    let u := z1 * z4; let a := z1 ^ 2 * z3; let b := z2 * z4 ^ 2
    let c := z1 * z2 ^ 2; let d := z3 ^ 2 * z4; let v := u ^ 3
    (u ^ 2 * z1 ^ 5 = a ^ 2 * c) ∧ (u ^ 2 * z2 ^ 5 = b * c ^ 2) ∧
    (u ^ 2 * z3 ^ 5 = a * d ^ 2) ∧ (u ^ 2 * z4 ^ 5 = b ^ 2 * d) ∧
    (u ^ 2 * (z1 ^ 3 * z3 * z4) = v * a) ∧ (u ^ 2 * (z1 ^ 2 * z2 ^ 2 * z4) = v * c) ∧
    (u ^ 2 * (z1 ^ 2 * z2 * z3 ^ 2) = -v * a) ∧ (u ^ 2 * (z1 * z2 ^ 3 * z3) = -v * c) ∧
    (u ^ 2 * (z1 * z2 * z4 ^ 3) = v * b) ∧ (u ^ 2 * (z1 * z3 ^ 2 * z4 ^ 2) = v * d) ∧
    (u ^ 2 * (z2 ^ 2 * z3 * z4 ^ 2) = -v * b) ∧ (u ^ 2 * (z2 * z3 ^ 3 * z4) = -v * d) := by
  intro u a b c d v
  have hsq : (z2 * z3) ^ 2 = u ^ 2 := by dsimp only [u]; rw [hz23]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a, c]; linear_combination -z1 ^ 5 * hsq
  · dsimp only [u, b, c]; ring
  · dsimp only [u, a, d]; ring
  · dsimp only [b, d]; linear_combination -z4 ^ 5 * hsq
  · dsimp only [u, v, a]; ring
  · dsimp only [u, v, c]; ring
  · dsimp only [u, v, a]; linear_combination (z1 * z4) ^ 2 * (z1 ^ 2 * z3) * hz23
  · dsimp only [u, v, c]; linear_combination (z1 * z4) ^ 2 * (z1 * z2 ^ 2) * hz23
  · dsimp only [u, v, b]; ring
  · dsimp only [u, v, d]; ring
  · dsimp only [u, v, b]; linear_combination (z1 * z4) ^ 2 * (z2 * z4 ^ 2) * hz23
  · dsimp only [u, v, d]; linear_combination (z1 * z4) ^ 2 * (z3 ^ 2 * z4) * hz23

/-- Helper: evaluating the first circulant product `u^2 * ∏(R_j - R_{j+1})`. -/
private lemma pu_identity {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (hz23 : z2 * z3 = -(z1 * z4)) :
    let u := z1 * z4; let a := z1 ^ 2 * z3; let b := z2 * z4 ^ 2
    let c := z1 * z2 ^ 2; let d := z3 ^ 2 * z4; let v := u ^ 3
    let M := a ^ 2 * c - b ^ 2 * d; let N := b * c ^ 2 - a * d ^ 2
    let p1 := a - b; let p2 := c - d
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    u ^ 2 * ((R0 - R1) * (R1 - R2) * (R2 - R3) * (R3 - R4) * (R4 - R0)) =
      (5 * M + 10 * N - 50 * v * p1 + 25 * v * p2) +
      w * (10 * M + 20 * N - 100 * v * p1 + 50 * v * p2) +
      w ^ 2 * (-5 * M + 15 * N - 25 * v * p1 + 75 * v * p2) +
      w ^ 3 * (15 * M + 5 * N - 75 * v * p1 - 25 * v * p2) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  intro u a b c d v M N p1 p2 R0 R1 R2 R3 R4
  obtain ⟨hw_f1, hw_f2, hw_f3, hw_f4, hw_m1, hw_m2, hw_m3, hw_m4, hw_m5, hw_m6, hw_m7, hw_m8⟩ :=
    cyclotomic_diff_identities w hw
  obtain ⟨hz5_1, hz5_2, hz5_3, hz5_4, hzm_1, hzm_2, hzm_3, hzm_4, hzm_5, hzm_6, hzm_7, hzm_8⟩ :=
    fourier_monomial_identities z1 z2 z3 z4 hz23
  have hf0 : R0 - R1 =
      z1 * (1 - w ^ 4) + z2 * (1 - w ^ 3) + z3 * (1 - w ^ 2) + z4 * (1 - w) := by
    dsimp only [R0, R1]; ring
  have hf1 : R1 - R2 =
      z1 * (1 - w ^ 4) * w ^ 4 + z2 * (1 - w ^ 3) * w ^ 3 + z3 * (1 - w ^ 2) * w ^ 2 + z4 * (1 - w) * w := by
    dsimp only [R1, R2]; linear_combination (z1 * w ^ 3 + z2 * w) * hw5
  have hf2 : R2 - R3 =
      z1 * (1 - w ^ 4) * w ^ 3 + z2 * (1 - w ^ 3) * w + z3 * (1 - w ^ 2) * w ^ 4 + z4 * (1 - w) * w ^ 2 := by
    dsimp only [R2, R3]; linear_combination (z1 * w ^ 2 + z3 * w) * hw5
  have hf3 : R3 - R4 =
      z1 * (1 - w ^ 4) * w ^ 2 + z2 * (1 - w ^ 3) * w ^ 4 + z3 * (1 - w ^ 2) * w + z4 * (1 - w) * w ^ 3 := by
    dsimp only [R3, R4]; linear_combination (z1 * w + z2 * w ^ 2) * hw5
  have hf4 : R4 - R0 =
      z1 * (1 - w ^ 4) * w + z2 * (1 - w ^ 3) * w ^ 2 + z3 * (1 - w ^ 2) * w ^ 3 + z4 * (1 - w) * w ^ 4 := by
    dsimp only [R4, R0]; linear_combination (z1 + z2 + z3 + z4) * hw5
  rw [hf0, hf1, hf2, hf3, hf4, circulant_prod_five w _ _ _ _ hw]
  set f1 : R := 1 - w ^ 4
  set f2 : R := 1 - w ^ 3
  set f3 : R := 1 - w ^ 2
  set f4 : R := 1 - w
  have hrew : u ^ 2 * ((z1 * f1) ^ 5 - 5 * (z1 * f1) ^ 3 * (z3 * f3) * (z4 * f4) +
      5 * (z1 * f1) ^ 2 * (z2 * f2) ^ 2 * (z4 * f4) +
      5 * (z1 * f1) ^ 2 * (z2 * f2) * (z3 * f3) ^ 2 -
      5 * (z1 * f1) * (z2 * f2) ^ 3 * (z3 * f3) -
      5 * (z1 * f1) * (z2 * f2) * (z4 * f4) ^ 3 +
      5 * (z1 * f1) * (z3 * f3) ^ 2 * (z4 * f4) ^ 2 +
      (z2 * f2) ^ 5 +
      5 * (z2 * f2) ^ 2 * (z3 * f3) * (z4 * f4) ^ 2 -
      5 * (z2 * f2) * (z3 * f3) ^ 3 * (z4 * f4) +
      (z3 * f3) ^ 5 + (z4 * f4) ^ 5) =
      (u ^ 2 * z1 ^ 5) * f1 ^ 5 +
      (u ^ 2 * (z1 ^ 3 * z3 * z4)) * (-5 * f1 ^ 3 * f3 * f4) +
      (u ^ 2 * (z1 ^ 2 * z2 ^ 2 * z4)) * (5 * f1 ^ 2 * f2 ^ 2 * f4) +
      (u ^ 2 * (z1 ^ 2 * z2 * z3 ^ 2)) * (5 * f1 ^ 2 * f2 * f3 ^ 2) +
      (u ^ 2 * (z1 * z2 ^ 3 * z3)) * (-5 * f1 * f2 ^ 3 * f3) +
      (u ^ 2 * (z1 * z2 * z4 ^ 3)) * (-5 * f1 * f2 * f4 ^ 3) +
      (u ^ 2 * (z1 * z3 ^ 2 * z4 ^ 2)) * (5 * f1 * f3 ^ 2 * f4 ^ 2) +
      (u ^ 2 * z2 ^ 5) * f2 ^ 5 +
      (u ^ 2 * (z2 ^ 2 * z3 * z4 ^ 2)) * (5 * f2 ^ 2 * f3 * f4 ^ 2) +
      (u ^ 2 * (z2 * z3 ^ 3 * z4)) * (-5 * f2 * f3 ^ 3 * f4) +
      (u ^ 2 * z3 ^ 5) * f3 ^ 5 +
      (u ^ 2 * z4 ^ 5) * f4 ^ 5 := by ring
  rw [hrew, hz5_1, hz5_2, hz5_3, hz5_4, hzm_1, hzm_2, hzm_3, hzm_4, hzm_5, hzm_6, hzm_7, hzm_8]
  dsimp only [f1, f2, f3, f4]
  rw [hw_f1, hw_f2, hw_f3, hw_f4, hw_m1, hw_m2, hw_m3, hw_m4, hw_m5, hw_m6, hw_m7, hw_m8]
  dsimp only [M, N, p1, p2]; ring

/-- Helper: evaluating the second circulant product `u^2 * ∏(R_j - R_{j+2})`. -/
private lemma qu_identity {R : Type*} [CommRing R] (w z1 z2 z3 z4 : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (hz23 : z2 * z3 = -(z1 * z4)) :
    let u := z1 * z4; let a := z1 ^ 2 * z3; let b := z2 * z4 ^ 2
    let c := z1 * z2 ^ 2; let d := z3 ^ 2 * z4; let v := u ^ 3
    let M := a ^ 2 * c - b ^ 2 * d; let N := b * c ^ 2 - a * d ^ 2
    let p1 := a - b; let p2 := c - d
    let R0 := z1 + z2 + z3 + z4
    let R1 := z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w
    let R2 := z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2
    let R3 := z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3
    let R4 := z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4
    u ^ 2 * ((R0 - R2) * (R1 - R3) * (R2 - R4) * (R3 - R0) * (R4 - R1)) =
      (10 * M - 5 * N - 25 * v * p1 - 50 * v * p2) +
      w * (20 * M - 10 * N - 50 * v * p1 - 100 * v * p2) +
      w ^ 2 * (15 * M + 5 * N - 75 * v * p1 - 25 * v * p2) +
      w ^ 3 * (5 * M - 15 * N + 25 * v * p1 - 75 * v * p2) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  intro u a b c d v M N p1 p2 R0 R1 R2 R3 R4
  obtain ⟨hw_f1, hw_f2, hw_f3, hw_f4, hw_m1, hw_m2, hw_m3, hw_m4, hw_m5, hw_m6, hw_m7, hw_m8⟩ :=
    cyclotomic_diff_identities w hw
  obtain ⟨hz5_1, hz5_2, hz5_3, hz5_4, hzm_1, hzm_2, hzm_3, hzm_4, hzm_5, hzm_6, hzm_7, hzm_8⟩ :=
    fourier_monomial_identities z1 z2 z3 z4 hz23
  have hf0 : R0 - R2 =
      z1 * (1 - w ^ 3) + z2 * (1 - w) + z3 * (1 - w ^ 4) + z4 * (1 - w ^ 2) := by
    dsimp only [R0, R2]; ring
  have hf1 : R1 - R3 =
      z1 * (1 - w ^ 3) * w ^ 4 + z2 * (1 - w) * w ^ 3 + z3 * (1 - w ^ 4) * w ^ 2 + z4 * (1 - w ^ 2) * w := by
    dsimp only [R1, R3]; linear_combination (z1 * w ^ 2 + z3 * w) * hw5
  have hf2 : R2 - R4 =
      z1 * (1 - w ^ 3) * w ^ 3 + z2 * (1 - w) * w + z3 * (1 - w ^ 4) * w ^ 4 + z4 * (1 - w ^ 2) * w ^ 2 := by
    dsimp only [R2, R4]; linear_combination (z1 * w + z3 * w ^ 3) * hw5
  have hf3 : R3 - R0 =
      z1 * (1 - w ^ 3) * w ^ 2 + z2 * (1 - w) * w ^ 4 + z3 * (1 - w ^ 4) * w + z4 * (1 - w ^ 2) * w ^ 3 := by
    dsimp only [R3, R0]; linear_combination (z1 + z2 + z3 + z4) * hw5
  have hf4 : R4 - R1 =
      z1 * (1 - w ^ 3) * w + z2 * (1 - w) * w ^ 2 + z3 * (1 - w ^ 4) * w ^ 3 + z4 * (1 - w ^ 2) * w ^ 4 := by
    dsimp only [R4, R1]; linear_combination (z3 * w ^ 2 + z4 * w) * hw5
  rw [hf0, hf1, hf2, hf3, hf4, circulant_prod_five w _ _ _ _ hw]
  set f1 : R := 1 - w ^ 4
  set f2 : R := 1 - w ^ 3
  set f3 : R := 1 - w ^ 2
  set f4 : R := 1 - w
  have hrew : u ^ 2 * ((z1 * f2) ^ 5 - 5 * (z1 * f2) ^ 3 * (z3 * f1) * (z4 * f3) +
      5 * (z1 * f2) ^ 2 * (z2 * f4) ^ 2 * (z4 * f3) +
      5 * (z1 * f2) ^ 2 * (z2 * f4) * (z3 * f1) ^ 2 -
      5 * (z1 * f2) * (z2 * f4) ^ 3 * (z3 * f1) -
      5 * (z1 * f2) * (z2 * f4) * (z4 * f3) ^ 3 +
      5 * (z1 * f2) * (z3 * f1) ^ 2 * (z4 * f3) ^ 2 +
      (z2 * f4) ^ 5 +
      5 * (z2 * f4) ^ 2 * (z3 * f1) * (z4 * f3) ^ 2 -
      5 * (z2 * f4) * (z3 * f1) ^ 3 * (z4 * f3) +
      (z3 * f1) ^ 5 + (z4 * f3) ^ 5) =
      (u ^ 2 * z1 ^ 5) * f2 ^ 5 +
      (u ^ 2 * (z1 ^ 3 * z3 * z4)) * (-5 * f1 * f2 ^ 3 * f3) +
      (u ^ 2 * (z1 ^ 2 * z2 ^ 2 * z4)) * (5 * f2 ^ 2 * f3 * f4 ^ 2) +
      (u ^ 2 * (z1 ^ 2 * z2 * z3 ^ 2)) * (5 * f1 ^ 2 * f2 ^ 2 * f4) +
      (u ^ 2 * (z1 * z2 ^ 3 * z3)) * (-5 * f1 * f2 * f4 ^ 3) +
      (u ^ 2 * (z1 * z2 * z4 ^ 3)) * (-5 * f2 * f3 ^ 3 * f4) +
      (u ^ 2 * (z1 * z3 ^ 2 * z4 ^ 2)) * (5 * f1 ^ 2 * f2 * f3 ^ 2) +
      (u ^ 2 * z2 ^ 5) * f4 ^ 5 +
      (u ^ 2 * (z2 ^ 2 * z3 * z4 ^ 2)) * (5 * f1 * f3 ^ 2 * f4 ^ 2) +
      (u ^ 2 * (z2 * z3 ^ 3 * z4)) * (-5 * f1 ^ 3 * f3 * f4) +
      (u ^ 2 * z3 ^ 5) * f1 ^ 5 +
      (u ^ 2 * z4 ^ 5) * f3 ^ 5 := by ring
  rw [hrew, hz5_1, hz5_2, hz5_3, hz5_4, hzm_1, hzm_2, hzm_3, hzm_4, hzm_5, hzm_6, hzm_7, hzm_8]
  dsimp only [f1, f2, f3, f4]
  rw [hw_f1, hw_f2, hw_f3, hw_f4, hw_m1, hw_m2, hw_m3, hw_m4, hw_m5, hw_m6, hw_m7, hw_m8]
  dsimp only [M, N, p1, p2]; ring

/-- Helper: final algebraic cancellation proving the Bring–Jerrard resolvent from `(u, t, sq5, α, Δ)`. -/
private lemma bring_jerrard_final_cancel {F : Type*} [Field F] [CharZero F]
    (u t sq5 α Δ : F) (hu_ne : u ≠ 0) (hsq5 : sq5 ^ 2 = 5)
    (ht_eq : 2500 * u = 3 * u ^ 3 + t) (hα : 5 * α = sq5 * u)
    (hΔ : 9765625 * u ^ 4 * Δ =
      25 * sq5 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9)) :
    α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 = Δ * α := by
  have hα2 : 25 * α ^ 2 = 5 * u ^ 2 := by
    linear_combination (5 * α + sq5 * u) * hα + u ^ 2 * hsq5
  have hα2' : 5 * α ^ 2 = u ^ 2 := by linear_combination (5 : F)⁻¹ * hα2
  have hα4 : 25 * α ^ 4 = u ^ 4 := by linear_combination (5 * α ^ 2 + u ^ 2) * hα2'
  have hα6 : 125 * α ^ 6 = u ^ 6 := by linear_combination (25 * α ^ 4) * hα2' + u ^ 2 * hα4
  have hrhs : 9765625 * u ^ 3 * (Δ * α) =
      25 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9) := by
    have h1 : 5 * (9765625 * u ^ 3 * (Δ * α)) = (9765625 * u ^ 4 * Δ) * sq5 := by
      linear_combination (9765625 * u ^ 3 * Δ) * hα
    rw [hΔ] at h1
    have h2 : 5 * (9765625 * u ^ 3 * (Δ * α)) =
        125 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9) := by
      linear_combination h1 +
        25 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9) * hsq5
    linear_combination (5 : F)⁻¹ * h2
  have hlhs : 9765625 * u ^ 3 * (α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000) =
      25 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9) := by
    have hstep : 9765625 * u ^ 3 * (α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000) =
        78125 * u ^ 9 - 39062500 * u ^ 7 + 11718750000 * u ^ 5 + 390625000000 * u ^ 3 := by
      linear_combination 78125 * u ^ 3 * hα6 - 39062500 * u ^ 3 * hα4 + 11718750000 * u ^ 3 * hα2'
    rw [hstep]
    have ht_val : t = 2500 * u - 3 * u ^ 3 := by linear_combination -ht_eq
    rw [ht_val]; ring
  have hfinal_mul : 9765625 * u ^ 3 * (α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 - Δ * α) = 0 := by
    linear_combination hlhs - hrhs
  have hfac_ne : (9765625 : F) * u ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hu_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfinal_mul).resolve_left hfac_ne)

/-- Helper: non-vanishing of `u = z₁z₄` and the `t`-equation from the `p₂, p₃, p₄` relations. -/
private lemma bring_jerrard_u_and_t {F : Type*} [Field F] [CharZero F] (z1 z2 z3 z4 : F)
    (hz23 : z2 * z3 = -(z1 * z4))
    (habcd : z1 ^ 2 * z3 + z2 * z4 ^ 2 + z1 * z2 ^ 2 + z3 ^ 2 * z4 = 0)
    (hp4_eq : 20 * (z1 ^ 3 * z2 + z1 * z3 ^ 3 + z2 ^ 3 * z4 + z3 * z4 ^ 3) +
      30 * (z1 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2) + 120 * (z1 * z2 * z3 * z4) = -50000) :
    let u := z1 * z4
    let t := (z1 ^ 2 * z3 - z2 * z4 ^ 2) * (z1 * z2 ^ 2 - z3 ^ 2 * z4)
    u ≠ 0 ∧ 2500 * u = 3 * u ^ 3 + t := by
  intro u t
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hu0' : z1 * z4 = 0 := hu0
    have h14 : z1 = 0 ∨ z4 = 0 := mul_eq_zero.mp hu0'
    have h23 : z2 = 0 ∨ z3 = 0 := mul_eq_zero.mp (by rw [hz23, hu0', neg_zero])
    rcases h14 with h1 | h4 <;> rcases h23 with h2 | h3
    · have h34 : z3 ^ 2 * z4 = 0 := by rw [h1, h2] at habcd; simpa using habcd
      rcases mul_eq_zero.mp h34 with h3' | h4'
      · have hz3 : z3 = 0 := sq_eq_zero_iff.mp h3'; simp [h1, h2, hz3] at hp4_eq
      · simp [h1, h2, h4'] at hp4_eq
    · have h24 : z2 * z4 ^ 2 = 0 := by rw [h1, h3] at habcd; simpa using habcd
      rcases mul_eq_zero.mp h24 with h2' | h4'
      · simp [h1, h3, h2'] at hp4_eq
      · have hz4 : z4 = 0 := sq_eq_zero_iff.mp h4'; simp [h1, h3, hz4] at hp4_eq
    · have h13 : z1 ^ 2 * z3 = 0 := by rw [h4, h2] at habcd; simpa using habcd
      rcases mul_eq_zero.mp h13 with h1' | h3'
      · have hz1 : z1 = 0 := sq_eq_zero_iff.mp h1'; simp [h4, h2, hz1] at hp4_eq
      · simp [h4, h2, h3'] at hp4_eq
    · have h12 : z1 * z2 ^ 2 = 0 := by rw [h4, h3] at habcd; simpa using habcd
      rcases mul_eq_zero.mp h12 with h1' | h2'
      · simp [h4, h3, h1'] at hp4_eq
      · have hz2 : z2 = 0 := sq_eq_zero_iff.mp h2'; simp [h4, h3, hz2] at hp4_eq
  have ht_eq : 2500 * u = 3 * u ^ 3 + t := by
    let a := z1 ^ 2 * z3; let b := z2 * z4 ^ 2; let c := z1 * z2 ^ 2; let d := z3 ^ 2 * z4
    have hmul := congrArg (u * ·) hp4_eq
    have h1 : u * (z1 ^ 3 * z2 + z3 * z4 ^ 3) = -(a * c + b * d) := by
      dsimp only [u, a, b, c, d]; linear_combination (z1 ^ 3 * z2 + z3 * z4 ^ 3) * hz23
    have h2 : u * (z1 * z3 ^ 3 + z2 ^ 3 * z4) = a * d + b * c := by dsimp only [u, a, b, c, d]; ring
    have h3 : u * (30 * (z1 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2) + 120 * (z1 * z2 * z3 * z4)) = -60 * u ^ 3 := by
      have hsq23 : (z2 * z3) ^ 2 = u ^ 2 := by rw [hz23]; ring
      dsimp only [u] at hsq23 ⊢
      linear_combination 30 * (z1 * z4) * hsq23 + 120 * (z1 * z4) ^ 2 * hz23
    have hcomb : -20 * (3 * u ^ 3 + t) = -50000 * u := by
      dsimp only [t, a, b, c, d] at h1 h2 ⊢; linear_combination hmul - 20 * h1 - 20 * h2 - h3
    linear_combination (20 : F)⁻¹ * hcomb
  exact ⟨hu_ne, ht_eq⟩

/-- Helper: Fourier inversion for `r : Fin 5 → F` with zero sum. -/
private lemma fourier_inversion_five {R : Type*} [CommRing R] (r : Fin 5 → R) (w : R)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (he1' : r 0 + r 1 + r 2 + r 3 + r 4 = 0) :
    let z1 := r 0 + r 1 * w + r 2 * w ^ 2 + r 3 * w ^ 3 + r 4 * w ^ 4
    let z2 := r 0 + r 1 * w ^ 2 + r 2 * w ^ 4 + r 3 * w + r 4 * w ^ 3
    let z3 := r 0 + r 1 * w ^ 3 + r 2 * w + r 3 * w ^ 4 + r 4 * w ^ 2
    let z4 := r 0 + r 1 * w ^ 4 + r 2 * w ^ 3 + r 3 * w ^ 2 + r 4 * w
    (5 * r 0 = z1 + z2 + z3 + z4) ∧
    (5 * r 1 = z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w) ∧
    (5 * r 2 = z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2) ∧
    (5 * r 3 = z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3) ∧
    (5 * r 4 = z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination he1' - (r 1 + r 2 + r 3 + r 4) * hw
  · linear_combination he1' + (-r 0 + 4 * r 1 - r 2 - r 3 - r 4 * w ^ 4 - r 4 * w ^ 2 - r 4 +
      w ^ 3 * (-r 2 - r 3 + r 4) + w * (-4 * r 1 + r 2 + r 3 + r 4)) * hw
  · linear_combination he1' + (-r 0 - r 1 + 4 * r 2 - r 3 * w ^ 4 - r 3 * w ^ 2 - r 3 - r 4 +
      w ^ 3 * (-r 1 + r 3 - r 4) + w * (r 1 - 4 * r 2 + r 3 + r 4)) * hw
  · linear_combination he1' + (-r 0 - r 1 - r 2 * w ^ 4 - r 2 * w ^ 2 - r 2 + 4 * r 3 - r 4 +
      w ^ 3 * (-r 1 + r 2 - r 4) + w * (r 1 + r 2 - 4 * r 3 + r 4)) * hw
  · linear_combination he1' + (-r 0 - r 1 * w ^ 4 - r 1 * w ^ 2 - r 1 - r 2 - r 3 + 4 * r 4 +
      w ^ 3 * (r 1 - r 2 - r 3) + w * (r 1 + r 2 + r 3 - 4 * r 4)) * hw

/-- Helper: Fourier-basis proof of the Bring–Jerrard resolvent with opaque Fourier variables `z1..z4`. -/
private lemma bring_jerrard_resolvent_from_z {F : Type*} [Field F] [CharZero F]
    (r : Fin 5 → F) (w z1 z2 z3 z4 : F)
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0)
    (h5r0 : 5 * r 0 = z1 + z2 + z3 + z4)
    (h5r1 : 5 * r 1 = z1 * w ^ 4 + z2 * w ^ 3 + z3 * w ^ 2 + z4 * w)
    (h5r2 : 5 * r 2 = z1 * w ^ 3 + z2 * w + z3 * w ^ 4 + z4 * w ^ 2)
    (h5r3 : 5 * r 3 = z1 * w ^ 2 + z2 * w ^ 4 + z3 * w + z4 * w ^ 3)
    (h5r4 : 5 * r 4 = z1 * w + z2 * w ^ 2 + z3 * w ^ 3 + z4 * w ^ 4)
    (hs2 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0)
    (hs3 : r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3 + r 3 ^ 3 + r 4 ^ 3 = 0)
    (hs4 : r 0 ^ 4 + r 1 ^ 4 + r 2 ^ 4 + r 3 ^ 4 + r 4 ^ 4 = -80) :
    let α := r 0 * r 1 + r 1 * r 2 + r 2 * r 3 + r 3 * r 4 + r 4 * r 0
    α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 = vander5 r * α := by
  let u : F := z1 * z4
  let a : F := z1 ^ 2 * z3
  let b : F := z2 * z4 ^ 2
  let c : F := z1 * z2 ^ 2
  let d : F := z3 ^ 2 * z4
  let sq5 : F := -2 * w ^ 3 - 2 * w ^ 2 - 1
  have hsq5 : sq5 ^ 2 = 5 := by
    dsimp only [sq5]; linear_combination (4 * w ^ 2 + 4 * w - 4) * hw
  have hz23 : z2 * z3 = -u := by
    have hp2_zero : (5 * r 0) ^ 2 + (5 * r 1) ^ 2 + (5 * r 2) ^ 2 + (5 * r 3) ^ 2 + (5 * r 4) ^ 2 = 0 := by
      linear_combination 25 * hs2
    rw [h5r0, h5r1, h5r2, h5r3, h5r4, fourier_p2 w z1 z2 z3 z4 hw] at hp2_zero
    dsimp only [u]; linear_combination (10 : F)⁻¹ * hp2_zero
  have habcd : a + b + c + d = 0 := by
    have hp3_zero : (5 * r 0) ^ 3 + (5 * r 1) ^ 3 + (5 * r 2) ^ 3 + (5 * r 3) ^ 3 + (5 * r 4) ^ 3 = 0 := by
      linear_combination 125 * hs3
    rw [h5r0, h5r1, h5r2, h5r3, h5r4, fourier_p3 w z1 z2 z3 z4 hw] at hp3_zero
    dsimp only [a, b, c, d]; linear_combination (15 : F)⁻¹ * hp3_zero
  have hp4_eq : 20 * (z1 ^ 3 * z2 + z1 * z3 ^ 3 + z2 ^ 3 * z4 + z3 * z4 ^ 3) +
      30 * (z1 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2) + 120 * (z1 * z2 * z3 * z4) = -50000 := by
    have hp4_val : (5 * r 0) ^ 4 + (5 * r 1) ^ 4 + (5 * r 2) ^ 4 + (5 * r 3) ^ 4 + (5 * r 4) ^ 4 = -50000 := by
      linear_combination 625 * hs4
    rw [h5r0, h5r1, h5r2, h5r3, h5r4, fourier_p4 w z1 z2 z3 z4 hw] at hp4_val; exact hp4_val
  let t : F := (a - b) * (c - d)
  obtain ⟨hu_ne, ht_eq⟩ := bring_jerrard_u_and_t z1 z2 z3 z4 hz23 habcd hp4_eq
  let αF : F := r 0 * r 1 + r 1 * r 2 + r 2 * r 3 + r 3 * r 4 + r 4 * r 0
  have hαF : 5 * αF = sq5 * u := by
    have h25 : 25 * αF = (5 * r 0) * (5 * r 1) + (5 * r 1) * (5 * r 2) + (5 * r 2) * (5 * r 3) +
        (5 * r 3) * (5 * r 4) + (5 * r 4) * (5 * r 0) := by dsimp only [αF]; ring
    rw [h5r0, h5r1, h5r2, h5r3, h5r4, fourier_cyc w z1 z2 z3 z4 hw, hz23] at h25
    have hw_sq : w + w ^ 4 - (w ^ 2 + w ^ 3) = sq5 := by dsimp only [sq5]; linear_combination hw
    have h25' : 25 * αF = 5 * sq5 * u := by
      dsimp only [u]; linear_combination h25 + 5 * (z1 * z4) * hw_sq
    linear_combination (5 : F)⁻¹ * h25'
  let pF : F := (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 3) * (r 3 - r 4) * (r 4 - r 0)
  let qF : F := (r 0 - r 2) * (r 1 - r 3) * (r 2 - r 4) * (r 3 - r 0) * (r 4 - r 1)
  have hvander_pq : vander5 r = -pF * qF := by
    unfold vander5; dsimp only [pF, qF]
    have h1 : r 4 - r 0 = -(r 0 - r 4) := by ring
    have h2 : r 3 - r 0 = -(r 0 - r 3) := by ring
    have h3 : r 4 - r 1 = -(r 1 - r 4) := by ring
    rw [h1, h2, h3]
    generalize r 0 - r 1 = d01; generalize r 0 - r 2 = d02; generalize r 0 - r 3 = d03
    generalize r 0 - r 4 = d04; generalize r 1 - r 2 = d12; generalize r 1 - r 3 = d13
    generalize r 1 - r 4 = d14; generalize r 2 - r 3 = d23; generalize r 2 - r 4 = d24
    generalize r 3 - r 4 = d34
    ring
  have hPu_eq : 3125 * u ^ 2 * pF =
      (5 * (a ^ 2 * c - b ^ 2 * d) + 10 * (b * c ^ 2 - a * d ^ 2) - 50 * u ^ 3 * (a - b) + 25 * u ^ 3 * (c - d)) +
      w * (10 * (a ^ 2 * c - b ^ 2 * d) + 20 * (b * c ^ 2 - a * d ^ 2) - 100 * u ^ 3 * (a - b) + 50 * u ^ 3 * (c - d)) +
      w ^ 2 * (-5 * (a ^ 2 * c - b ^ 2 * d) + 15 * (b * c ^ 2 - a * d ^ 2) - 25 * u ^ 3 * (a - b) + 75 * u ^ 3 * (c - d)) +
      w ^ 3 * (15 * (a ^ 2 * c - b ^ 2 * d) + 5 * (b * c ^ 2 - a * d ^ 2) - 75 * u ^ 3 * (a - b) - 25 * u ^ 3 * (c - d)) := by
    have h1 : 3125 * u ^ 2 * pF = u ^ 2 * ((5 * r 0 - 5 * r 1) * (5 * r 1 - 5 * r 2) *
        (5 * r 2 - 5 * r 3) * (5 * r 3 - 5 * r 4) * (5 * r 4 - 5 * r 0)) := by dsimp only [pF]; ring
    rw [h1, h5r0, h5r1, h5r2, h5r3, h5r4]
    exact pu_identity w z1 z2 z3 z4 hw hz23
  have hQu_eq : 3125 * u ^ 2 * qF =
      (10 * (a ^ 2 * c - b ^ 2 * d) - 5 * (b * c ^ 2 - a * d ^ 2) - 25 * u ^ 3 * (a - b) - 50 * u ^ 3 * (c - d)) +
      w * (20 * (a ^ 2 * c - b ^ 2 * d) - 10 * (b * c ^ 2 - a * d ^ 2) - 50 * u ^ 3 * (a - b) - 100 * u ^ 3 * (c - d)) +
      w ^ 2 * (15 * (a ^ 2 * c - b ^ 2 * d) + 5 * (b * c ^ 2 - a * d ^ 2) - 75 * u ^ 3 * (a - b) - 25 * u ^ 3 * (c - d)) +
      w ^ 3 * (5 * (a ^ 2 * c - b ^ 2 * d) - 15 * (b * c ^ 2 - a * d ^ 2) + 25 * u ^ 3 * (a - b) - 75 * u ^ 3 * (c - d)) := by
    have h1 : 3125 * u ^ 2 * qF = u ^ 2 * ((5 * r 0 - 5 * r 2) * (5 * r 1 - 5 * r 3) *
        (5 * r 2 - 5 * r 4) * (5 * r 3 - 5 * r 0) * (5 * r 4 - 5 * r 1)) := by dsimp only [qF]; ring
    rw [h1, h5r0, h5r1, h5r2, h5r3, h5r4]
    exact qu_identity w z1 z2 z3 z4 hw hz23
  have hab : a * b = -u ^ 3 := by dsimp only [a, b, u]; linear_combination (z1 * z4) ^ 2 * hz23
  have hcd : c * d = u ^ 3 := by
    have hsq : (z2 * z3) ^ 2 = u ^ 2 := by rw [hz23]; ring
    dsimp only [c, d, u] at hsq ⊢; linear_combination (z1 * z4) * hsq
  have hPQ := pq_product_collapse w a b c d u hw habcd hab hcd
  have hvander_eq : 9765625 * u ^ 4 * vander5 r =
      25 * sq5 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9) := by
    have h4 : 4 * (9765625 * u ^ 4 * vander5 r) =
        4 * (-(3125 * u ^ 2 * pF) * (3125 * u ^ 2 * qF)) := by rw [hvander_pq]; ring
    rw [hPu_eq, hQu_eq] at h4
    have h4' : 4 * (9765625 * u ^ 4 * vander5 r) =
        4 * (25 * sq5 * (t ^ 3 + 84 * t ^ 2 * u ^ 3 - 148 * t * u ^ 6 + 1952 * u ^ 9)) := by
      rw [h4]; convert hPQ using 2; dsimp only [t]; ring
    linear_combination (4 : F)⁻¹ * h4'
  exact bring_jerrard_final_cancel u t sq5 αF (vander5 r) hu_ne hsq5 ht_eq hαF hvander_eq

/-- Helper: Fourier-basis proof of the Bring–Jerrard resolvent inside a field containing `w`. -/
private lemma bring_jerrard_resolvent_with_w {F : Type*} [Field F] [CharZero F]
    (r : Fin 5 → F) (w : F) (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0)
    (he1' : r 0 + r 1 + r 2 + r 3 + r 4 = 0)
    (hs2 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0)
    (hs3 : r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3 + r 3 ^ 3 + r 4 ^ 3 = 0)
    (hs4 : r 0 ^ 4 + r 1 ^ 4 + r 2 ^ 4 + r 3 ^ 4 + r 4 ^ 4 = -80) :
    let α := r 0 * r 1 + r 1 * r 2 + r 2 * r 3 + r 3 * r 4 + r 4 * r 0
    α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 = vander5 r * α := by
  obtain ⟨h5r0, h5r1, h5r2, h5r3, h5r4⟩ := fourier_inversion_five r w hw he1'
  exact bring_jerrard_resolvent_from_z r w _ _ _ _ hw h5r0 h5r1 h5r2 h5r3 h5r4 hs2 hs3 hs4

/-- Universal Bring–Jerrard sextic resolvent identity over any field `K` of characteristic `0`:
if `x₀..x₄ : K` satisfy `e₁ = e₂ = e₃ = 0`, `e₄ = 20`, then
`α = x₀x₁ + x₁x₂ + x₂x₃ + x₃x₄ + x₄x₀` satisfies `α⁶ - 100α⁴ + 6000α² + 40000 = Δ·α`. -/
private lemma bring_jerrard_resolvent {K : Type*} [Field K] [CharZero K] (x : Fin 5 → K)
    (he1 : x 0 + x 1 + x 2 + x 3 + x 4 = 0)
    (he2 : x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 2 +
           x 1 * x 3 + x 1 * x 4 + x 2 * x 3 + x 2 * x 4 + x 3 * x 4 = 0)
    (he3 : x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3 +
           x 0 * x 2 * x 4 + x 0 * x 3 * x 4 + x 1 * x 2 * x 3 + x 1 * x 2 * x 4 +
           x 1 * x 3 * x 4 + x 2 * x 3 * x 4 = 0)
    (he4 : x 0 * x 1 * x 2 * x 3 + x 0 * x 1 * x 2 * x 4 + x 0 * x 1 * x 3 * x 4 +
           x 0 * x 2 * x 3 * x 4 + x 1 * x 2 * x 3 * x 4 = 20) :
    let α := x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0
    α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 = vander5 x * α := by
  let Φ5 : K[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hΦ5_monic : Φ5.Monic := by
    unfold Φ5
    have hlt : (X ^ 3 + X ^ 2 + X + 1 : K[X]).degree < (X ^ 4 : K[X]).degree := by
      rw [degree_X_pow]
      have hd3 : (X ^ 3 : K[X]).degree ≤ (3 : ℕ) := by rw [degree_X_pow]
      have hd2 : (X ^ 2 : K[X]).degree ≤ (2 : ℕ) := by rw [degree_X_pow]
      have hd1 : (X : K[X]).degree ≤ (1 : ℕ) := by rw [degree_X]; exact le_rfl
      have hd0 : (1 : K[X]).degree ≤ (0 : ℕ) := degree_one_le
      calc (X ^ 3 + X ^ 2 + X + 1 : K[X]).degree
          ≤ max (X ^ 3 + X ^ 2 + X : K[X]).degree (1 : K[X]).degree := degree_add_le _ _
        _ ≤ max (max (X ^ 3 + X ^ 2 : K[X]).degree (X : K[X]).degree) (0 : ℕ) :=
            max_le_max (degree_add_le _ _) hd0
        _ ≤ max (max (max (3 : ℕ) (2 : ℕ)) (1 : ℕ)) (0 : ℕ) :=
            max_le_max (max_le_max (le_trans (degree_add_le _ _) (max_le_max hd3 hd2)) hd1) le_rfl
        _ < (4 : ℕ) := by decide
    have hrew : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]) = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) := by ring
    rw [hrew]; exact (monic_X_pow 4).add_of_left hlt
  have hΦ5_ne : Φ5 ≠ 0 := hΦ5_monic.ne_zero
  have hΦ5_deg : Φ5.natDegree = 4 := by
    unfold Φ5
    have hrew : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]) = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) := by ring
    rw [hrew]
    have hlt : (X ^ 3 + X ^ 2 + X + 1 : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      have h3 : (X ^ 3 : K[X]).natDegree ≤ 3 := by rw [natDegree_X_pow]
      have h2 : (X ^ 2 : K[X]).natDegree ≤ 2 := by rw [natDegree_X_pow]
      have h1 : (X : K[X]).natDegree ≤ 1 := by rw [natDegree_X]
      have h0 : (1 : K[X]).natDegree ≤ 0 := by rw [natDegree_one]
      have ha : (X ^ 3 + X ^ 2 : K[X]).natDegree ≤ 3 := le_trans (natDegree_add_le _ _) (max_le h3 (by omega))
      have hb : (X ^ 3 + X ^ 2 + X : K[X]).natDegree ≤ 3 := le_trans (natDegree_add_le _ _) (max_le ha (by omega))
      have hc : (X ^ 3 + X ^ 2 + X + 1 : K[X]).natDegree ≤ 3 := le_trans (natDegree_add_le _ _) (max_le hb (by omega))
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hΦ5_not_unit : ¬ IsUnit Φ5 := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q, hq_irred, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hΦ5_not_unit hΦ5_ne
  have : Fact (Irreducible q) := ⟨hq_irred⟩
  let F := AdjoinRoot q
  let ι : K →+* F := AdjoinRoot.of q
  have : CharZero F := charZero_of_injective_algebraMap ι.injective
  apply ι.injective
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  let r : Fin 5 → F := fun i => ι (x i)
  let w : F := AdjoinRoot.root q
  have hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
    rcases hq_dvd with ⟨h, hh⟩
    have h0 : Polynomial.aeval w Φ5 = 0 := by
      rw [hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [Φ5, w] using h0
  have he1' : r 0 + r 1 + r 2 + r 3 + r 4 = 0 := by
    have := congrArg ι he1; simpa [r] using this
  have he2' : r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 +
      r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4 = 0 := by
    have := congrArg ι he2; simpa [r] using this
  have he3' : r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
      r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
      r 1 * r 3 * r 4 + r 2 * r 3 * r 4 = 0 := by
    have := congrArg ι he3; simpa [r] using this
  have he4' : r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
      r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4 = 20 := by
    have := congrArg ι he4; simpa [r, map_ofNat] using this
  have hs2 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0 := by
    linear_combination (r 0 + r 1 + r 2 + r 3 + r 4) * he1' - 2 * he2'
  have hs3 : r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3 + r 3 ^ 3 + r 4 ^ 3 = 0 := by
    have hid : r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3 + r 3 ^ 3 + r 4 ^ 3 =
        (r 0 + r 1 + r 2 + r 3 + r 4) ^ 3 -
        3 * (r 0 + r 1 + r 2 + r 3 + r 4) * (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 +
          r 1 * r 2 + r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4) +
        3 * (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
          r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
          r 1 * r 3 * r 4 + r 2 * r 3 * r 4) := by ring
    rw [hid, he1', he2', he3']; ring
  have hs4 : r 0 ^ 4 + r 1 ^ 4 + r 2 ^ 4 + r 3 ^ 4 + r 4 ^ 4 = -80 := by
    have hid : r 0 ^ 4 + r 1 ^ 4 + r 2 ^ 4 + r 3 ^ 4 + r 4 ^ 4 =
        (r 0 + r 1 + r 2 + r 3 + r 4) ^ 4 -
        4 * (r 0 + r 1 + r 2 + r 3 + r 4) ^ 2 * (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 +
          r 1 * r 2 + r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4) +
        2 * (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 + r 1 * r 3 + r 1 * r 4 +
          r 2 * r 3 + r 2 * r 4 + r 3 * r 4) ^ 2 +
        4 * (r 0 + r 1 + r 2 + r 3 + r 4) * (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 +
          r 0 * r 2 * r 3 + r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
          r 1 * r 3 * r 4 + r 2 * r 3 * r 4) -
        4 * (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
          r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4) := by ring
    rw [hid, he1', he2', he3', he4']; ring
  have hv_map : ι (vander5 x) = vander5 r := by
    unfold vander5; simp only [r, map_mul, map_sub]
  rw [hv_map]
  exact bring_jerrard_resolvent_with_w r w hw he1' hs2 hs3 hs4

-- ============================================================================
-- Section 4: Realizing A₅ Over ℚ via X⁵ + 20X + 16 and Closing OMA.solution
-- ============================================================================

/-- Vieta relations for the 5 roots of `X⁵ + 20X + 16`. -/
private lemma quintic_vieta {L : Type*} [Field L] (r : Fin 5 → L)
    (hf : X ^ 5 + C (20 : L) * X + C 16 =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4))) :
    (r 0 + r 1 + r 2 + r 3 + r 4 = 0) ∧
    (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 +
      r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4 = 0) ∧
    (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
      r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
      r 1 * r 3 * r 4 + r 2 * r 3 * r 4 = 0) ∧
    (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
      r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4 = 20) ∧
    (r 0 * r 1 * r 2 * r 3 * r 4 = -16) := by
  have hpoly_eq : X ^ 5 + C (20 : L) * X + C 16 =
      X ^ 5 - C (r 0 + r 1 + r 2 + r 3 + r 4) * X ^ 4 +
      C (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 +
         r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4) * X ^ 3 -
      C (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
         r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
         r 1 * r 3 * r 4 + r 2 * r 3 * r 4) * X ^ 2 +
      C (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
         r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4) * X -
      C (r 0 * r 1 * r 2 * r 3 * r 4) := by
    rw [hf]; simp only [map_add, map_mul]; ring
  have he1 : r 0 + r 1 + r 2 + r 3 + r 4 = 0 := by
    have h4 := congrArg (fun p : L[X] => p.coeff 4) hpoly_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h4
    norm_num at h4; linear_combination h4
  have he2 : r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 +
      r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4 = 0 := by
    have h3 := congrArg (fun p : L[X] => p.coeff 3) hpoly_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h3
    norm_num at h3; linear_combination -h3
  have he3 : r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
      r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
      r 1 * r 3 * r 4 + r 2 * r 3 * r 4 = 0 := by
    have h2 := congrArg (fun p : L[X] => p.coeff 2) hpoly_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h2
    norm_num at h2; linear_combination h2
  have he4 : r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
      r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4 = 20 := by
    have h1 := congrArg (fun p : L[X] => p.coeff 1) hpoly_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1
    norm_num at h1; linear_combination -h1
  have he5 : r 0 * r 1 * r 2 * r 3 * r 4 = -16 := by
    have h0 := congrArg (fun p : L[X] => p.coeff 0) hpoly_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h0
    norm_num at h0; linear_combination h0
  exact ⟨he1, he2, he3, he4, he5⟩

/-- Product of derivatives at the 5 roots equals `vander5 r ^ 2`. -/
private lemma quintic_prod_deriv {L : Type*} [Field L] (r : Fin 5 → L)
    (hf : X ^ 5 + C (20 : L) * X + C 16 =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4))) :
    (5 * r 0 ^ 4 + 20) * (5 * r 1 ^ 4 + 20) * (5 * r 2 ^ 4 + 20) *
      (5 * r 3 ^ 4 + 20) * (5 * r 4 ^ 4 + 20) = vander5 r ^ 2 := by
  have hderiv_eq : (C (5 : L) * X ^ 4 + C 20 : L[X]) =
      (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) := by
    have hd := congrArg Polynomial.derivative hf
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_sub, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, one_mul, add_zero, sub_zero, Nat.cast_ofNat] at hd
    rw [hd]; ring
  have hd0 : 5 * r 0 ^ 4 + 20 = (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 0 - r 4) := by
    have h := congrArg (fun p : L[X] => p.eval (r 0)) hderiv_eq
    simpa [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  have hd1 : 5 * r 1 ^ 4 + 20 = (r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3) * (r 1 - r 4) := by
    have h := congrArg (fun p : L[X] => p.eval (r 1)) hderiv_eq
    simpa [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  have hd2 : 5 * r 2 ^ 4 + 20 = (r 2 - r 0) * (r 2 - r 1) * (r 2 - r 3) * (r 2 - r 4) := by
    have h := congrArg (fun p : L[X] => p.eval (r 2)) hderiv_eq
    simpa [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  have hd3 : 5 * r 3 ^ 4 + 20 = (r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2) * (r 3 - r 4) := by
    have h := congrArg (fun p : L[X] => p.eval (r 3)) hderiv_eq
    simpa [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  have hd4 : 5 * r 4 ^ 4 + 20 = (r 4 - r 0) * (r 4 - r 1) * (r 4 - r 2) * (r 4 - r 3) := by
    have h := congrArg (fun p : L[X] => p.eval (r 4)) hderiv_eq
    simpa [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  rw [hd0, hd1, hd2, hd3, hd4]; unfold vander5
  have s10 : r 1 - r 0 = -(r 0 - r 1) := by ring
  have s20 : r 2 - r 0 = -(r 0 - r 2) := by ring
  have s30 : r 3 - r 0 = -(r 0 - r 3) := by ring
  have s40 : r 4 - r 0 = -(r 0 - r 4) := by ring
  have s21 : r 2 - r 1 = -(r 1 - r 2) := by ring
  have s31 : r 3 - r 1 = -(r 1 - r 3) := by ring
  have s41 : r 4 - r 1 = -(r 1 - r 4) := by ring
  have s32 : r 3 - r 2 = -(r 2 - r 3) := by ring
  have s42 : r 4 - r 2 = -(r 2 - r 4) := by ring
  have s43 : r 4 - r 3 = -(r 3 - r 4) := by ring
  rw [s10, s20, s30, s40, s21, s31, s41, s32, s42, s43]
  generalize r 0 - r 1 = d01; generalize r 0 - r 2 = d02; generalize r 0 - r 3 = d03
  generalize r 0 - r 4 = d04; generalize r 1 - r 2 = d12; generalize r 1 - r 3 = d13
  generalize r 1 - r 4 = d14; generalize r 2 - r 3 = d23; generalize r 2 - r 4 = d24
  generalize r 3 - r 4 = d34
  ring

/-- Square discriminant `Δ² = 32000²` for the 5 roots of `X⁵ + 20X + 16`. -/
private lemma quintic_disc_sq {L : Type*} [Field L] [CharZero L] (r : Fin 5 → L)
    (hf : X ^ 5 + C (20 : L) * X + C 16 =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)))
    (he5 : r 0 * r 1 * r 2 * r 3 * r 4 = -16) :
    vander5 r ^ 2 = 32000 ^ 2 := by
  have hr_root : ∀ i : Fin 5, r i ^ 5 + 20 * r i + 16 = 0 := by
    intro i
    have h0 := congrArg (fun p : L[X] => p.eval (r i)) hf
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] at h0
    match i with
    | 0 => rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul] at h0; exact h0
    | 1 => rw [sub_self, mul_zero, zero_mul, zero_mul, zero_mul] at h0; exact h0
    | 2 => rw [sub_self, mul_zero, zero_mul, zero_mul] at h0; exact h0
    | 3 => rw [sub_self, mul_zero, zero_mul] at h0; exact h0
    | 4 => rw [sub_self, mul_zero] at h0; exact h0
  have hprod_deriv := quintic_prod_deriv r hf
  have hrf : ∀ i : Fin 5, r i * (5 * r i ^ 4 + 20) = -80 * (r i + 1) := fun i => by
    linear_combination 5 * hr_root i
  have hprod_plus1 : (r 0 + 1) * (r 1 + 1) * (r 2 + 1) * (r 3 + 1) * (r 4 + 1) = 5 := by
    have h := congrArg (fun p : L[X] => p.eval (-1 : L)) hf
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C] at h
    linear_combination h
  have h1 : (-16 : L) * vander5 r ^ 2 = (-80 : L) ^ 5 * 5 := by
    calc (-16 : L) * vander5 r ^ 2
        = (r 0 * r 1 * r 2 * r 3 * r 4) * ((5 * r 0 ^ 4 + 20) * (5 * r 1 ^ 4 + 20) *
            (5 * r 2 ^ 4 + 20) * (5 * r 3 ^ 4 + 20) * (5 * r 4 ^ 4 + 20)) := by
          rw [he5, hprod_deriv]
      _ = (r 0 * (5 * r 0 ^ 4 + 20)) * (r 1 * (5 * r 1 ^ 4 + 20)) *
          (r 2 * (5 * r 2 ^ 4 + 20)) * (r 3 * (5 * r 3 ^ 4 + 20)) *
          (r 4 * (5 * r 4 ^ 4 + 20)) := by ring
      _ = (-80 * (r 0 + 1)) * (-80 * (r 1 + 1)) * (-80 * (r 2 + 1)) *
          (-80 * (r 3 + 1)) * (-80 * (r 4 + 1)) := by
          rw [hrf 0, hrf 1, hrf 2, hrf 3, hrf 4]
      _ = (-80 : L) ^ 5 * ((r 0 + 1) * (r 1 + 1) * (r 2 + 1) * (r 3 + 1) * (r 4 + 1)) := by ring
      _ = (-80 : L) ^ 5 * 5 := by rw [hprod_plus1]
  linear_combination -(16 : L)⁻¹ * h1

/-- Neither sign of `X⁶ - 100X⁴ + 6000X² ± 32000X + 40000` has a rational root (checked mod 7). -/
private lemma no_rat_root_sextic (q : ℚ) (s : ℤ) (hs : s = -32000 ∨ s = 32000) :
    q ^ 6 - 100 * q ^ 4 + 6000 * q ^ 2 + (s : ℚ) * q + 40000 ≠ 0 := by
  intro hzero
  let P : ℤ[X] := X ^ 6 - C 100 * X ^ 4 + C 6000 * X ^ 2 + C s * X + C 40000
  have hP_monic : P.Monic := by
    unfold P
    have hrew : (X ^ 6 - C 100 * X ^ 4 + C 6000 * X ^ 2 + C s * X + C 40000 : ℤ[X]) =
        X ^ 6 + (-C 100 * X ^ 4 + C 6000 * X ^ 2 + C s * X + C 40000) := by ring
    rw [hrew]
    refine (monic_X_pow 6).add_of_left ?_
    rw [degree_X_pow]
    have h4 : (-C (100 : ℤ) * X ^ 4).degree ≤ (4 : WithBot ℕ) := by
      rw [neg_mul, degree_neg]
      exact le_trans (degree_mul_le _ _) (by rw [degree_X_pow]; exact add_le_add degree_C_le le_rfl)
    have h2 : (C (6000 : ℤ) * X ^ 2).degree ≤ (2 : WithBot ℕ) :=
      le_trans (degree_mul_le _ _) (by rw [degree_X_pow]; exact add_le_add degree_C_le le_rfl)
    have h1 : (C s * X).degree ≤ (1 : WithBot ℕ) :=
      le_trans (degree_mul_le _ _) (by rw [degree_X]; exact add_le_add degree_C_le le_rfl)
    have h0 : (C (40000 : ℤ)).degree ≤ (0 : WithBot ℕ) := degree_C_le
    calc (-C (100 : ℤ) * X ^ 4 + C 6000 * X ^ 2 + C s * X + C 40000).degree
        ≤ max (max (max (4 : WithBot ℕ) (2 : WithBot ℕ)) (1 : WithBot ℕ)) (0 : WithBot ℕ) :=
          le_trans (degree_add_le _ _) (max_le_max
            (le_trans (degree_add_le _ _) (max_le_max
              (le_trans (degree_add_le _ _) (max_le_max h4 h2)) h1)) h0)
      _ < (6 : WithBot ℕ) := by decide
  have haev : Polynomial.aeval q P = 0 := by
    dsimp only [P]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    simp only [eq_intCast, Int.cast_ofNat]
    exact hzero
  obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hP_monic haev
  have hm_eq : (m : ℚ) = q := hm
  rw [← hm_eq] at hzero
  have hz_int : m ^ 6 - 100 * m ^ 4 + 6000 * m ^ 2 + s * m + 40000 = 0 := by
    exact_mod_cast hzero
  have hz_mod7 := congrArg (Int.castRingHom (ZMod 7)) hz_int
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat] at hz_mod7
  let z : ZMod 7 := (Int.castRingHom (ZMod 7)) m
  rcases hs with rfl | rfl
  · have hs7 : (Int.castRingHom (ZMod 7)) (-32000 : ℤ) = (4 : ZMod 7) := by decide
    rw [hs7] at hz_mod7
    have hbad : ∀ x : ZMod 7, x ^ 6 - 100 * x ^ 4 + 6000 * x ^ 2 + 4 * x + 40000 ≠ 0 := by decide
    exact hbad z hz_mod7
  · have hs7 : (Int.castRingHom (ZMod 7)) (32000 : ℤ) = (3 : ZMod 7) := by decide
    rw [hs7] at hz_mod7
    have hbad : ∀ x : ZMod 7, x ^ 6 - 100 * x ^ 4 + 6000 * x ^ 2 + 3 * x + 40000 ≠ 0 := by decide
    exact hbad z hz_mod7

/-- `A₅` is realizable as a Galois group over `ℚ` via the splitting field of `X⁵ + 20X + 16`. -/
private lemma realizable_A5 : InverseGalois.IsRealizable ℚ A5 := by
  let _ : Algebra ℚ fQ.SplittingField := Polynomial.SplittingField.instAlgebra_1 fQ
  have : IsGalois ℚ fQ.SplittingField := IsGalois.of_separable_splitting_field fQ_separable
  let fL : fQ.SplittingField[X] := fQ.map (algebraMap ℚ fQ.SplittingField)
  have hfL_monic : fL.Monic := fQ_monic.map _
  have hfL_deg : fL.natDegree = 5 := by rw [fQ_monic.natDegree_map, fQ_natDegree]
  have hfL_splits : fL.Splits := Polynomial.SplittingField.splits fQ
  have hfL_sep : fL.Separable := fQ_separable.map
  have hfL_eq : fL = X ^ 5 + C (20 : fQ.SplittingField) * X + C 16 := by
    have hmap : fL = (X ^ 5 + C (20 : ℚ) * X + C 16).map (algebraMap ℚ fQ.SplittingField) :=
      congrArg (Polynomial.map (algebraMap ℚ fQ.SplittingField)) fQ_eq
    rw [hmap]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C]
    simp only [map_ofNat]
  have hfL_prod : fL = (fL.roots.map fun a => X - C a).prod :=
    hfL_splits.eq_prod_roots_of_monic hfL_monic
  have hcard_roots : fL.roots.card = 5 := by
    rw [← hfL_deg]
    exact hfL_splits.natDegree_eq_card_roots.symm
  have hnodup_roots : fL.roots.Nodup := Polynomial.nodup_roots hfL_sep
  obtain ⟨l, hl⟩ := Quotient.exists_rep fL.roots
  have hl' : (l : Multiset fQ.SplittingField) = fL.roots := hl
  have hl_len : l.length = 5 := by
    have : (l : Multiset fQ.SplittingField).card = 5 := by rw [hl', hcard_roots]
    simpa using this
  have hl_nodup : l.Nodup := by
    have : (l : Multiset fQ.SplittingField).Nodup := by rw [hl']; exact hnodup_roots
    simpa using this
  let r : Fin 5 → fQ.SplittingField := fun i => l.get ⟨i.1, by omega⟩
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hidx := (List.nodup_iff_injective_get.mp hl_nodup) hij
    exact Fin.ext (congrArg (fun k : Fin l.length => k.1) hidx)
  have hl_eq : l = [r 0, r 1, r 2, r 3, r 4] := by
    apply List.ext_get (by simp [hl_len])
    intro n h1 h2
    rw [hl_len] at h1
    interval_cases n <;> rfl
  have hfL_fact : fL = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) := by
    rw [hfL_prod, ← hl']
    change (List.map (fun a => X - C a) l).prod = _
    rw [hl_eq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hf_eq_fact : X ^ 5 + C (20 : fQ.SplittingField) * X + C 16 =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) :=
    hfL_eq.symm.trans hfL_fact
  obtain ⟨_, _, _, _, he5⟩ := quintic_vieta r hf_eq_fact
  have hvander_sq : vander5 r ^ 2 = 32000 ^ 2 := quintic_disc_sq r hf_eq_fact he5
  have hvander_pm : vander5 r = 32000 ∨ vander5 r = -32000 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hvander_sq
  have hvander_ne : vander5 r ≠ 0 := by
    rcases hvander_pm with h | h <;> rw [h] <;> norm_num
  have hr_rootSet : ∀ y : fQ.SplittingField, y ∈ fQ.rootSet fQ.SplittingField ↔ ∃ i : Fin 5, r i = y := by
    intro y
    rw [Polynomial.mem_rootSet_of_ne fQ_monic.ne_zero]
    change Polynomial.aeval y fQ = 0 ↔ _
    have haev : Polynomial.aeval y fQ = fL.eval y := by
      dsimp only [fL]; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [haev, hfL_fact]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h
      rcases h with ((((h0 | h1) | h2) | h3) | h4)
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h2.symm⟩
      · exact ⟨3, h3.symm⟩
      · exact ⟨4, h4.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  have hσ_maps : ∀ (σ : fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) (i : Fin 5), ∃! j : Fin 5, r j = σ (r i) := by
    intro σ i
    have hmem : σ (r i) ∈ fQ.rootSet fQ.SplittingField := by
      have hi : r i ∈ fQ.rootSet fQ.SplittingField := (hr_rootSet (r i)).mpr ⟨i, rfl⟩
      rw [Polynomial.mem_rootSet_of_ne fQ_monic.ne_zero] at hi ⊢
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hi, map_zero]
    obtain ⟨j, hj⟩ := (hr_rootSet (σ (r i))).mp hmem
    exact ⟨j, hj, fun j' hj' => hr_inj (hj'.trans hj.symm)⟩
  let galFun : (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) → Equiv.Perm (Fin 5) := fun σ =>
    { toFun := fun i => (hσ_maps σ i).choose
      invFun := fun i => (hσ_maps σ.symm i).choose
      left_inv := fun i => hr_inj (by
        dsimp only
        rw [(hσ_maps σ.symm _).choose_spec.1, (hσ_maps σ i).choose_spec.1, σ.symm_apply_apply])
      right_inv := fun i => hr_inj (by
        dsimp only
        rw [(hσ_maps σ _).choose_spec.1, (hσ_maps σ.symm i).choose_spec.1, σ.apply_symm_apply]) }
  have hgalFun_spec : ∀ (σ : fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) (i : Fin 5), r (galFun σ i) = σ (r i) :=
    fun σ i => (hσ_maps σ i).choose_spec.1
  let galPerm0 : (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) →* Equiv.Perm (Fin 5) :=
    { toFun := galFun
      map_one' := Equiv.ext fun i => hr_inj (by rw [hgalFun_spec 1 i]; rfl)
      map_mul' := fun σ τ => Equiv.ext fun i => hr_inj (by
        rw [hgalFun_spec (σ * τ) i, Equiv.Perm.coe_mul, Function.comp_apply,
          hgalFun_spec σ, hgalFun_spec τ]; rfl) }
  have hgalPerm0_inj : Function.Injective galPerm0 := by
    intro σ τ hst
    apply AlgEquiv.ext
    intro y
    have hadj : y ∈ Algebra.adjoin ℚ (fQ.rootSet fQ.SplittingField) := by
      rw [Polynomial.SplittingField.adjoin_rootSet fQ]; exact Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hadj
    · intro z hz
      obtain ⟨i, rfl⟩ := (hr_rootSet z).mp hz
      rw [← hgalFun_spec σ i, ← hgalFun_spec τ i]
      exact congrArg (fun p : Equiv.Perm (Fin 5) => r (p i)) hst
    · intro q; rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  have hgalPerm0_A5 : ∀ σ : fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField, galPerm0 σ ∈ A5 := by
    intro σ
    have hfix : σ (vander5 r) = vander5 r := by
      rcases hvander_pm with h | h
      · rw [h, map_ofNat]
      · rw [h, map_neg, map_ofNat]
    have hact : σ (vander5 r) = vander5 (r ∘ galPerm0 σ) := by
      unfold vander5
      simp only [map_mul, map_sub, Function.comp_apply]
      have hs : ∀ i : Fin 5, r (galPerm0 σ i) = σ (r i) := fun i => hgalFun_spec σ i
      simp only [hs]
    rw [hact, vander5_comp_perm r (galPerm0 σ)] at hfix
    have hcast : ((Equiv.Perm.sign (galPerm0 σ) : ℤ) : fQ.SplittingField) = 1 :=
      mul_right_cancel₀ hvander_ne (by rw [hfix, one_mul])
    change Equiv.Perm.sign (galPerm0 σ) = 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign (galPerm0 σ)) with hs | hs
    · exact hs
    · exfalso; rw [hs] at hcast; norm_num at hcast
  let galPerm : (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) →* A5 := galPerm0.codRestrict A5 hgalPerm0_A5
  have hgalPerm_inj : Function.Injective galPerm := fun σ τ h =>
    hgalPerm0_inj (congrArg Subtype.val h)
  have h5_dvd_gal : 5 ∣ Nat.card galPerm.range := by
    have hcard_eq : Nat.card galPerm.range = Nat.card (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) :=
      (Nat.card_congr (Equiv.ofInjective galPerm hgalPerm_inj)).symm
    rw [hcard_eq, IsGalois.card_aut_eq_finrank ℚ fQ.SplittingField]
    have hr0_aev : Polynomial.aeval (r 0) fQ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      change fL.eval (r 0) = 0
      rw [hfL_fact]
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    have hr0_int : IsIntegral ℚ (r 0) := ⟨fQ, fQ_monic, hr0_aev⟩
    have hminp : minpoly ℚ (r 0) = fQ :=
      (minpoly.eq_of_irreducible_of_monic fQ_irreducible hr0_aev fQ_monic).symm
    have hfin5 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({r 0} : Set fQ.SplittingField)) = 5 := by
      rw [IntermediateField.adjoin.finrank hr0_int, hminp, fQ_natDegree]
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({r 0} : Set fQ.SplittingField)) fQ.SplittingField
    rw [hfin5] at hmul
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({r 0} : Set fQ.SplittingField)) fQ.SplittingField, hmul.symm⟩
  have hgalPerm_top : galPerm.range = ⊤ := by
    by_contra hne_top
    obtain ⟨g, hg⟩ := subgroup_A5_of_five_dvd galPerm.range h5_dvd_gal hne_top
    let x : Fin 5 → fQ.SplittingField := fun i => r (g⁻¹.1 i)
    have hpoly_x : X ^ 5 + C (20 : fQ.SplittingField) * X + C 16 =
        (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3)) * (X - C (x 4)) := by
      rw [hf_eq_fact]
      have hprod_eq : (∏ i : Fin 5, (X - C (x i))) = ∏ i : Fin 5, (X - C (r i)) :=
        Equiv.prod_comp g⁻¹.1 (fun i => X - C (r i))
      simpa only [Fin.prod_univ_five] using hprod_eq.symm
    obtain ⟨hxe1, hxe2, hxe3, hxe4, _⟩ := quintic_vieta x hpoly_x
    have hvx : vander5 x = vander5 r := by
      change vander5 (r ∘ g⁻¹.1) = vander5 r
      rw [vander5_comp_perm r g⁻¹.1]
      have hsg : Equiv.Perm.sign g⁻¹.1 = 1 := g⁻¹.2
      rw [hsg]; norm_num
    let α : fQ.SplittingField := x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0
    have hα_fix : ∀ σ : fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField, σ α = α := by
      intro σ
      set τ : A5 := g * galPerm σ * g⁻¹
      have hσx : ∀ i : Fin 5, σ (x i) = x (τ.1 i) := fun i => by
        dsimp only [x, τ]
        rw [← hgalFun_spec σ (g⁻¹.1 i)]
        congr 1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rfl
      have hα_sum : α = ∑ i : Fin 5, x i * x (i + 1) := by
        rw [Fin.sum_univ_five]; dsimp only [α]; rfl
      rw [hα_sum, map_sum]
      have hterm : ∀ i : Fin 5, σ (x i * x (i + 1)) = x (τ.1 i) * x (τ.1 (i + 1)) := fun i => by
        rw [map_mul, hσx i, hσx (i + 1)]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rcases hg (galPerm σ) ⟨σ, rfl⟩ with hplus | hminus
      · rw [Finset.sum_congr rfl (fun i _ => by rw [hplus i])]
        exact Equiv.sum_comp τ.1 (fun j : Fin 5 => x j * x (j + 1))
      · have hrew : ∀ i : Fin 5, x (τ.1 i) * x (τ.1 (i + 1)) = x (τ.1 i - 1) * x ((τ.1 i - 1) + 1) :=
          fun i => by rw [hminus i, sub_add_cancel, mul_comm]
        rw [Finset.sum_congr rfl (fun i _ => hrew i)]
        let e' : Fin 5 ≃ Fin 5 := τ.1.trans (Equiv.subRight (1 : Fin 5))
        exact Equiv.sum_comp e' (fun j : Fin 5 => x j * x (j + 1))
    have hα_bot : α ∈ (⊥ : IntermediateField ℚ fQ.SplittingField) := (IsGalois.mem_bot_iff_fixed α).mpr hα_fix
    obtain ⟨q, hq_eq⟩ := IntermediateField.mem_bot.mp hα_bot
    have hres := bring_jerrard_resolvent x hxe1 hxe2 hxe3 hxe4
    change α ^ 6 - 100 * α ^ 4 + 6000 * α ^ 2 + 40000 = vander5 x * α at hres
    rw [hvx, ← hq_eq] at hres
    rcases hvander_pm with h32 | h32
    · refine no_rat_root_sextic q (-32000) (Or.inl rfl) ?_
      apply (algebraMap ℚ fQ.SplittingField).injective
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_zero,
        Int.cast_neg, Int.cast_ofNat]
      rw [h32] at hres; linear_combination hres
    · refine no_rat_root_sextic q 32000 (Or.inr rfl) ?_
      apply (algebraMap ℚ fQ.SplittingField).injective
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, Int.cast_ofNat]
      rw [h32] at hres; linear_combination hres
  have hgalPerm_surj : Function.Surjective galPerm := fun y => by
    have hy : y ∈ galPerm.range := hgalPerm_top ▸ Subgroup.mem_top y
    exact hy
  let e : A5 ≃* (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField) := (MulEquiv.ofBijective galPerm ⟨hgalPerm_inj, hgalPerm_surj⟩).symm
  exact ⟨⟨{ L := fQ.SplittingField
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := inferInstance
            iso := e }⟩⟩

end InverseGaloisLe100H1Aux

/-- Solution to `InverseGalois.inverse_galois_problem.R1.H2.R1.H2.R2.H2.R1.H1`. -/
theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro G _ _ hle hns
  obtain ⟨eGA⟩ := InverseGaloisLe100H1Aux.iso_A5_of_nonSolvable_le_100 hle hns
  obtain ⟨rA5⟩ := InverseGaloisLe100H1Aux.realizable_A5.exists_realization
  have hReal : InverseGalois.IsRealizable ℚ G :=
    ⟨⟨{ L := rA5.L
        to_field := rA5.to_field
        to_algebra := rA5.to_algebra
        to_isGalois := rA5.to_isGalois
        iso := eGA.trans rA5.iso }⟩⟩
  exact ⟨G, inferInstance, inferInstance, hReal, MonoidHom.id G, Function.surjective_id⟩



