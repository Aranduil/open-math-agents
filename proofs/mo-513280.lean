import OMAStatements.S_mo_513280
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Function

/-!
# Strength of the (un)countability of the reals

Affirmative solution to MathOverflow question 513280 (posed by Sam Sanders): in Kohlenbach's
higher-order reverse mathematics, `ACA_0^ω + ¬NIN` is a conservative extension of `ACA_0` for all
sentences of second-order arithmetic `L_2`.

## Proof overview

1. **Countable `L_2` Henkin completeness** (`l2_countable_completeness`): if `ACA_0 ⊬ φ`, then
   `ACA_0 ∪ {¬φ}` has a countable two-sorted model `ℬ = (M, sets)`.
2. **Diffeological / plot finite-type expansion** (`PlotObj`, `plot_models_rca0`,
   `plot_models_exists2`): we expand `ℬ` to a finite-type structure whose type-`0` carrier is `M`
   with plots `InM1 ℬ = {f : M → M | graph(f) ∈ sets}` (countable), and whose arrow types consist
   of plot-preserving maps with curried plot-preserving families as plots. Using Cantor pairing,
   Bézout's identity, and Gödel's `β`-function inside `ℬ`, this structure validates all of
   `RCA_0^ω` (including `R_0`, full extensionality, `QF-IND`, and `QF-AC^{1,0}`) together with
   Kleene's quantifier `(∃^2)`.
3. **Validation of `¬NIN`** (`exists_plot_injection`, `plot_models_notNin`): enumerating the
   countably many coded functions `InM1 ℬ` and iteratively merging slices by parity yields a
   plot-preserving injection `Y_0 : (ℕ → ℕ) → ℕ`; composing `Y_0` with the plot-preserving
   Dedekind lower-cut operator yields an `=_ℝ`-extensional type-`2` injection `ℝ → ℕ`. By
   soundness (`plot_sound`) and `L_2`-satisfaction agreement (`embedL2Formula_sat`),
   `ACA_0^ω + ¬NIN ⊬ embedL2 φ`.
4. **Syntactic embedding** (`aca0_embeds_aca0Omega`): every `L_2`-derivation from `ACA_0` (including
   full arithmetical comprehension with free number and set parameters) translates to an
   `L_ω`-derivation from `ACA_0^ω + ¬NIN`.
-/

namespace Mathoverflow513280

open OMA.S_mo_513280

/-! ### Part 1: Two-sorted semantics and countable Henkin completeness for `L_2` -/

private structure L2Struct where
  M : Type
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  lt : M → M → Prop
  sets : Set (Set M)

private def l2Eval (𝔄 : L2Struct) {m : ℕ} (a : Fin m → 𝔄.M) : L2Term m → 𝔄.M
  | .var i => a i
  | .zero => 𝔄.zero
  | .one => 𝔄.one
  | .add s t => 𝔄.add (l2Eval 𝔄 a s) (l2Eval 𝔄 a t)
  | .mul s t => 𝔄.mul (l2Eval 𝔄 a s) (l2Eval 𝔄 a t)

private def l2Sat (𝔄 : L2Struct) :
    {m k : ℕ} → (Fin m → 𝔄.M) → (Fin k → 𝔄.sets) → L2Formula m k → Prop
  | _, _, _, _, .falsum => False
  | _, _, a, _, .eq s t => l2Eval 𝔄 a s = l2Eval 𝔄 a t
  | _, _, a, _, .lt s t => 𝔄.lt (l2Eval 𝔄 a s) (l2Eval 𝔄 a t)
  | _, _, a, A, .mem t X => l2Eval 𝔄 a t ∈ (A X).1
  | _, _, a, A, .imp φ ψ => l2Sat 𝔄 a A φ → l2Sat 𝔄 a A ψ
  | _, _, a, A, .allNat φ => ∀ x : 𝔄.M, l2Sat 𝔄 (Fin.cases x a) A φ
  | _, _, a, A, .allSet φ => ∀ X : 𝔄.sets, l2Sat 𝔄 a (Fin.cases X A) φ

private lemma l2Eval_rename (𝔄 : L2Struct) {m m' : ℕ} (ξ : Fin m → Fin m')
    (a : Fin m' → 𝔄.M) (t : L2Term m) :
    l2Eval 𝔄 a (t.rename ξ) = l2Eval 𝔄 (a ∘ ξ) t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add _ _ ih1 ih2 => simp [L2Term.rename, l2Eval, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [L2Term.rename, l2Eval, ih1, ih2]

private lemma l2Sat_rename (𝔄 : L2Struct) :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k')
      (a : Fin m' → 𝔄.M) (A : Fin k' → 𝔄.sets) (φ : L2Formula m k),
      l2Sat 𝔄 a A (φ.rename ξ ζ) ↔ l2Sat 𝔄 (a ∘ ξ) (A ∘ ζ) φ
  | _, _, _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, _, _, ξ, _, a, _, .eq s t => by
      simp [L2Formula.rename, l2Sat, l2Eval_rename]
  | _, _, _, _, ξ, _, a, _, .lt s t => by
      simp [L2Formula.rename, l2Sat, l2Eval_rename]
  | _, _, _, _, ξ, ζ, a, A, .mem t X => by
      simp [L2Formula.rename, l2Sat, l2Eval_rename]
  | _, _, _, _, ξ, ζ, a, A, .imp φ ψ => by
      simp [L2Formula.rename, l2Sat, l2Sat_rename 𝔄 ξ ζ a A φ, l2Sat_rename 𝔄 ξ ζ a A ψ]
  | _, _, _, _, ξ, ζ, a, A, .allNat φ => by
      refine forall_congr' fun x => (l2Sat_rename 𝔄 (finLift ξ) ζ (Fin.cases x a) A φ).trans ?_
      have h : (Fin.cases x a : Fin _ → 𝔄.M) ∘ finLift ξ = Fin.cases x (a ∘ ξ) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [h]
  | _, _, _, _, ξ, ζ, a, A, .allSet φ => by
      refine forall_congr' fun X => (l2Sat_rename 𝔄 ξ (finLift ζ) a (Fin.cases X A) φ).trans ?_
      have h : (Fin.cases X A : Fin _ → 𝔄.sets) ∘ finLift ζ = Fin.cases X (A ∘ ζ) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [h]

private lemma l2Sat_closeNat (𝔄 : L2Struct) :
    ∀ {m k : ℕ} (φ : L2Formula m k) (A : Fin k → 𝔄.sets),
      l2Sat 𝔄 Fin.elim0 A (l2CloseNat φ) ↔ ∀ a : Fin m → 𝔄.M, l2Sat 𝔄 a A φ
  | 0, _, φ, A =>
      ⟨fun h a => by rw [show a = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | m + 1, _, φ, A => by
      rw [l2CloseNat, l2Sat_closeNat 𝔄 (.allNat φ) A]
      constructor
      · intro h a
        have h0 := h (fun i => a i.succ) (a 0)
        have ea : (Fin.cases (a 0) (fun i => a i.succ) : Fin (m + 1) → 𝔄.M) = a :=
          funext (Fin.cases rfl (fun _ => rfl))
        rwa [ea] at h0
      · intro h a x; exact h (Fin.cases x a)

private lemma l2Sat_closeSet (𝔄 : L2Struct) :
    ∀ {k : ℕ} (φ : L2Formula 0 k),
      l2Sat 𝔄 Fin.elim0 Fin.elim0 (l2CloseSet φ) ↔ ∀ A : Fin k → 𝔄.sets, l2Sat 𝔄 Fin.elim0 A φ
  | 0, φ =>
      ⟨fun h A => by rw [show A = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, φ => by
      rw [l2CloseSet, l2Sat_closeSet 𝔄 (.allSet φ)]
      constructor
      · intro h A
        have h0 := h (fun i => A i.succ) (A 0)
        have eA : (Fin.cases (A 0) (fun i => A i.succ) : Fin (k + 1) → 𝔄.sets) = A :=
          funext (Fin.cases rfl (fun _ => rfl))
        rwa [eA] at h0
      · intro h A X; exact h (Fin.cases X A)

/-! #### Syntactic renaming/weakening lemmas for `L2Derives` -/

private lemma finLift_id {m : ℕ} : (finLift (id : Fin m → Fin m)) = id := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

private lemma finLift_comp {m₁ m₂ m₃ : ℕ} (g : Fin m₂ → Fin m₃) (f : Fin m₁ → Fin m₂) :
    finLift (g ∘ f) = finLift g ∘ finLift f := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

private lemma l2Term_rename_id {m : ℕ} (t : L2Term m) : t.rename id = t := by
  induction t <;> simp [L2Term.rename, *]

private lemma l2Term_rename_comp {m₁ m₂ m₃ : ℕ} (g : Fin m₂ → Fin m₃) (f : Fin m₁ → Fin m₂)
    (t : L2Term m₁) : (t.rename f).rename g = t.rename (g ∘ f) := by
  induction t <;> simp [L2Term.rename, *]

private lemma l2Term_rename_subst {m₁ m₂ m₃ : ℕ} (θ : Fin m₁ → L2Term m₂) (g : Fin m₂ → Fin m₃)
    (t : L2Term m₁) : (t.subst θ).rename g = t.subst (fun i => (θ i).rename g) := by
  induction t <;> simp [L2Term.subst, L2Term.rename, *]

private lemma l2Term_subst_rename {m₁ m₂ m₃ : ℕ} (f : Fin m₁ → Fin m₂) (θ : Fin m₂ → L2Term m₃)
    (t : L2Term m₁) : (t.rename f).subst θ = t.subst (θ ∘ f) := by
  induction t <;> simp [L2Term.subst, L2Term.rename, *]

private lemma l2Term_subst_var {m : ℕ} (t : L2Term m) : t.subst L2Term.var = t := by
  induction t <;> simp [L2Term.subst, *]

private lemma l2Formula_rename_id : ∀ {m k : ℕ} (φ : L2Formula m k), φ.rename id id = φ
  | _, _, .falsum => rfl
  | _, _, .eq s t => by simp [L2Formula.rename, l2Term_rename_id]
  | _, _, .lt s t => by simp [L2Formula.rename, l2Term_rename_id]
  | _, _, .mem t X => by simp [L2Formula.rename, l2Term_rename_id]
  | _, _, .imp φ ψ => by
      simp [L2Formula.rename, l2Formula_rename_id φ, l2Formula_rename_id ψ]
  | _, _, .allNat φ => by simp [L2Formula.rename, finLift_id, l2Formula_rename_id φ]
  | _, _, .allSet φ => by simp [L2Formula.rename, finLift_id, l2Formula_rename_id φ]

private lemma l2Formula_rename_comp :
    ∀ {m₁ m₂ m₃ k₁ k₂ k₃ : ℕ} (g : Fin m₂ → Fin m₃) (f : Fin m₁ → Fin m₂)
      (η : Fin k₂ → Fin k₃) (ζ : Fin k₁ → Fin k₂) (φ : L2Formula m₁ k₁),
      (φ.rename f ζ).rename g η = φ.rename (g ∘ f) (η ∘ ζ)
  | _, _, _, _, _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, _, g, f, _, _, .eq s t => by simp [L2Formula.rename, l2Term_rename_comp]
  | _, _, _, _, _, _, g, f, _, _, .lt s t => by simp [L2Formula.rename, l2Term_rename_comp]
  | _, _, _, _, _, _, g, f, η, ζ, .mem t X => by simp [L2Formula.rename, l2Term_rename_comp]
  | _, _, _, _, _, _, g, f, η, ζ, .imp φ ψ => by
      simp [L2Formula.rename, l2Formula_rename_comp g f η ζ φ, l2Formula_rename_comp g f η ζ ψ]
  | _, _, _, _, _, _, g, f, η, ζ, .allNat φ => by
      simp [L2Formula.rename, l2Formula_rename_comp, finLift_comp]
  | _, _, _, _, _, _, g, f, η, ζ, .allSet φ => by
      simp [L2Formula.rename, l2Formula_rename_comp, finLift_comp]

private lemma l2Formula_rename_substNat :
    ∀ {m₁ m₂ m₃ k₁ k₂ : ℕ} (θ : Fin m₁ → L2Term m₂) (g : Fin m₂ → Fin m₃)
      (η : Fin k₁ → Fin k₂) (φ : L2Formula m₁ k₁),
      (φ.substNat θ).rename g η = (φ.rename id η).substNat (fun i => (θ i).rename g)
  | _, _, _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, θ, g, _, .eq s t => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_rename_subst, l2Term_rename_id]
  | _, _, _, _, _, θ, g, _, .lt s t => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_rename_subst, l2Term_rename_id]
  | _, _, _, _, _, θ, g, η, .mem t X => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_rename_subst, l2Term_rename_id]
  | _, _, _, _, _, θ, g, η, .imp φ ψ => by
      simp [L2Formula.substNat, L2Formula.rename, l2Formula_rename_substNat θ g η φ,
        l2Formula_rename_substNat θ g η ψ]
  | _, _, _, _, _, θ, g, η, .allNat φ => by
      simp only [L2Formula.substNat, L2Formula.rename, finLift_id,
        l2Formula_rename_substNat (l2LiftSub θ) (finLift g) η φ]
      congr 2; funext i; refine Fin.cases rfl (fun j => ?_) i
      simp [l2LiftSub, l2Term_rename_comp]; rfl
  | _, _, _, _, _, θ, g, η, .allSet φ => by
      simp [L2Formula.substNat, L2Formula.rename, l2Formula_rename_substNat θ g (finLift η) φ]

private lemma l2Formula_substNat_rename :
    ∀ {m₁ m₂ m₃ k₁ k₂ : ℕ} (f : Fin m₁ → Fin m₂) (ζ : Fin k₁ → Fin k₂)
      (θ : Fin m₂ → L2Term m₃) (φ : L2Formula m₁ k₁),
      (φ.rename f ζ).substNat θ = (φ.rename id ζ).substNat (θ ∘ f)
  | _, _, _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, f, _, θ, .eq s t => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_subst_rename, l2Term_rename_id]
  | _, _, _, _, _, f, _, θ, .lt s t => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_subst_rename, l2Term_rename_id]
  | _, _, _, _, _, f, ζ, θ, .mem t X => by
      simp [L2Formula.substNat, L2Formula.rename, l2Term_subst_rename, l2Term_rename_id]
  | _, _, _, _, _, f, ζ, θ, .imp φ ψ => by
      simp [L2Formula.substNat, L2Formula.rename, l2Formula_substNat_rename f ζ θ φ,
        l2Formula_substNat_rename f ζ θ ψ]
  | _, _, _, _, _, f, ζ, θ, .allNat φ => by
      simp only [L2Formula.substNat, L2Formula.rename, finLift_id,
        l2Formula_substNat_rename (finLift f) ζ (l2LiftSub θ) φ]
      congr 2; funext i; exact Fin.cases rfl (fun _ => rfl) i
  | _, _, _, _, _, f, ζ, θ, .allSet φ => by
      simp [L2Formula.substNat, L2Formula.rename, l2Formula_substNat_rename f (finLift ζ) θ φ]

private lemma l2Formula_substNat_var :
    ∀ {m k : ℕ} (φ : L2Formula m k), φ.substNat L2Term.var = φ
  | _, _, .falsum => rfl
  | _, _, .eq s t => by simp [L2Formula.substNat, l2Term_subst_var]
  | _, _, .lt s t => by simp [L2Formula.substNat, l2Term_subst_var]
  | _, _, .mem t X => by simp [L2Formula.substNat, l2Term_subst_var]
  | _, _, .imp φ ψ => by
      simp [L2Formula.substNat, l2Formula_substNat_var φ, l2Formula_substNat_var ψ]
  | m, _, .allNat φ => by
      have h : (l2LiftSub (L2Term.var : Fin m → L2Term m)) = L2Term.var := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      simp [L2Formula.substNat, h, l2Formula_substNat_var φ]
  | _, _, .allSet φ => by simp [L2Formula.substNat, l2Formula_substNat_var φ]

private lemma l2Formula_instNat_var {m k : ℕ} (φ : L2Formula (m + 1) k) (c : Fin m) :
    φ.instNat (.var c) = φ.rename (Fin.cases c id) id := by
  have h1 := l2Formula_substNat_rename (Fin.cases c id) (id : Fin k → Fin k)
    (L2Term.var : Fin m → L2Term m) φ
  rw [l2Formula_substNat_var, l2Formula_rename_id] at h1
  refine Eq.trans ?_ h1.symm
  unfold L2Formula.instNat; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

private lemma l2Formula_rename_instNat {m m' k k' : ℕ} (φ : L2Formula (m + 1) k) (u : L2Term m)
    (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') :
    (φ.instNat u).rename ξ ζ = (φ.rename (finLift ξ) ζ).instNat (u.rename ξ) := by
  unfold L2Formula.instNat
  rw [l2Formula_rename_substNat, l2Formula_substNat_rename (finLift ξ)]
  exact congrArg (fun θ : Fin (m + 1) → L2Term m' => (φ.rename id ζ).substNat θ)
    (funext (Fin.cases rfl (fun _ => rfl)))

private lemma l2Formula_rename_instSet {m m' k k' : ℕ} (φ : L2Formula m (k + 1)) (X : Fin k)
    (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') :
    (φ.instSet X).rename ξ ζ = (φ.rename ξ (finLift ζ)).instSet (ζ X) := by
  simp only [L2Formula.instSet, l2Formula_rename_comp]
  congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

private lemma l2Derives_rename {T : Set L2Sentence} {m k : ℕ} {Δ : List (L2Formula m k)}
    {φ : L2Formula m k} (h : L2Derives T Δ φ) :
    ∀ {m' k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k'),
      L2Derives T (Δ.map (L2Formula.rename ξ ζ)) (φ.rename ξ ζ) := by
  induction h with
  | hyp hmem =>
      intro _ _ ξ ζ; exact .hyp (List.mem_map_of_mem hmem)
  | ax hax =>
      intro _ _ ξ ζ
      have e1 : (Fin.elim0 : Fin 0 → _) = ξ ∘ Fin.elim0 := funext fun i => i.elim0
      have e2 : (Fin.elim0 : Fin 0 → _) = ζ ∘ Fin.elim0 := funext fun i => i.elim0
      rw [l2Formula_rename_comp, ← e1, ← e2]; exact .ax hax
  | impI _ ih => intro _ _ ξ ζ; exact .impI (ih ξ ζ)
  | impE _ _ ih1 ih2 => intro _ _ ξ ζ; exact .impE (ih1 ξ ζ) (ih2 ξ ζ)
  | dne _ ih => intro _ _ ξ ζ; exact .dne (ih ξ ζ)
  | allNatI _ ih =>
      intro _ _ ξ ζ; apply L2Derives.allNatI
      have := ih (finLift ξ) ζ
      convert this using 1
      simp only [List.map_map, Function.comp_def, L2Formula.wkNat, l2Formula_rename_comp]; rfl
  | allNatE u _ ih =>
      intro _ _ ξ ζ; rw [l2Formula_rename_instNat]; exact .allNatE (u.rename ξ) (ih ξ ζ)
  | allSetI _ ih =>
      intro _ _ ξ ζ; apply L2Derives.allSetI
      have := ih ξ (finLift ζ)
      convert this using 1
      simp only [List.map_map, Function.comp_def, L2Formula.wkSet, l2Formula_rename_comp]; rfl
  | allSetE X _ ih =>
      intro _ _ ξ ζ; rw [l2Formula_rename_instSet]; exact .allSetE (ζ X) (ih ξ ζ)
  | eqRefl t => intro _ _ ξ ζ; exact .eqRefl (t.rename ξ)
  | eqSubst ψ _ _ ih1 ih2 =>
      intro _ _ ξ ζ; rw [l2Formula_rename_instNat]
      have h2 := ih2 ξ ζ; rw [l2Formula_rename_instNat] at h2
      exact .eqSubst (ψ.rename (finLift ξ) ζ) (ih1 ξ ζ) h2

private lemma l2Derives_weaken {T : Set L2Sentence} {m k : ℕ} {Δ Δ' : List (L2Formula m k)}
    {φ : L2Formula m k} (h : L2Derives T Δ φ) (hsub : ∀ ψ ∈ Δ, ψ ∈ Δ') :
    L2Derives T Δ' φ := by
  induction h with
  | hyp hm => exact .hyp (hsub _ hm)
  | ax ha => exact .ax ha
  | impI _ ih =>
      exact .impI (ih fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub _ h))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | dne _ ih => exact .dne (ih hsub)
  | allNatI _ ih =>
      exact .allNatI (ih fun _ h => by
        rcases List.mem_map.mp h with ⟨θ, hθ, rfl⟩; exact List.mem_map_of_mem (hsub θ hθ))
  | allNatE u _ ih => exact .allNatE u (ih hsub)
  | allSetI _ ih =>
      exact .allSetI (ih fun _ h => by
        rcases List.mem_map.mp h with ⟨θ, hθ, rfl⟩; exact List.mem_map_of_mem (hsub θ hθ))
  | allSetE X _ ih => exact .allSetE X (ih hsub)
  | eqRefl t => exact .eqRefl t
  | eqSubst ψ _ _ ih1 ih2 => exact .eqSubst ψ (ih1 hsub) (ih2 hsub)

private lemma l2Derives_cut {T : Set L2Sentence} {m k : ℕ} {Δ : List (L2Formula m k)}
    {φ ψ : L2Formula m k} (h1 : L2Derives T Δ φ) (h2 : L2Derives T (φ :: Δ) ψ) :
    L2Derives T Δ ψ := .impE (.impI h2) h1

private lemma l2Derives_exfalso {T : Set L2Sentence} {m k : ℕ} {Δ : List (L2Formula m k)}
    {φ : L2Formula m k} (h : L2Derives T Δ .falsum) : L2Derives T Δ φ :=
  .dne (.impI (l2Derives_weaken h fun _ hm => List.mem_cons_of_mem _ hm))

/-! #### Countability of `L_2` formulas and Henkin construction -/

private def encTerm {m : ℕ} : L2Term m → ℕ
  | .var i => Nat.pair 0 i.1
  | .zero => Nat.pair 1 0
  | .one => Nat.pair 2 0
  | .add s t => Nat.pair 3 (Nat.pair (encTerm s) (encTerm t))
  | .mul s t => Nat.pair 4 (Nat.pair (encTerm s) (encTerm t))

private lemma encTerm_inj {m : ℕ} : Function.Injective (encTerm (m := m)) := by
  intro a; induction a with
  | var i =>
      intro b h; cases b <;> simp [encTerm, Nat.pair_eq_pair] at h; exact congrArg _ (Fin.ext h)
  | zero => intro b h; cases b <;> simp [encTerm, Nat.pair_eq_pair] at h; rfl
  | one => intro b h; cases b <;> simp [encTerm, Nat.pair_eq_pair] at h; rfl
  | add s t ihs iht =>
      intro b h; cases b <;> simp [encTerm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (ihs h.1) (iht h.2)
  | mul s t ihs iht =>
      intro b h; cases b <;> simp [encTerm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (ihs h.1) (iht h.2)

private def encForm : {m k : ℕ} → L2Formula m k → ℕ
  | _, _, .falsum => Nat.pair 0 0
  | _, _, .eq s t => Nat.pair 1 (Nat.pair (encTerm s) (encTerm t))
  | _, _, .lt s t => Nat.pair 2 (Nat.pair (encTerm s) (encTerm t))
  | _, _, .mem t X => Nat.pair 3 (Nat.pair (encTerm t) X.1)
  | _, _, .imp φ ψ => Nat.pair 4 (Nat.pair (encForm φ) (encForm ψ))
  | _, _, .allNat φ => Nat.pair 5 (encForm φ)
  | _, _, .allSet φ => Nat.pair 6 (encForm φ)

private lemma encForm_inj {m k : ℕ} : Function.Injective (encForm (m := m) (k := k)) := by
  intro a; induction a with
  | falsum => intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h; rfl
  | eq s t =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (encTerm_inj h.1) (encTerm_inj h.2)
  | lt s t =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (encTerm_inj h.1) (encTerm_inj h.2)
  | mem t X =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (encTerm_inj h.1) (Fin.ext h.2)
  | imp φ ψ ih1 ih2 =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h
      exact congrArg₂ _ (ih1 h.1) (ih2 h.2)
  | allNat φ ih =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h; exact congrArg _ (ih h)
  | allSet φ ih =>
      intro b h; cases b <;> simp [encForm, Nat.pair_eq_pair] at h; exact congrArg _ (ih h)

private abbrev PackedL2 := Σ (m k : ℕ), L2Formula m k

private lemma countable_packedL2 : Countable PackedL2 := by
  refine Function.Injective.countable
    (f := fun p : PackedL2 => Nat.pair p.1 (Nat.pair p.2.1 (encForm p.2.2))) ?_
  rintro ⟨m₁, k₁, φ₁⟩ ⟨m₂, k₂, φ₂⟩ h
  simp only [Nat.pair_eq_pair] at h
  rcases h with ⟨rfl, rfl, h⟩
  exact congrArg (fun ψ : L2Formula m₁ k₁ => (⟨m₁, k₁, ψ⟩ : PackedL2)) (encForm_inj h)

private structure HenkinState (T : Set L2Sentence) where
  m : ℕ
  k : ℕ
  ctx : List (L2Formula (m + 1) (k + 1))
  cons : ¬ L2Derives T ctx .falsum

private def retractFin {a b : ℕ} (_ : a + 1 ≤ b + 1) (j : Fin (b + 1)) : Fin (a + 1) :=
  if hj : j.1 < a + 1 then ⟨j.1, hj⟩ else 0

private lemma retractFin_comp {a b : ℕ} (h : a + 1 ≤ b + 1) :
    retractFin h ∘ Fin.castLE h = id :=
  funext fun i => Fin.ext (by simp [retractFin, i.2])

private lemma cons_lift {T : Set L2Sentence} {m m' k k' : ℕ} (hm : m ≤ m') (hk : k ≤ k')
    {Δ : List (L2Formula (m + 1) (k + 1))} (hΔ : ¬ L2Derives T Δ .falsum) :
    ¬ L2Derives T
        (Δ.map (L2Formula.rename (Fin.castLE (Nat.succ_le_succ hm))
          (Fin.castLE (Nat.succ_le_succ hk)))) .falsum := by
  intro h
  have hr := l2Derives_rename h (retractFin (Nat.succ_le_succ hm))
    (retractFin (Nat.succ_le_succ hk))
  refine hΔ ?_
  have hctx : (Δ.map (L2Formula.rename (Fin.castLE (Nat.succ_le_succ hm))
      (Fin.castLE (Nat.succ_le_succ hk)))).map (L2Formula.rename
      (retractFin (Nat.succ_le_succ hm)) (retractFin (Nat.succ_le_succ hk))) = Δ := by
    clear hΔ h hr
    induction Δ with
    | nil => rfl
    | cons α rest ih =>
        simp only [List.map_cons, l2Formula_rename_comp, retractFin_comp, l2Formula_rename_id, ih]
  rwa [hctx] at hr

private lemma cons_witness_nat {T : Set L2Sentence} {m k : ℕ} {Δ : List (L2Formula m k)}
    {ψ : L2Formula (m + 1) k} (hmem : l2Not (.allNat ψ) ∈ Δ) (hΔ : ¬ L2Derives T Δ .falsum) :
    ¬ L2Derives T
        (l2Not (ψ.rename (Fin.cases (Fin.last m) Fin.castSucc) id) ::
          Δ.map (L2Formula.rename Fin.castSucc id)) .falsum := by
  intro h
  have h1 : L2Derives T (Δ.map (L2Formula.rename Fin.castSucc id))
      (ψ.rename (Fin.cases (Fin.last m) Fin.castSucc) id) := .dne (.impI h)
  let σ : Fin (m + 1) → Fin (m + 1) := fun i =>
    if hi : i.1 < m then ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ else 0
  have h2 := l2Derives_rename h1 σ id
  have hψ : (ψ.rename (Fin.cases (Fin.last m) Fin.castSucc) id).rename σ id = ψ := by
    rw [l2Formula_rename_comp]
    have e : σ ∘ Fin.cases (Fin.last m) Fin.castSucc = id := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [σ]
      · simp [σ, j.2]; rfl
    rw [e]; exact l2Formula_rename_id ψ
  have hctx : (Δ.map (L2Formula.rename Fin.castSucc id)).map (L2Formula.rename σ id) =
      Δ.map L2Formula.wkNat := by
    simp only [List.map_map, Function.comp_def, l2Formula_rename_comp]
    congr 1; funext θ; congr 1; funext j; simp [σ, j.2]; rfl
  rw [hψ, hctx] at h2
  exact hΔ (.impE (.hyp hmem) (.allNatI h2))

private lemma cons_witness_set {T : Set L2Sentence} {m k : ℕ} {Δ : List (L2Formula m k)}
    {ψ : L2Formula m (k + 1)} (hmem : l2Not (.allSet ψ) ∈ Δ) (hΔ : ¬ L2Derives T Δ .falsum) :
    ¬ L2Derives T
        (l2Not (ψ.rename id (Fin.cases (Fin.last k) Fin.castSucc)) ::
          Δ.map (L2Formula.rename id Fin.castSucc)) .falsum := by
  intro h
  have h1 : L2Derives T (Δ.map (L2Formula.rename id Fin.castSucc))
      (ψ.rename id (Fin.cases (Fin.last k) Fin.castSucc)) := .dne (.impI h)
  let σ : Fin (k + 1) → Fin (k + 1) := fun i =>
    if hi : i.1 < k then ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ else 0
  have h2 := l2Derives_rename h1 id σ
  have hψ : (ψ.rename id (Fin.cases (Fin.last k) Fin.castSucc)).rename id σ = ψ := by
    rw [l2Formula_rename_comp]
    have e : σ ∘ Fin.cases (Fin.last k) Fin.castSucc = id := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [σ]
      · simp [σ, j.2]; rfl
    rw [e]; exact l2Formula_rename_id ψ
  have hctx : (Δ.map (L2Formula.rename id Fin.castSucc)).map (L2Formula.rename id σ) =
      Δ.map L2Formula.wkSet := by
    simp only [List.map_map, Function.comp_def, l2Formula_rename_comp]
    congr 1; funext θ; congr 1; funext j; simp [σ, j.2]; rfl
  rw [hψ, hctx] at h2
  exact hΔ (.impE (.hyp hmem) (.allSetI h2))

private def henkinWitness {T : Set L2Sentence} {m₁ k₁ : ℕ}
    (Δ₀ : List (L2Formula (m₁ + 1) (k₁ + 1))) (θ : L2Formula (m₁ + 1) (k₁ + 1))
    (hpos : ¬ L2Derives T (θ :: Δ₀) .falsum) : HenkinState T :=
  match θ, hpos with
  | .imp (.allNat ψ) .falsum, hpos' =>
      ⟨m₁ + 1, k₁,
        l2Not (ψ.rename (Fin.cases (Fin.last (m₁ + 1)) Fin.castSucc) id) ::
          (l2Not (.allNat ψ) :: Δ₀).map (L2Formula.rename Fin.castSucc id),
        cons_witness_nat List.mem_cons_self hpos'⟩
  | .imp (.allSet ψ) .falsum, hpos' =>
      ⟨m₁, k₁ + 1,
        l2Not (ψ.rename id (Fin.cases (Fin.last (k₁ + 1)) Fin.castSucc)) ::
          (l2Not (.allSet ψ) :: Δ₀).map (L2Formula.rename id Fin.castSucc),
        cons_witness_set List.mem_cons_self hpos'⟩
  | θ', hpos' => ⟨m₁, k₁, θ' :: Δ₀, hpos'⟩

private lemma henkinWitness_le {T : Set L2Sentence} {m₁ k₁ : ℕ}
    (Δ₀ : List (L2Formula (m₁ + 1) (k₁ + 1))) (θ : L2Formula (m₁ + 1) (k₁ + 1))
    (hpos : ¬ L2Derives T (θ :: Δ₀) .falsum) :
    ∃ (hm : m₁ ≤ (henkinWitness Δ₀ θ hpos).m) (hk : k₁ ≤ (henkinWitness Δ₀ θ hpos).k),
      ∀ α ∈ θ :: Δ₀,
        α.rename (Fin.castLE (Nat.succ_le_succ hm)) (Fin.castLE (Nat.succ_le_succ hk)) ∈
          (henkinWitness Δ₀ θ hpos).ctx := by
  have dflt : ∀ {w : HenkinState T}, w = ⟨m₁, k₁, θ :: Δ₀, hpos⟩ →
      ∃ (hm : m₁ ≤ w.m) (hk : k₁ ≤ w.k), ∀ α ∈ θ :: Δ₀,
        α.rename (Fin.castLE (Nat.succ_le_succ hm)) (Fin.castLE (Nat.succ_le_succ hk)) ∈ w.ctx := by
    rintro _ rfl
    refine ⟨le_rfl, le_rfl, fun α hα => ?_⟩
    change α.rename id id ∈ θ :: Δ₀; rwa [l2Formula_rename_id]
  cases θ with
  | imp a b =>
      cases b with
      | falsum =>
          cases a with
          | allNat ψ => exact ⟨Nat.le_succ m₁, le_rfl, fun _ hα =>
              List.mem_cons_of_mem _ (List.mem_map_of_mem hα)⟩
          | allSet ψ => exact ⟨le_rfl, Nat.le_succ k₁, fun _ hα =>
              List.mem_cons_of_mem _ (List.mem_map_of_mem hα)⟩
          | falsum => exact dflt rfl
          | eq _ _ => exact dflt rfl
          | lt _ _ => exact dflt rfl
          | mem _ _ => exact dflt rfl
          | imp _ _ => exact dflt rfl
      | eq _ _ => cases a <;> exact dflt rfl
      | lt _ _ => cases a <;> exact dflt rfl
      | mem _ _ => cases a <;> exact dflt rfl
      | imp _ _ => cases a <;> exact dflt rfl
      | allNat _ => cases a <;> exact dflt rfl
      | allSet _ => cases a <;> exact dflt rfl
  | falsum => exact dflt rfl
  | eq _ _ => exact dflt rfl
  | lt _ _ => exact dflt rfl
  | mem _ _ => exact dflt rfl
  | allNat _ => exact dflt rfl
  | allSet _ => exact dflt rfl

open scoped Classical in
private noncomputable def henkinStep {T : Set L2Sentence} (st : HenkinState T)
    (p : PackedL2) : HenkinState T :=
  let m₁ := max st.m p.1
  let k₁ := max st.k p.2.1
  let Δ₀ := st.ctx.map (L2Formula.rename
    (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.m p.1)))
    (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.k p.2.1))))
  let θ := p.2.2.rename
    (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m p.1)))
    (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k p.2.1)))
  if hpos : ¬ L2Derives T (θ :: Δ₀) .falsum then
    henkinWitness Δ₀ θ hpos
  else
    ⟨m₁, k₁, l2Not θ :: Δ₀, fun hneg =>
      cons_lift (Nat.le_max_left st.m p.1) (Nat.le_max_left st.k p.2.1) st.cons
        (.impE (.impI hneg) (.impI (Classical.not_not.mp hpos)))⟩

private lemma henkinStep_cases {T : Set L2Sentence} (st : HenkinState T) (p : PackedL2) :
    (∃ hpos : ¬ L2Derives T
        (p.2.2.rename (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m p.1)))
          (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k p.2.1))) ::
          st.ctx.map (L2Formula.rename
            (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.m p.1)))
            (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.k p.2.1))))) .falsum,
      henkinStep st p = henkinWitness _ _ hpos) ∨
    (∃ hneg, henkinStep st p = ⟨max st.m p.1, max st.k p.2.1,
      l2Not (p.2.2.rename (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m p.1)))
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k p.2.1)))) ::
        st.ctx.map (L2Formula.rename
          (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.m p.1)))
          (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.k p.2.1)))), hneg⟩) := by
  classical
  unfold henkinStep; dsimp only []
  by_cases h : ¬ L2Derives T
      (p.2.2.rename (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m p.1)))
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k p.2.1))) ::
        st.ctx.map (L2Formula.rename
          (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.m p.1)))
          (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left st.k p.2.1))))) .falsum
  · exact Or.inl ⟨h, dif_pos h⟩
  · exact Or.inr ⟨_, dif_neg h⟩

private lemma henkinStep_le {T : Set L2Sentence} (st : HenkinState T) (p : PackedL2) :
    ∃ (hm : st.m ≤ (henkinStep st p).m) (hk : st.k ≤ (henkinStep st p).k),
      p.1 ≤ (henkinStep st p).m + 1 ∧ p.2.1 ≤ (henkinStep st p).k + 1 ∧
      ∀ ψ ∈ st.ctx,
        ψ.rename (Fin.castLE (Nat.succ_le_succ hm)) (Fin.castLE (Nat.succ_le_succ hk)) ∈
          (henkinStep st p).ctx := by
  generalize heq : henkinStep st p = w
  rcases henkinStep_cases st p with ⟨hpos, h1⟩ | ⟨_, h2⟩
  · rw [heq] at h1; subst h1
    obtain ⟨hm1, hk1, hmem⟩ := henkinWitness_le _ _ hpos
    refine ⟨le_trans (Nat.le_max_left _ _) hm1, le_trans (Nat.le_max_left _ _) hk1,
      Nat.le_succ_of_le (le_trans (Nat.le_max_right _ _) hm1),
      Nat.le_succ_of_le (le_trans (Nat.le_max_right _ _) hk1), fun ψ hψ => ?_⟩
    have := hmem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hψ))
    rwa [l2Formula_rename_comp] at this
  · rw [heq] at h2; subst h2
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _,
      Nat.le_succ_of_le (Nat.le_max_right _ _),
      Nat.le_succ_of_le (Nat.le_max_right _ _),
      fun _ hψ => List.mem_cons_of_mem _ (List.mem_map_of_mem hψ)⟩

private lemma henkinStep_decide {T : Set L2Sentence} (st : HenkinState T) {m k : ℕ}
    (θ : L2Formula m k) :
    (∃ (hm : m ≤ (henkinStep st ⟨m, k, θ⟩).m + 1) (hk : k ≤ (henkinStep st ⟨m, k, θ⟩).k + 1),
      θ.rename (Fin.castLE hm) (Fin.castLE hk) ∈ (henkinStep st ⟨m, k, θ⟩).ctx) ∨
    (∃ (hm : m ≤ (henkinStep st ⟨m, k, θ⟩).m + 1) (hk : k ≤ (henkinStep st ⟨m, k, θ⟩).k + 1),
      (l2Not θ).rename (Fin.castLE hm) (Fin.castLE hk) ∈ (henkinStep st ⟨m, k, θ⟩).ctx) := by
  generalize heq : henkinStep st ⟨m, k, θ⟩ = w
  rcases henkinStep_cases st ⟨m, k, θ⟩ with ⟨hpos, h1⟩ | ⟨_, h2⟩
  · rw [heq] at h1; subst h1; left
    obtain ⟨hm1, hk1, hmem⟩ := henkinWitness_le _ _ hpos
    refine ⟨Nat.le_succ_of_le (le_trans (Nat.le_max_right _ _) hm1),
      Nat.le_succ_of_le (le_trans (Nat.le_max_right _ _) hk1), ?_⟩
    have := hmem _ List.mem_cons_self
    rwa [l2Formula_rename_comp] at this
  · rw [heq] at h2; subst h2; right
    exact ⟨Nat.le_succ_of_le (Nat.le_max_right _ _),
      Nat.le_succ_of_le (Nat.le_max_right _ _), List.mem_cons_self⟩

private lemma henkinStep_witNat {T : Set L2Sentence} (st : HenkinState T) {m k : ℕ}
    (ψ : L2Formula (m + 1) k) :
    (∃ (c : ℕ) (hm : m ≤ c + 1) (hc : c + 1 ≤ (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).m + 1)
        (hk : k ≤ (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).k + 1),
      (l2Not (ψ.rename (Fin.cases ⟨c, Nat.lt_succ_self c⟩ (Fin.castLE hm)) id)).rename
        (Fin.castLE hc) (Fin.castLE hk) ∈ (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).ctx) ∨
    (∃ (hm : m ≤ (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).m + 1)
        (hk : k ≤ (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).k + 1),
      (l2Not (l2Not (.allNat ψ))).rename (Fin.castLE hm) (Fin.castLE hk) ∈
        (henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩).ctx) := by
  generalize heq : henkinStep st ⟨m, k, l2Not (.allNat ψ)⟩ = w
  rcases henkinStep_cases st ⟨m, k, l2Not (.allNat ψ)⟩ with ⟨_, h1⟩ | ⟨_, h2⟩
  · rw [heq] at h1; subst h1; left
    let c := max st.m m + 1
    refine ⟨c, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_right _ _)), le_rfl,
      Nat.le_succ_of_le (Nat.le_max_right _ _), ?_⟩
    have heq' : (l2Not (ψ.rename (Fin.cases ⟨c, Nat.lt_succ_self c⟩
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_right st.m m))))) id)).rename
        (Fin.castLE (le_refl (c + 1)))
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k k))) =
        l2Not ((ψ.rename (finLift (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m m))))
          (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k k)))).rename
          (Fin.cases (Fin.last c) Fin.castSucc) id) := by
      change l2Not _ = l2Not _; refine congrArg l2Not ?_
      rw [l2Formula_rename_comp, l2Formula_rename_comp]; congr 1
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    exact heq' ▸ (List.mem_cons_self : _ ∈ l2Not _ :: _)
  · rw [heq] at h2; subst h2; right
    exact ⟨Nat.le_succ_of_le (Nat.le_max_right _ _),
      Nat.le_succ_of_le (Nat.le_max_right _ _), List.mem_cons_self⟩

private lemma henkinStep_witSet {T : Set L2Sentence} (st : HenkinState T) {m k : ℕ}
    (ψ : L2Formula m (k + 1)) :
    (∃ (c : ℕ) (hk : k ≤ c + 1) (hm : m ≤ (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).m + 1)
        (hc : c + 1 ≤ (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).k + 1),
      (l2Not (ψ.rename id (Fin.cases ⟨c, Nat.lt_succ_self c⟩ (Fin.castLE hk)))).rename
        (Fin.castLE hm) (Fin.castLE hc) ∈ (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).ctx) ∨
    (∃ (hm : m ≤ (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).m + 1)
        (hk : k ≤ (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).k + 1),
      (l2Not (l2Not (.allSet ψ))).rename (Fin.castLE hm) (Fin.castLE hk) ∈
        (henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩).ctx) := by
  generalize heq : henkinStep st ⟨m, k, l2Not (.allSet ψ)⟩ = w
  rcases henkinStep_cases st ⟨m, k, l2Not (.allSet ψ)⟩ with ⟨_, h1⟩ | ⟨_, h2⟩
  · rw [heq] at h1; subst h1; left
    let c := max st.k k + 1
    refine ⟨c, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_right _ _)),
      Nat.le_succ_of_le (Nat.le_max_right _ _), le_rfl, ?_⟩
    have heq' : (l2Not (ψ.rename id (Fin.cases ⟨c, Nat.lt_succ_self c⟩
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_right st.k k))))))).rename
        (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m m)))
        (Fin.castLE (le_refl (c + 1))) =
        l2Not ((ψ.rename (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.m m)))
          (finLift (Fin.castLE (Nat.le_succ_of_le (Nat.le_max_right st.k k))))).rename
          id (Fin.cases (Fin.last c) Fin.castSucc)) := by
      change l2Not _ = l2Not _; refine congrArg l2Not ?_
      rw [l2Formula_rename_comp, l2Formula_rename_comp]; congr 1
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    exact heq' ▸ (List.mem_cons_self : _ ∈ l2Not _ :: _)
  · rw [heq] at h2; subst h2; right
    exact ⟨Nat.le_succ_of_le (Nat.le_max_right _ _),
      Nat.le_succ_of_le (Nat.le_max_right _ _), List.mem_cons_self⟩

/-- Countable completeness of `L_2` over `ACA_0`: if `ACA_0` does not prove `φ₀`, then there is a
countable two-sorted model `𝔄` satisfying every axiom of `ACA_0` and refuting `φ₀`. -/
private lemma l2_countable_completeness (φ₀ : L2Sentence)
    (hunprov : ¬ L2Provable {ψ | ACA0 ψ} φ₀) :
    ∃ 𝔄 : L2Struct, Countable 𝔄.M ∧ Countable 𝔄.sets ∧
      (∀ ψ : L2Sentence, ACA0 ψ → l2Sat 𝔄 Fin.elim0 Fin.elim0 ψ) ∧
      ¬ l2Sat 𝔄 Fin.elim0 Fin.elim0 φ₀ := by
  let T : Set L2Sentence := {ψ | ACA0 ψ}
  -- Build initial consistent state `(0, 0, [¬φ₀])` in context `(1, 1)`.
  have hinit : ¬ L2Derives T [(l2Not φ₀).rename Fin.elim0 Fin.elim0]
      (.falsum : L2Formula 1 1) := by
    intro h
    have h1 : L2Derives T [(l2Not φ₀).rename Fin.elim0 Fin.elim0]
        (.allSet (.falsum : L2Formula 1 1)) := by
      apply L2Derives.allSetI
      convert h using 1
      simp only [List.map, L2Formula.wkSet, l2Formula_rename_comp]
      congr 2; funext i; exact i.elim0
    -- Use `ACA0.arithComp` on `falsum` to derive `∃ X, True`, eliminating `∀ X, False`.
    have hac : ACA0 (l2ExSet (.allNat (l2Iff (.mem (.var 0) 0) (.falsum : L2Formula 1 1)))) :=
      ACA0.arithComp (.falsum : L2Formula 1 0) trivial
    let body : L2Formula 0 1 := .allNat (l2Iff (.mem (.var 0) 0) .falsum)
    let ctx10 : List (L2Formula 1 0) := [(l2Not φ₀).rename Fin.elim0 Fin.elim0]
    have h1' : L2Derives T ctx10 (.allSet (.falsum : L2Formula 1 1)) := h1
    have h2 : L2Derives T ctx10
        (l2Not (.allSet (l2Not (body.rename Fin.elim0 (finLift Fin.elim0))))) := .ax hac
    have h3 : L2Derives T ctx10
        (.allSet (l2Not (body.rename Fin.elim0 (finLift Fin.elim0)))) := by
      apply L2Derives.allSetI
      have hw : L2Derives T (ctx10.map L2Formula.wkSet) (.allSet .falsum) :=
        l2Derives_rename h1' id Fin.succ
      exact l2Derives_exfalso (.allSetE 0 hw)
    have h4 : L2Derives T ([l2Not φ₀].map L2Formula.wkNat) .falsum := by
      convert L2Derives.impE h2 h3 using 1
      simp only [List.map, L2Formula.wkNat]
      congr 2 <;> (funext i; exact i.elim0)
    have h5 : L2Derives T [l2Not φ₀] .falsum := .allNatE .zero (.allNatI h4)
    exact hunprov (.dne (.impI h5))
  have : Countable PackedL2 := countable_packedL2
  have : Nonempty PackedL2 := ⟨⟨0, 0, .falsum⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat PackedL2
  let st : ℕ → HenkinState T := Nat.rec ⟨0, 0, [(l2Not φ₀).rename Fin.elim0 Fin.elim0], hinit⟩
    (fun s acc => henkinStep acc (enum s))
  have hmono : ∀ {s t : ℕ}, s ≤ t → ∃ (hm : (st s).m ≤ (st t).m) (hk : (st s).k ≤ (st t).k),
      ∀ ψ ∈ (st s).ctx,
        ψ.rename (Fin.castLE (Nat.succ_le_succ hm)) (Fin.castLE (Nat.succ_le_succ hk)) ∈
          (st t).ctx := by
    intro s t hst; induction hst with
    | refl =>
        refine ⟨le_rfl, le_rfl, fun ψ hψ => ?_⟩
        convert hψ; exact l2Formula_rename_id ψ
    | @step t _ ih =>
        obtain ⟨hm1, hk1, h1⟩ := ih
        obtain ⟨hm2, hk2, -, -, h2⟩ := henkinStep_le (st t) (enum t)
        refine ⟨le_trans hm1 hm2, le_trans hk1 hk2, fun ψ hψ => ?_⟩
        have h12 := h2 _ (h1 ψ hψ)
        rw [l2Formula_rename_comp] at h12; exact h12
  let holds : ∀ {m k : ℕ}, L2Formula m k → Prop := fun {m k} θ =>
    ∃ (s : ℕ) (hm : m ≤ (st s).m + 1) (hk : k ≤ (st s).k + 1),
      L2Derives T (st s).ctx (θ.rename (Fin.castLE hm) (Fin.castLE hk))
  have holds_lift : ∀ {s t : ℕ} (hst : s ≤ t) {m k : ℕ} {θ : L2Formula m k}
      (hm : m ≤ (st s).m + 1) (hk : k ≤ (st s).k + 1),
      L2Derives T (st s).ctx (θ.rename (Fin.castLE hm) (Fin.castLE hk)) →
      ∃ (hm' : m ≤ (st t).m + 1) (hk' : k ≤ (st t).k + 1),
        L2Derives T (st t).ctx (θ.rename (Fin.castLE hm') (Fin.castLE hk')) := by
    intro s t hst m k θ hm hk hd
    obtain ⟨hm1, hk1, hsub⟩ := hmono hst
    refine ⟨le_trans hm (Nat.succ_le_succ hm1), le_trans hk (Nat.succ_le_succ hk1), ?_⟩
    have hd' := l2Derives_rename hd (Fin.castLE (Nat.succ_le_succ hm1))
      (Fin.castLE (Nat.succ_le_succ hk1))
    rw [l2Formula_rename_comp] at hd'
    exact l2Derives_weaken hd' fun _ h => by
      rcases List.mem_map.mp h with ⟨ψ, hψ, rfl⟩; exact hsub ψ hψ
  have holds_not_falsum : ∀ {m k : ℕ}, ¬ holds (.falsum : L2Formula m k) := by
    rintro m k ⟨s, _, _, hd⟩; exact (st s).cons hd
  have holds_mp : ∀ {m k : ℕ} {α β : L2Formula m k},
      holds (.imp α β) → holds α → holds β := by
    rintro m k α β ⟨s₁, hm₁, hk₁, h₁⟩ ⟨s₂, hm₂, hk₂, h₂⟩
    obtain ⟨hm₁', hk₁', h₁'⟩ := holds_lift (Nat.le_max_left s₁ s₂) hm₁ hk₁ h₁
    obtain ⟨_, _, h₂'⟩ := holds_lift (Nat.le_max_right s₁ s₂) hm₂ hk₂ h₂
    exact ⟨max s₁ s₂, hm₁', hk₁', .impE h₁' h₂'⟩
  have st_succ : ∀ s, st (s + 1) = henkinStep (st s) (enum s) := fun _ => rfl
  have holds_or : ∀ {m k : ℕ} (θ : L2Formula m k), holds θ ∨ holds (l2Not θ) := by
    intro m k θ
    obtain ⟨s, hs⟩ := henum ⟨m, k, θ⟩
    have hdec := henkinStep_decide (st s) θ
    rw [← hs, ← st_succ s] at hdec
    exact hdec.imp (fun ⟨hm, hk, h⟩ => ⟨s + 1, hm, hk, .hyp h⟩)
      (fun ⟨hm, hk, h⟩ => ⟨s + 1, hm, hk, .hyp h⟩)
  have holds_not_iff : ∀ {m k : ℕ} (θ : L2Formula m k), holds (l2Not θ) ↔ ¬ holds θ :=
    fun θ => ⟨fun hn h => holds_not_falsum (holds_mp hn h),
      fun hn => (holds_or θ).resolve_left hn⟩
  have holds_rename_cast : ∀ {m m' k k' : ℕ} (hm : m ≤ m') (hk : k ≤ k') (θ : L2Formula m k),
      holds (θ.rename (Fin.castLE hm) (Fin.castLE hk)) ↔ holds θ := by
    intro m m' k k' hm hk θ; constructor
    · rintro ⟨s, hm', hk', hd⟩
      rw [l2Formula_rename_comp] at hd
      exact ⟨s, le_trans hm hm', le_trans hk hk', hd⟩
    · rintro ⟨s, hm1, hk1, hd⟩
      obtain ⟨s', hs'⟩ := henum ⟨m', k', .falsum⟩
      obtain ⟨-, -, hpm, hpk, -⟩ := henkinStep_le (st s') (enum s')
      rw [← st_succ s'] at hpm hpk
      have hpm : m' ≤ (st (s' + 1)).m + 1 := by rwa [hs'] at hpm
      have hpk : k' ≤ (st (s' + 1)).k + 1 := by rwa [hs'] at hpk
      obtain ⟨hm2, hk2, -⟩ := hmono (Nat.le_max_right s (s' + 1))
      obtain ⟨_, _, hd'⟩ := holds_lift (Nat.le_max_left s (s' + 1)) hm1 hk1 hd
      refine ⟨max s (s' + 1), le_trans hpm (Nat.succ_le_succ hm2),
        le_trans hpk (Nat.succ_le_succ hk2), ?_⟩
      rwa [l2Formula_rename_comp]
  have holds_wit_nat : ∀ {m k : ℕ} (ψ : L2Formula (m + 1) k),
      holds (l2Not (.allNat ψ)) →
      ∃ (c : ℕ) (hm : m ≤ c + 1),
        holds (l2Not (ψ.rename (Fin.cases ⟨c, Nat.lt_succ_self c⟩ (Fin.castLE hm)) id)) := by
    intro m k ψ hnot
    obtain ⟨s, hs⟩ := henum ⟨m, k, l2Not (.allNat ψ)⟩
    have hw := henkinStep_witNat (st s) ψ
    rw [← hs, ← st_succ s] at hw
    rcases hw with ⟨c, hm, hc, hk, hmem⟩ | ⟨hm, hk, hmem⟩
    · exact ⟨c, hm, s + 1, hc, hk, .hyp hmem⟩
    · exact False.elim (holds_not_falsum (holds_mp ⟨s + 1, hm, hk, .hyp hmem⟩ hnot))
  have holds_wit_set : ∀ {m k : ℕ} (ψ : L2Formula m (k + 1)),
      holds (l2Not (.allSet ψ)) →
      ∃ (c : ℕ) (hk : k ≤ c + 1),
        holds (l2Not (ψ.rename id (Fin.cases ⟨c, Nat.lt_succ_self c⟩ (Fin.castLE hk)))) := by
    intro m k ψ hnot
    obtain ⟨s, hs⟩ := henum ⟨m, k, l2Not (.allSet ψ)⟩
    have hw := henkinStep_witSet (st s) ψ
    rw [← hs, ← st_succ s] at hw
    rcases hw with ⟨c, hk, hm, hc, hmem⟩ | ⟨hm, hk, hmem⟩
    · exact ⟨c, hk, s + 1, hm, hc, .hyp hmem⟩
    · exact False.elim (holds_not_falsum (holds_mp ⟨s + 1, hm, hk, .hyp hmem⟩ hnot))
  have holds_of_derives : ∀ {m k : ℕ} (θ : L2Formula m k),
      L2Derives T [] θ → holds θ := by
    intro m k θ hd
    obtain ⟨s, hs⟩ := henum ⟨m, k, .falsum⟩
    obtain ⟨-, -, hpm, hpk, -⟩ := henkinStep_le (st s) (enum s)
    rw [← st_succ s] at hpm hpk
    have hpm' : m ≤ (st (s + 1)).m + 1 := by rwa [hs] at hpm
    have hpk' : k ≤ (st (s + 1)).k + 1 := by rwa [hs] at hpk
    exact ⟨s + 1, hpm', hpk', l2Derives_weaken
      (l2Derives_rename hd (Fin.castLE hpm') (Fin.castLE hpk')) (by simp)⟩
  -- Build the term quotient on variable indices `c : ℕ`.
  let varAt (N c : ℕ) (hc : c < N) : L2Term N := .var ⟨c, hc⟩
  let eqRel (c₁ c₂ : ℕ) : Prop :=
    holds (.eq (varAt (max c₁ c₂ + 1) c₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)))
      (varAt (max c₁ c₂ + 1) c₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _))) :
      L2Formula (max c₁ c₂ + 1) 0)
  have eqRel_at : ∀ {c₁ c₂ N : ℕ} (h1 : c₁ < N) (h2 : c₂ < N),
      holds (.eq (.var ⟨c₁, h1⟩) (.var ⟨c₂, h2⟩) : L2Formula N 0) ↔ eqRel c₁ c₂ := by
    intro c₁ c₂ N h1 h2
    have hle : max c₁ c₂ + 1 ≤ N := Nat.succ_le_of_lt (max_lt h1 h2)
    simpa [L2Formula.rename, L2Term.rename, varAt] using
      holds_rename_cast hle (le_refl 0)
        (.eq (varAt (max c₁ c₂ + 1) c₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)))
          (varAt (max c₁ c₂ + 1) c₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _))) :
          L2Formula (max c₁ c₂ + 1) 0)
  have heqv : Equivalence eqRel := by
    refine ⟨fun c => holds_of_derives _ (.eqRefl _), fun {c₁ c₂} h => ?_,
      fun {c₁ c₂ c₃} h12 h23 => ?_⟩
    · let N := max c₁ c₂ + 1
      have i1 : c₁ < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have i2 : c₂ < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
      rw [← eqRel_at i2 i1]
      refine holds_mp (holds_of_derives (.imp (.eq (.var ⟨c₁, i1⟩) (.var ⟨c₂, i2⟩))
        (.eq (.var ⟨c₂, i2⟩) (.var ⟨c₁, i1⟩))) ?_) h
      refine .impI ?_
      let ψ : L2Formula (N + 1) 0 := .eq (.var 0) (.var (Fin.succ ⟨c₁, i1⟩))
      exact .eqSubst ψ (.hyp List.mem_cons_self) (.eqRefl (.var ⟨c₁, i1⟩))
    · let N := max (max c₁ c₂) c₃ + 1
      have i1 : c₁ < N := Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have i2 : c₂ < N := Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have i3 : c₃ < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
      rw [← eqRel_at i1 i2] at h12; rw [← eqRel_at i2 i3] at h23; rw [← eqRel_at i1 i3]
      refine holds_mp (holds_mp (holds_of_derives
        (.imp (.eq (.var ⟨c₁, i1⟩) (.var ⟨c₂, i2⟩))
          (.imp (.eq (.var ⟨c₂, i2⟩) (.var ⟨c₃, i3⟩))
            (.eq (.var ⟨c₁, i1⟩) (.var ⟨c₃, i3⟩)))) ?_) h12) h23
      refine .impI (.impI ?_)
      let ψ : L2Formula (N + 1) 0 := .eq (.var (Fin.succ ⟨c₁, i1⟩)) (.var 0)
      exact .eqSubst ψ (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  let hSetoid : Setoid ℕ := ⟨eqRel, heqv⟩
  let M := Quotient hSetoid
  have term_wit : ∀ {m : ℕ} (t : L2Term m), ∃ c : ℕ, ∃ hm : m ≤ c + 1,
      holds (.eq (.var ⟨c, Nat.lt_succ_self c⟩) (t.rename (Fin.castLE hm)) : L2Formula (c + 1) 0) := by
    intro m t
    have hsub_t : (t.rename Fin.succ).subst (Fin.cases t L2Term.var) = t := by
      rw [l2Term_subst_rename]; exact l2Term_subst_var t
    have hex : holds (l2Not (.allNat (l2Not (.eq (.var 0) (t.rename Fin.succ))) : L2Formula m 0)) :=
      holds_of_derives _ (.impI (.impE (.allNatE t (.hyp List.mem_cons_self))
        (by simp [L2Formula.substNat, L2Term.subst, hsub_t]; exact .eqRefl t)))
    obtain ⟨c, hm, hc⟩ := holds_wit_nat _ hex
    have hnn : holds (l2Not (l2Not (.eq (.var ⟨c, Nat.lt_succ_self c⟩)
        (t.rename (Fin.castLE hm)) : L2Formula (c + 1) 0))) := by
      convert hc using 1
      simp only [l2Not, L2Formula.rename, L2Term.rename, l2Term_rename_comp]; rfl
    exact ⟨c, hm, holds_mp (holds_of_derives _ (.impI (.dne (.hyp List.mem_cons_self)))) hnn⟩
  let pickConst {m : ℕ} (t : L2Term m) : ℕ := Classical.choose (term_wit t)
  have pickConst_spec : ∀ {m : ℕ} (t : L2Term m) {N : ℕ} (hc : pickConst t < N) (hm : m ≤ N),
      holds (.eq (.var ⟨pickConst t, hc⟩) (t.rename (Fin.castLE hm)) : L2Formula N 0) := by
    intro m t N hc hm
    obtain ⟨hm0, h0⟩ := Classical.choose_spec (term_wit t)
    have hle : pickConst t + 1 ≤ N := Nat.succ_le_of_lt hc
    have := (holds_rename_cast hle (le_refl 0) _).mpr h0
    simpa [L2Formula.rename, L2Term.rename, l2Term_rename_comp] using this
  let zeroC : ℕ := pickConst (.zero : L2Term 0)
  let oneC : ℕ := pickConst (.one : L2Term 0)
  let addC (a b : ℕ) : ℕ :=
    pickConst (.add (.var ⟨a, Nat.lt_succ_of_le (Nat.le_max_left a b)⟩)
      (.var ⟨b, Nat.lt_succ_of_le (Nat.le_max_right a b)⟩) : L2Term (max a b + 1))
  let mulC (a b : ℕ) : ℕ :=
    pickConst (.mul (.var ⟨a, Nat.lt_succ_of_le (Nat.le_max_left a b)⟩)
      (.var ⟨b, Nat.lt_succ_of_le (Nat.le_max_right a b)⟩) : L2Term (max a b + 1))
  have eq_sub_holds : ∀ {N k : ℕ} (ψ : L2Formula (N + 1) k) {u v : L2Term N},
      holds (.eq u v : L2Formula N 0) → holds (ψ.instNat u) → holds (ψ.instNat v) := by
    intro N k ψ u v heq hu
    have heq' : holds (.eq u v : L2Formula N k) := by
      simpa [L2Formula.rename, l2Term_rename_id] using
        (holds_rename_cast (le_refl N) (Nat.zero_le k) (.eq u v : L2Formula N 0)).mpr heq
    exact holds_mp (holds_mp (holds_of_derives _
      (.impI (.impI (.eqSubst ψ (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.hyp List.mem_cons_self))))) heq') hu
  have subst_wk : ∀ {N : ℕ} (s u : L2Term N),
      (s.rename Fin.succ).subst (Fin.cases u L2Term.var) = s := fun s u => by
    rw [l2Term_subst_rename]; exact l2Term_subst_var s
  have eq_symm_holds : ∀ {N : ℕ} {u v : L2Term N},
      holds (.eq u v : L2Formula N 0) → holds (.eq v u : L2Formula N 0) := fun {N u v} h => by
    have := eq_sub_holds (k := 0) (.eq (.var 0) (u.rename Fin.succ)) h
      (by simp [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk];
          exact holds_of_derives _ (.eqRefl u))
    simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
  have eq_trans_holds : ∀ {N : ℕ} {u v w : L2Term N},
      holds (.eq u v : L2Formula N 0) → holds (.eq v w : L2Formula N 0) →
      holds (.eq u w : L2Formula N 0) := fun {N u v w} h1 h2 => by
    have := eq_sub_holds (k := 0) (.eq (u.rename Fin.succ) (.var 0)) h2
      (by simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using h1)
    simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
  have eq_add_holds : ∀ {N : ℕ} {s₁ s₂ t₁ t₂ : L2Term N},
      holds (.eq s₁ s₂ : L2Formula N 0) → holds (.eq t₁ t₂ : L2Formula N 0) →
      holds (.eq (.add s₁ t₁) (.add s₂ t₂) : L2Formula N 0) := fun {N s₁ s₂ t₁ t₂} hs ht => by
    have h1 : holds (.eq (.add s₁ t₁) (.add s₂ t₁) : L2Formula N 0) := by
      have := eq_sub_holds (k := 0)
        (.eq (.add (s₁.rename Fin.succ) (t₁.rename Fin.succ)) (.add (.var 0) (t₁.rename Fin.succ)))
        hs (by simp [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk];
               exact holds_of_derives _ (.eqRefl _))
      simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
    have := eq_sub_holds (k := 0)
      (.eq (.add (s₁.rename Fin.succ) (t₁.rename Fin.succ)) (.add (s₂.rename Fin.succ) (.var 0)))
      ht (by simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using h1)
    simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
  have eq_mul_holds : ∀ {N : ℕ} {s₁ s₂ t₁ t₂ : L2Term N},
      holds (.eq s₁ s₂ : L2Formula N 0) → holds (.eq t₁ t₂ : L2Formula N 0) →
      holds (.eq (.mul s₁ t₁) (.mul s₂ t₂) : L2Formula N 0) := fun {N s₁ s₂ t₁ t₂} hs ht => by
    have h1 : holds (.eq (.mul s₁ t₁) (.mul s₂ t₁) : L2Formula N 0) := by
      have := eq_sub_holds (k := 0)
        (.eq (.mul (s₁.rename Fin.succ) (t₁.rename Fin.succ)) (.mul (.var 0) (t₁.rename Fin.succ)))
        hs (by simp [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk];
               exact holds_of_derives _ (.eqRefl _))
      simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
    have := eq_sub_holds (k := 0)
      (.eq (.mul (s₁.rename Fin.succ) (t₁.rename Fin.succ)) (.mul (s₂.rename Fin.succ) (.var 0)))
      ht (by simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using h1)
    simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using this
  have bin_wd : ∀ (op : ∀ {N}, L2Term N → L2Term N → L2Term N)
      (hcong : ∀ {N : ℕ} {s₁ s₂ t₁ t₂ : L2Term N},
        holds (.eq s₁ s₂ : L2Formula N 0) → holds (.eq t₁ t₂ : L2Formula N 0) →
        holds (.eq (op s₁ t₁) (op s₂ t₂) : L2Formula N 0))
      (opC : ℕ → ℕ → ℕ)
      (hspec : ∀ (a b N : ℕ) (hc : opC a b < N) (ha : a < N) (hb : b < N),
        holds (.eq (.var ⟨opC a b, hc⟩) (op (.var ⟨a, ha⟩) (.var ⟨b, hb⟩)) : L2Formula N 0))
      {a₁ a₂ b₁ b₂ : ℕ}, eqRel a₁ a₂ → eqRel b₁ b₂ → eqRel (opC a₁ b₁) (opC a₂ b₂) := by
    intro op hcong opC hspec a₁ a₂ b₁ b₂ ha hb
    let N := max (max (max a₁ a₂) (max b₁ b₂)) (max (opC a₁ b₁) (opC a₂ b₂)) + 1
    have ia1 : a₁ < N := by omega
    have ia2 : a₂ < N := by omega
    have ib1 : b₁ < N := by omega
    have ib2 : b₂ < N := by omega
    have ic1 : opC a₁ b₁ < N := by omega
    have ic2 : opC a₂ b₂ < N := by omega
    rw [← eqRel_at ic1 ic2]
    have h1 := hspec a₁ b₁ N ic1 ia1 ib1
    have h2 := hspec a₂ b₂ N ic2 ia2 ib2
    have ha' := (eqRel_at ia1 ia2).mpr ha
    have hb' := (eqRel_at ib1 ib2).mpr hb
    exact eq_trans_holds (eq_trans_holds h1 (hcong ha' hb')) (eq_symm_holds h2)
  have addC_wd : ∀ {a₁ a₂ b₁ b₂ : ℕ}, eqRel a₁ a₂ → eqRel b₁ b₂ →
      Quotient.mk hSetoid (addC a₁ b₁) = Quotient.mk hSetoid (addC a₂ b₂) :=
    fun ha hb => Quotient.sound (bin_wd L2Term.add eq_add_holds addC
      (fun a b N hc ha hb => by
        simpa [L2Term.rename] using pickConst_spec _ hc (Nat.succ_le_of_lt (max_lt ha hb))) ha hb)
  have mulC_wd : ∀ {a₁ a₂ b₁ b₂ : ℕ}, eqRel a₁ a₂ → eqRel b₁ b₂ →
      Quotient.mk hSetoid (mulC a₁ b₁) = Quotient.mk hSetoid (mulC a₂ b₂) :=
    fun ha hb => Quotient.sound (bin_wd L2Term.mul eq_mul_holds mulC
      (fun a b N hc ha hb => by
        simpa [L2Term.rename] using pickConst_spec _ hc (Nat.succ_le_of_lt (max_lt ha hb))) ha hb)
  let ltRel (a b : ℕ) : Prop :=
    holds (.lt (.var ⟨a, Nat.lt_succ_of_le (Nat.le_max_left a b)⟩)
      (.var ⟨b, Nat.lt_succ_of_le (Nat.le_max_right a b)⟩) : L2Formula (max a b + 1) 0)
  have ltRel_at : ∀ {a b N : ℕ} (ha : a < N) (hb : b < N),
      holds (.lt (.var ⟨a, ha⟩) (.var ⟨b, hb⟩) : L2Formula N 0) ↔ ltRel a b := by
    intro a b N ha hb
    simpa [L2Formula.rename, L2Term.rename] using
      holds_rename_cast (Nat.succ_le_of_lt (max_lt ha hb)) (le_refl 0)
        (.lt (.var ⟨a, Nat.lt_succ_of_le (Nat.le_max_left a b)⟩)
          (.var ⟨b, Nat.lt_succ_of_le (Nat.le_max_right a b)⟩) : L2Formula (max a b + 1) 0)
  have ltRel_wd : ∀ (a₁ b₁ a₂ b₂ : ℕ), eqRel a₁ a₂ → eqRel b₁ b₂ →
      (ltRel a₁ b₁ = ltRel a₂ b₂) := by
    suffices ∀ {a₁ b₁ a₂ b₂}, eqRel a₁ a₂ → eqRel b₁ b₂ → ltRel a₁ b₁ → ltRel a₂ b₂ from
      fun _ _ _ _ ha hb => propext ⟨this ha hb, this (heqv.symm ha) (heqv.symm hb)⟩
    intro a₁ b₁ a₂ b₂ ha hb hlt
    let N := max (max a₁ a₂) (max b₁ b₂) + 1
    have ia1 : a₁ < N := by omega
    have ia2 : a₂ < N := by omega
    have ib1 : b₁ < N := by omega
    have ib2 : b₂ < N := by omega
    rw [← ltRel_at ia2 ib2]; rw [← ltRel_at ia1 ib1] at hlt
    have h1 : holds (.lt (.var ⟨a₂, ia2⟩) (.var ⟨b₁, ib1⟩) : L2Formula N 0) :=
      eq_sub_holds (k := 0) (.lt (.var 0) (.var (Fin.succ ⟨b₁, ib1⟩)))
        ((eqRel_at ia1 ia2).mpr ha) hlt
    exact eq_sub_holds (k := 0) (.lt (.var (Fin.succ ⟨a₂, ia2⟩)) (.var 0))
      ((eqRel_at ib1 ib2).mpr hb) h1
  let memRel (j a : ℕ) : Prop :=
    holds (.mem (.var ⟨a, Nat.lt_succ_self a⟩) ⟨j, Nat.lt_succ_self j⟩ : L2Formula (a + 1) (j + 1))
  have memRel_at : ∀ {j a N K : ℕ} (ha : a < N) (hj : j < K),
      holds (.mem (.var ⟨a, ha⟩) ⟨j, hj⟩ : L2Formula N K) ↔ memRel j a := by
    intro j a N K ha hj
    simpa [L2Formula.rename, L2Term.rename] using
      holds_rename_cast (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hj)
        (.mem (.var ⟨a, Nat.lt_succ_self a⟩) ⟨j, Nat.lt_succ_self j⟩ : L2Formula (a + 1) (j + 1))
  have memRel_wd : ∀ (j a₁ a₂ : ℕ), eqRel a₁ a₂ → (memRel j a₁ = memRel j a₂) := by
    suffices ∀ {j a₁ a₂}, eqRel a₁ a₂ → memRel j a₁ → memRel j a₂ from
      fun j _ _ ha => propext ⟨this ha, this (heqv.symm ha)⟩
    intro j a₁ a₂ ha hm
    let N := max a₁ a₂ + 1
    have i1 : a₁ < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have i2 : a₂ < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    rw [← memRel_at i2 (Nat.lt_succ_self j)]; rw [← memRel_at i1 (Nat.lt_succ_self j)] at hm
    exact eq_sub_holds (k := j + 1) (.mem (.var 0) ⟨j, Nat.lt_succ_self j⟩)
      ((eqRel_at i1 i2).mpr ha) hm
  let setOfIdx (j : ℕ) : Set M := {x | Quotient.liftOn x (memRel j) (memRel_wd j)}
  let 𝔄 : L2Struct :=
    { M := M
      zero := Quotient.mk hSetoid zeroC
      one := Quotient.mk hSetoid oneC
      add := Quotient.lift₂ (fun a b => Quotient.mk hSetoid (addC a b)) (fun _ _ _ _ => addC_wd)
      mul := Quotient.lift₂ (fun a b => Quotient.mk hSetoid (mulC a b)) (fun _ _ _ _ => mulC_wd)
      lt := Quotient.lift₂ ltRel ltRel_wd
      sets := Set.range setOfIdx }
  have hterm : ∀ {m : ℕ} (a : Fin m → ℕ) (t : L2Term m),
      ∃ c : ℕ, l2Eval 𝔄 (fun i => Quotient.mk hSetoid (a i)) t = Quotient.mk hSetoid c ∧
        ∀ {N : ℕ} (hc : c < N) (ha : ∀ i, a i < N),
          holds (.eq (.var ⟨c, hc⟩) (t.rename fun i => ⟨a i, ha i⟩) : L2Formula N 0) := by
    intro m a t; induction t with
    | var i =>
        exact ⟨a i, rfl, fun _ _ => holds_of_derives _ (.eqRefl _)⟩
    | zero =>
        exact ⟨zeroC, rfl, fun hc _ => by
          simpa [L2Term.rename] using pickConst_spec (.zero : L2Term 0) hc (Nat.zero_le _)⟩
    | one =>
        exact ⟨oneC, rfl, fun hc _ => by
          simpa [L2Term.rename] using pickConst_spec (.one : L2Term 0) hc (Nat.zero_le _)⟩
    | add s t ihs iht =>
        obtain ⟨cs, es, hs⟩ := ihs; obtain ⟨ct, et, ht⟩ := iht
        refine ⟨addC cs ct, ?_, fun {N} hc ha => ?_⟩
        · change 𝔄.add _ _ = _; rw [es, et]; rfl
        · let N' := max N (max cs ct + 1)
          have hcs : cs < N' := by omega
          have hct : ct < N' := by omega
          have hc' : addC cs ct < N' := by omega
          have ha' : ∀ i, a i < N' := fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)
          have h0 : holds (.eq (.var ⟨addC cs ct, hc'⟩)
              (.add (.var ⟨cs, hcs⟩) (.var ⟨ct, hct⟩)) : L2Formula N' 0) := by
            simpa [L2Term.rename] using pickConst_spec _ hc' (Nat.succ_le_of_lt (max_lt hcs hct))
          have h2 : holds (.eq (.var ⟨addC cs ct, hc'⟩)
              (.add (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩)) :
              L2Formula N' 0) :=
            eq_trans_holds h0 (eq_add_holds (hs hcs ha') (ht hct ha'))
          have hleN : N ≤ N' := Nat.le_max_left N (max cs ct + 1)
          have hren : holds ((.eq (.var ⟨addC cs ct, hc⟩)
              ((L2Term.add s t).rename fun i => ⟨a i, ha i⟩) : L2Formula N 0).rename
              (Fin.castLE hleN) (Fin.castLE (le_refl 0))) := by
            simpa [L2Formula.rename, L2Term.rename, l2Term_rename_comp, Function.comp_def] using h2
          exact (holds_rename_cast hleN (le_refl 0) _).mp hren
    | mul s t ihs iht =>
        obtain ⟨cs, es, hs⟩ := ihs; obtain ⟨ct, et, ht⟩ := iht
        refine ⟨mulC cs ct, ?_, fun {N} hc ha => ?_⟩
        · change 𝔄.mul _ _ = _; rw [es, et]; rfl
        · let N' := max N (max cs ct + 1)
          have hcs : cs < N' := by omega
          have hct : ct < N' := by omega
          have hc' : mulC cs ct < N' := by omega
          have ha' : ∀ i, a i < N' := fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)
          have h0 : holds (.eq (.var ⟨mulC cs ct, hc'⟩)
              (.mul (.var ⟨cs, hcs⟩) (.var ⟨ct, hct⟩)) : L2Formula N' 0) := by
            simpa [L2Term.rename] using pickConst_spec _ hc' (Nat.succ_le_of_lt (max_lt hcs hct))
          have h2 : holds (.eq (.var ⟨mulC cs ct, hc'⟩)
              (.mul (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩)) :
              L2Formula N' 0) :=
            eq_trans_holds h0 (eq_mul_holds (hs hcs ha') (ht hct ha'))
          have hleN : N ≤ N' := Nat.le_max_left N (max cs ct + 1)
          have hren : holds ((.eq (.var ⟨mulC cs ct, hc⟩)
              ((L2Term.mul s t).rename fun i => ⟨a i, ha i⟩) : L2Formula N 0).rename
              (Fin.castLE hleN) (Fin.castLE (le_refl 0))) := by
            simpa [L2Formula.rename, L2Term.rename, l2Term_rename_comp, Function.comp_def] using h2
          exact (holds_rename_cast hleN (le_refl 0) _).mp hren
  have boundFin : ∀ {n : ℕ} (f : Fin n → ℕ), ∃ B : ℕ, ∀ i, f i < B := by
    intro n; induction n with
    | zero => exact fun _ => ⟨1, fun i => i.elim0⟩
    | succ n ih =>
        intro f; obtain ⟨B, hB⟩ := ih (fun i => f i.succ)
        exact ⟨max (f 0) B + 1, Fin.cases (by omega) (fun i => by have := hB i; omega)⟩
  -- Truth lemma!
  have htruth : ∀ {m k : ℕ} (θ : L2Formula m k) (a : Fin m → ℕ) (b : Fin k → ℕ)
      {N K : ℕ} (ha : ∀ i, a i < N) (hb : ∀ j, b j < K),
      l2Sat 𝔄 (fun i => Quotient.mk hSetoid (a i)) (fun j => ⟨setOfIdx (b j), b j, rfl⟩) θ ↔
        holds (θ.rename (fun i => ⟨a i, ha i⟩) (fun j => ⟨b j, hb j⟩) : L2Formula N K) := by
    intro m k θ; induction θ with
    | falsum => intro _ _ _ _ _ _; exact ⟨False.elim, holds_not_falsum⟩
    | eq s t =>
        intro a b N K ha hb
        obtain ⟨cs, es, hs⟩ := hterm a s; obtain ⟨ct, et, ht⟩ := hterm a t
        simp only [l2Sat, es, et, Quotient.eq (r := hSetoid)]
        let N' := max N (max cs ct + 1)
        have hcs : cs < N' := by omega
        have hct : ct < N' := by omega
        have ha' : ∀ i, a i < N' := fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)
        change eqRel cs ct ↔ _
        rw [← eqRel_at hcs hct]
        have e1 := hs hcs ha'; have e2 := ht hct ha'
        have hiff : holds (.eq (.var ⟨cs, hcs⟩) (.var ⟨ct, hct⟩) : L2Formula N' 0) ↔
            holds (.eq (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩) :
              L2Formula N' 0) :=
          ⟨fun h => eq_trans_holds (eq_symm_holds e1) (eq_trans_holds h e2),
            fun h => eq_trans_holds e1 (eq_trans_holds h (eq_symm_holds e2))⟩
        have t1 := holds_rename_cast (Nat.le_max_left N (max cs ct + 1)) (le_refl 0)
          (.eq (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) : L2Formula N 0)
        have t2 := holds_rename_cast (le_refl N) (Nat.zero_le K)
          (.eq (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) : L2Formula N 0)
        have t1' : holds (.eq (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩) :
            L2Formula N' 0) ↔
            holds (.eq (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
              L2Formula N 0) := by
          simpa [L2Formula.rename, l2Term_rename_comp, Function.comp_def] using t1
        have t2' : holds (.eq (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
            L2Formula N K) ↔
            holds (.eq (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
              L2Formula N 0) := by
          simpa [L2Formula.rename, l2Term_rename_id] using t2
        exact hiff.trans (t1'.trans t2'.symm)
    | lt s t =>
        intro a b N K ha hb
        obtain ⟨cs, es, hs⟩ := hterm a s; obtain ⟨ct, et, ht⟩ := hterm a t
        change 𝔄.lt (l2Eval 𝔄 _ s) (l2Eval 𝔄 _ t) ↔ _
        rw [es, et]; change ltRel cs ct ↔ _
        let N' := max N (max cs ct + 1)
        have hcs : cs < N' := by omega
        have hct : ct < N' := by omega
        have ha' : ∀ i, a i < N' := fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)
        rw [← ltRel_at hcs hct]
        have e1 := hs hcs ha'; have e2 := ht hct ha'
        have lt_cong : ∀ {u₁ u₂ v₁ v₂ : L2Term N'},
            holds (.eq u₁ u₂ : L2Formula N' 0) → holds (.eq v₁ v₂ : L2Formula N' 0) →
            holds (.lt u₁ v₁ : L2Formula N' 0) → holds (.lt u₂ v₂ : L2Formula N' 0) :=
          fun {u₁ u₂ v₁ v₂} hu hv hl => by
            have h1 : holds (.lt u₂ v₁ : L2Formula N' 0) := by
              simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using
                eq_sub_holds (k := 0) (.lt (.var 0) (v₁.rename Fin.succ)) hu
                  (by simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using hl)
            simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using
              eq_sub_holds (k := 0) (.lt (u₂.rename Fin.succ) (.var 0)) hv
                (by simpa [L2Formula.instNat, L2Formula.substNat, L2Term.subst, subst_wk] using h1)
        have hiff : holds (.lt (.var ⟨cs, hcs⟩) (.var ⟨ct, hct⟩) : L2Formula N' 0) ↔
            holds (.lt (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩) :
              L2Formula N' 0) :=
          ⟨lt_cong e1 e2, lt_cong (eq_symm_holds e1) (eq_symm_holds e2)⟩
        have t1 := holds_rename_cast (Nat.le_max_left N (max cs ct + 1)) (le_refl 0)
          (.lt (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) : L2Formula N 0)
        have t2 := holds_rename_cast (le_refl N) (Nat.zero_le K)
          (.lt (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) : L2Formula N 0)
        have t1' : holds (.lt (s.rename fun i => ⟨a i, ha' i⟩) (t.rename fun i => ⟨a i, ha' i⟩) :
            L2Formula N' 0) ↔
            holds (.lt (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
              L2Formula N 0) := by
          simpa [L2Formula.rename, l2Term_rename_comp, Function.comp_def] using t1
        have t2' : holds (.lt (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
            L2Formula N K) ↔
            holds (.lt (s.rename fun i => ⟨a i, ha i⟩) (t.rename fun i => ⟨a i, ha i⟩) :
              L2Formula N 0) := by
          simpa [L2Formula.rename, l2Term_rename_id] using t2
        exact hiff.trans (t1'.trans t2'.symm)
    | mem t X =>
        intro a b N K ha hb
        obtain ⟨ct, et, ht⟩ := hterm a t
        change l2Eval 𝔄 _ t ∈ setOfIdx (b X) ↔ _
        rw [et]; change memRel (b X) ct ↔ _
        let N' := max N (ct + 1)
        have hct : ct < N' := by omega
        have ha' : ∀ i, a i < N' := fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)
        rw [← memRel_at hct (hb X)]
        have e1 := ht hct ha'
        have hiff : holds (.mem (.var ⟨ct, hct⟩) ⟨b X, hb X⟩ : L2Formula N' K) ↔
            holds (.mem (t.rename fun i => ⟨a i, ha' i⟩) ⟨b X, hb X⟩ : L2Formula N' K) :=
          ⟨fun h => eq_sub_holds (k := K) (.mem (.var 0) ⟨b X, hb X⟩) e1 h,
            fun h => eq_sub_holds (k := K) (.mem (.var 0) ⟨b X, hb X⟩) (eq_symm_holds e1) h⟩
        have t1 := holds_rename_cast (Nat.le_max_left N (ct + 1)) (le_refl K)
          (.mem (t.rename fun i => ⟨a i, ha i⟩) ⟨b X, hb X⟩ : L2Formula N K)
        exact hiff.trans (by simpa [L2Formula.rename, l2Term_rename_comp, Function.comp_def] using t1)
    | imp φ ψ ih1 ih2 =>
        intro a b N K ha hb
        simp only [l2Sat, L2Formula.rename, ih1 a b ha hb, ih2 a b ha hb]
        constructor
        · intro h
          rcases holds_or (φ.rename (fun i => ⟨a i, ha i⟩) (fun j => ⟨b j, hb j⟩)) with hφ | hnφ
          · exact holds_mp (holds_of_derives _ (.impI (.impI (.hyp (List.mem_cons_of_mem _
              List.mem_cons_self))))) (h hφ)
          · exact holds_mp (holds_of_derives _ (.impI (.impI (l2Derives_exfalso
              (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
                (.hyp List.mem_cons_self)))))) hnφ
        · exact holds_mp
    | @allNat m' k' φ ih =>
        intro a b N K ha hb
        constructor
        · intro h
          by_contra hnot
          obtain ⟨c, hm, hc⟩ := holds_wit_nat _ ((holds_not_iff _).mpr hnot)
          rw [holds_not_iff] at hc
          have ha' : ∀ i : Fin (m' + 1), (Fin.cases c a : Fin (m' + 1) → ℕ) i < c + 1 :=
            Fin.cases (Nat.lt_succ_self c) (fun i => lt_of_lt_of_le (ha i) hm)
          have ea : (fun i : Fin (m' + 1) => Quotient.mk hSetoid
              ((Fin.cases c a : Fin (m' + 1) → ℕ) i)) =
              Fin.cases (Quotient.mk hSetoid c) (fun i => Quotient.mk hSetoid (a i)) :=
            funext (Fin.cases rfl (fun _ => rfl))
          have hh := (ih (Fin.cases c a) b ha' hb).mp (by rw [ea]; exact h (Quotient.mk hSetoid c))
          refine hc ?_
          rw [l2Formula_rename_comp]
          convert hh using 2
          · funext i; exact Fin.cases rfl (fun _ => rfl) i
          · funext j; rfl
        · intro h x
          refine Quotient.inductionOn x fun c => ?_
          let N' := max N (c + 1)
          have hcN : c < N' := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_max_right _ _)
          have ha' : ∀ i : Fin (m' + 1), (Fin.cases c a : Fin (m' + 1) → ℕ) i < N' :=
            Fin.cases hcN (fun i => lt_of_lt_of_le (ha i) (Nat.le_max_left _ _))
          have h' : holds ((.allNat φ : L2Formula m' k').rename
              (fun i => ⟨a i, lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)⟩)
              (fun j => ⟨b j, hb j⟩) : L2Formula N' K) := by
            have := (holds_rename_cast (Nat.le_max_left N (c + 1)) (le_refl K) _).mpr h
            simpa [l2Formula_rename_comp, Function.comp_def] using this
          have hinst : holds ((φ.rename
              (finLift fun i => ⟨a i, lt_of_lt_of_le (ha i) (Nat.le_max_left _ _)⟩)
              (fun j => ⟨b j, hb j⟩) : L2Formula (N' + 1) K).instNat (.var ⟨c, hcN⟩)) :=
            holds_mp (holds_of_derives _ (.impI (.allNatE _ (.hyp List.mem_cons_self)))) h'
          rw [l2Formula_instNat_var, l2Formula_rename_comp] at hinst
          have ea : (fun i : Fin (m' + 1) => Quotient.mk hSetoid
              ((Fin.cases c a : Fin (m' + 1) → ℕ) i)) =
              Fin.cases (Quotient.mk hSetoid c) (fun i => Quotient.mk hSetoid (a i)) :=
            funext (Fin.cases rfl (fun _ => rfl))
          rw [← ea]; refine (ih (Fin.cases c a) b ha' hb).mpr ?_
          convert hinst using 2
          · funext i; exact Fin.cases rfl (fun _ => rfl) i
          · funext j; rfl
    | @allSet m' k' φ ih =>
        intro a b N K ha hb
        constructor
        · intro h
          by_contra hnot
          obtain ⟨c, hk, hc⟩ := holds_wit_set _ ((holds_not_iff _).mpr hnot)
          rw [holds_not_iff] at hc
          have hb' : ∀ j : Fin (k' + 1), (Fin.cases c b : Fin (k' + 1) → ℕ) j < c + 1 :=
            Fin.cases (Nat.lt_succ_self c) (fun j => lt_of_lt_of_le (hb j) hk)
          have eb : (fun j : Fin (k' + 1) => (⟨setOfIdx ((Fin.cases c b : Fin (k' + 1) → ℕ) j),
              (Fin.cases c b : Fin (k' + 1) → ℕ) j, rfl⟩ : 𝔄.sets)) =
              Fin.cases ⟨setOfIdx c, c, rfl⟩ (fun j => ⟨setOfIdx (b j), b j, rfl⟩) :=
            funext (Fin.cases rfl (fun _ => rfl))
          have hh := (ih a (Fin.cases c b) ha hb').mp (by rw [eb]; exact h ⟨setOfIdx c, c, rfl⟩)
          refine hc ?_
          rw [l2Formula_rename_comp]
          convert hh using 2
          · funext i; rfl
          · funext j; exact Fin.cases rfl (fun _ => rfl) j
        · intro h X
          rcases X with ⟨_, c, rfl⟩
          let K' := max K (c + 1)
          have hcK : c < K' := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_max_right _ _)
          have hb' : ∀ j : Fin (k' + 1), (Fin.cases c b : Fin (k' + 1) → ℕ) j < K' :=
            Fin.cases hcK (fun j => lt_of_lt_of_le (hb j) (Nat.le_max_left _ _))
          have h' : holds ((.allSet φ : L2Formula m' k').rename
              (fun i => ⟨a i, ha i⟩)
              (fun j => ⟨b j, lt_of_lt_of_le (hb j) (Nat.le_max_left _ _)⟩) : L2Formula N K') := by
            have := (holds_rename_cast (le_refl N) (Nat.le_max_left K (c + 1)) _).mpr h
            simpa [l2Formula_rename_comp, Function.comp_def] using this
          have hinst : holds ((φ.rename (fun i => ⟨a i, ha i⟩)
              (finLift fun j => ⟨b j, lt_of_lt_of_le (hb j) (Nat.le_max_left _ _)⟩) :
              L2Formula N (K' + 1)).instSet ⟨c, hcK⟩) :=
            holds_mp (holds_of_derives _ (.impI (.allSetE _ (.hyp List.mem_cons_self)))) h'
          simp only [L2Formula.instSet, l2Formula_rename_comp] at hinst
          have eb : (fun j : Fin (k' + 1) => (⟨setOfIdx ((Fin.cases c b : Fin (k' + 1) → ℕ) j),
              (Fin.cases c b : Fin (k' + 1) → ℕ) j, rfl⟩ : 𝔄.sets)) =
              Fin.cases ⟨setOfIdx c, c, rfl⟩ (fun j => ⟨setOfIdx (b j), b j, rfl⟩) :=
            funext (Fin.cases rfl (fun _ => rfl))
          rw [← eb]; refine (ih a (Fin.cases c b) ha hb').mpr ?_
          convert hinst using 2
          · funext i; rfl
          · funext j; exact Fin.cases rfl (fun _ => rfl) j
  have hsent : ∀ ψ : L2Sentence, l2Sat 𝔄 Fin.elim0 Fin.elim0 ψ ↔ holds ψ := by
    intro ψ
    have h0 := htruth ψ Fin.elim0 Fin.elim0 (N := 0) (K := 0)
      (fun i => i.elim0) (fun j => j.elim0)
    have e1 : (fun i : Fin 0 => Quotient.mk hSetoid (Fin.elim0 i)) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun j : Fin 0 => (⟨setOfIdx (Fin.elim0 j), _, rfl⟩ : 𝔄.sets)) = Fin.elim0 :=
      funext fun j => j.elim0
    have e3 : (fun i : Fin 0 => (⟨Fin.elim0 i, i.elim0⟩ : Fin 0)) = id := funext fun i => i.elim0
    rw [e1, e2, e3, l2Formula_rename_id] at h0; exact h0
  have hcast0 : (Fin.castLE (Nat.zero_le 1) : Fin 0 → Fin 1) = Fin.elim0 :=
    funext fun i => i.elim0
  refine ⟨𝔄, Function.Surjective.countable Quot.mk_surjective,
    (Set.countable_range setOfIdx).to_subtype, fun ψ hψ => ?_, ?_⟩
  · exact (hsent ψ).mpr ⟨0, Nat.zero_le 1, Nat.zero_le 1, by rw [hcast0]; exact .ax hψ⟩
  · rw [hsent, ← holds_not_iff]
    exact ⟨0, Nat.zero_le 1, Nat.zero_le 1, by rw [hcast0]; exact .hyp List.mem_cons_self⟩

/-! ### Part 2: Arithmetic, Cantor pairing, and `R_0` in countable models of `ACA_0` -/

section ACAModelSec

variable (𝔄 : L2Struct)

private def IsACA (𝔄 : L2Struct) : Prop :=
  ∀ ψ : L2Sentence, ACA0 ψ → l2Sat 𝔄 Fin.elim0 Fin.elim0 ψ

/-- Arithmetically definable `n`-ary predicates in `𝔄` (with arbitrary set parameters in `𝔄.sets`
and no set quantifiers). -/
private def ArithPred {n : ℕ} (R : (Fin n → 𝔄.M) → Prop) : Prop :=
  ∃ (k : ℕ) (φ : L2Formula n k) (_ : φ.IsArith) (A : Fin k → 𝔄.sets),
    ∀ a, R a ↔ l2Sat 𝔄 a A φ

private def joinSets {k₁ k₂ : ℕ} (A₁ : Fin k₁ → 𝔄.sets) (A₂ : Fin k₂ → 𝔄.sets) :
    Fin (k₁ + k₂) → 𝔄.sets :=
  Fin.addCases A₁ A₂

private lemma isArith_rename :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') {φ : L2Formula m k},
      φ.IsArith → (φ.rename ξ ζ).IsArith
  | _, _, _, _, _, _, .falsum, _ => trivial
  | _, _, _, _, _, _, .eq _ _, _ => trivial
  | _, _, _, _, _, _, .lt _ _, _ => trivial
  | _, _, _, _, _, _, .mem _ _, _ => trivial
  | _, _, _, _, ξ, ζ, .imp _ _, h => And.intro (isArith_rename ξ ζ h.1) (isArith_rename ξ ζ h.2)
  | _, _, _, _, ξ, ζ, .allNat _, h => isArith_rename (finLift ξ) ζ h

private lemma isArith_substNat :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') {φ : L2Formula m k},
      φ.IsArith → (φ.substNat θ).IsArith
  | _, _, _, _, .falsum, _ => trivial
  | _, _, _, _, .eq _ _, _ => trivial
  | _, _, _, _, .lt _ _, _ => trivial
  | _, _, _, _, .mem _ _, _ => trivial
  | _, _, _, θ, .imp _ _, h => And.intro (isArith_substNat θ h.1) (isArith_substNat θ h.2)
  | _, _, _, θ, .allNat _, h => isArith_substNat (l2LiftSub θ) h

private lemma l2Eval_subst {m m' : ℕ} (θ : Fin m → L2Term m') (a : Fin m' → 𝔄.M) (t : L2Term m) :
    l2Eval 𝔄 a (t.subst θ) = l2Eval 𝔄 (fun i => l2Eval 𝔄 a (θ i)) t := by
  induction t <;> simp [L2Term.subst, l2Eval, *]

private lemma l2Sat_substNat :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') (a : Fin m' → 𝔄.M) (A : Fin k → 𝔄.sets)
      (φ : L2Formula m k),
      l2Sat 𝔄 a A (φ.substNat θ) ↔ l2Sat 𝔄 (fun i => l2Eval 𝔄 a (θ i)) A φ
  | _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, _, _, _, _, .eq _ _ => by simp [L2Formula.substNat, l2Sat, l2Eval_subst]
  | _, _, _, _, _, _, .lt _ _ => by simp [L2Formula.substNat, l2Sat, l2Eval_subst]
  | _, _, _, _, _, _, .mem _ _ => by simp [L2Formula.substNat, l2Sat, l2Eval_subst]
  | _, _, _, θ, a, A, .imp φ ψ => by
      simp [L2Formula.substNat, l2Sat, l2Sat_substNat θ a A φ, l2Sat_substNat θ a A ψ]
  | _, _, _, θ, a, A, .allNat φ => by
      refine forall_congr' fun x => (l2Sat_substNat (l2LiftSub θ) (Fin.cases x a) A φ).trans ?_
      have e : (fun i => l2Eval 𝔄 (Fin.cases x a) (l2LiftSub θ i)) =
          Fin.cases x (fun i => l2Eval 𝔄 a (θ i)) :=
        funext (Fin.cases rfl (fun i => by simp [l2LiftSub, l2Eval_rename]; rfl))
      rw [e]
  | _, _, _, θ, a, A, .allSet φ =>
      forall_congr' fun X => l2Sat_substNat θ a (Fin.cases X A) φ

variable {𝔄}

private lemma ap_congr {n : ℕ} {P Q : (Fin n → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (he : ∀ a, Q a ↔ P a) : ArithPred 𝔄 Q :=
  let ⟨k, φ, hφ, A, e⟩ := hP; ⟨k, φ, hφ, A, fun a => (he a).trans (e a)⟩

private lemma ap_false {n : ℕ} : ArithPred 𝔄 (fun _ : Fin n → 𝔄.M => False) :=
  ⟨0, .falsum, trivial, Fin.elim0, fun _ => Iff.rfl⟩

private lemma ap_imp {n : ℕ} {P Q : (Fin n → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (hQ : ArithPred 𝔄 Q) : ArithPred 𝔄 (fun a => P a → Q a) := by
  rcases hP with ⟨k₁, φ, hφ, A₁, eφ⟩; rcases hQ with ⟨k₂, ψ, hψ, A₂, eψ⟩
  refine ⟨k₁ + k₂, .imp (φ.rename id (Fin.castAdd k₂)) (ψ.rename id (Fin.natAdd k₁)),
    ⟨isArith_rename _ _ hφ, isArith_rename _ _ hψ⟩, joinSets 𝔄 A₁ A₂, fun a => ?_⟩
  simp only [l2Sat, l2Sat_rename, Function.comp_id, eφ, eψ]
  have e1 : joinSets 𝔄 A₁ A₂ ∘ Fin.castAdd k₂ = A₁ := funext fun i => Fin.addCases_left (motive := fun _ => 𝔄.sets) i
  have e2 : joinSets 𝔄 A₁ A₂ ∘ Fin.natAdd k₁ = A₂ := funext fun i => Fin.addCases_right (motive := fun _ => 𝔄.sets) i
  rw [e1, e2]

private lemma ap_not {n : ℕ} {P : (Fin n → 𝔄.M) → Prop} (hP : ArithPred 𝔄 P) :
    ArithPred 𝔄 (fun a => ¬ P a) := ap_imp hP ap_false

private lemma ap_true {n : ℕ} : ArithPred 𝔄 (fun _ : Fin n → 𝔄.M => True) := by
  simpa using ap_not (ap_false (𝔄 := 𝔄) (n := n))

private lemma ap_and {n : ℕ} {P Q : (Fin n → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (hQ : ArithPred 𝔄 Q) : ArithPred 𝔄 (fun a => P a ∧ Q a) := by
  have h := ap_not (ap_imp hP (ap_not hQ))
  exact let ⟨k, φ, hφ, A, e⟩ := h; ⟨k, φ, hφ, A, fun a => by simpa [Classical.not_imp] using e a⟩

private lemma ap_or {n : ℕ} {P Q : (Fin n → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (hQ : ArithPred 𝔄 Q) : ArithPred 𝔄 (fun a => P a ∨ Q a) := by
  exact ap_congr (ap_imp (ap_not hP) hQ) fun _ => Classical.or_iff_not_imp_left

private lemma ap_iff {n : ℕ} {P Q : (Fin n → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (hQ : ArithPred 𝔄 Q) : ArithPred 𝔄 (fun a => P a ↔ Q a) :=
  let ⟨k, φ, hφ, A, e⟩ := ap_and (ap_imp hP hQ) (ap_imp hQ hP)
  ⟨k, φ, hφ, A, fun a => iff_iff_implies_and_implies.trans (e a)⟩

private lemma ap_all {n : ℕ} {P : (Fin (n + 1) → 𝔄.M) → Prop} (hP : ArithPred 𝔄 P) :
    ArithPred 𝔄 (fun a => ∀ x : 𝔄.M, P (Fin.cases x a)) := by
  rcases hP with ⟨k, φ, hφ, A, e⟩
  exact ⟨k, .allNat φ, hφ, A, fun a => forall_congr' fun x => e (Fin.cases x a)⟩

private lemma ap_ex {n : ℕ} {P : (Fin (n + 1) → 𝔄.M) → Prop} (hP : ArithPred 𝔄 P) :
    ArithPred 𝔄 (fun a => ∃ x : 𝔄.M, P (Fin.cases x a)) := by
  rcases ap_not (ap_all (ap_not hP)) with ⟨k, φ, hφ, A, e⟩
  exact ⟨k, φ, hφ, A, fun a => (by simp : (∃ x, P (Fin.cases x a)) ↔ _).trans (e a)⟩

private lemma ap_eq {n : ℕ} (s t : L2Term n) :
    ArithPred 𝔄 (fun a => l2Eval 𝔄 a s = l2Eval 𝔄 a t) :=
  ⟨0, .eq s t, trivial, Fin.elim0, fun _ => Iff.rfl⟩

private lemma ap_lt {n : ℕ} (s t : L2Term n) :
    ArithPred 𝔄 (fun a => 𝔄.lt (l2Eval 𝔄 a s) (l2Eval 𝔄 a t)) :=
  ⟨0, .lt s t, trivial, Fin.elim0, fun _ => Iff.rfl⟩

private lemma ap_le {n : ℕ} (s t : L2Term n) :
    ArithPred 𝔄 (fun a => 𝔄.lt (l2Eval 𝔄 a s) (l2Eval 𝔄 a t) ∨
      l2Eval 𝔄 a s = l2Eval 𝔄 a t) :=
  ap_or (ap_lt s t) (ap_eq s t)

private lemma ap_mem {n : ℕ} (t : L2Term n) {S : Set 𝔄.M} (hS : S ∈ 𝔄.sets) :
    ArithPred 𝔄 (fun a => l2Eval 𝔄 a t ∈ S) :=
  ⟨1, .mem t 0, trivial, fun _ => ⟨S, hS⟩, fun _ => Iff.rfl⟩

private lemma ap_const {n : ℕ} (c : 𝔄.M) {P : (Fin (n + 1) → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) (h : IsACA 𝔄) : ArithPred 𝔄 (fun a => P (Fin.cases c a)) := by
  -- Encode a single element `c` via its singleton `{c} ∈ 𝔄.sets`!
  have hsing : ({c} : Set 𝔄.M) ∈ 𝔄.sets := by
    have hax := h _ (ACA0.arithComp (.eq (.var 0) (.var 1) : L2Formula 2 0) trivial)
    have hc := ((l2Sat_closeNat 𝔄 _ Fin.elim0).mp ((l2Sat_closeSet 𝔄 _).mp hax Fin.elim0)) (fun _ => c)
    simp only [l2ExSet, l2Not, l2Sat] at hc
    rcases Classical.not_forall.mp hc with ⟨⟨S, hS⟩, hiff0⟩
    have hiff1 := Classical.not_not.mp hiff0
    have hiff : ∀ x, (x ∈ S → x = c) ∧ (x = c → x ∈ S) := fun x => by
      have hx := hiff1 x
      simp only [l2Iff, l2And, l2Not, l2Sat, L2Formula.wkSet, l2Sat_rename, l2Eval,
        Function.comp_id] at hx
      rcases Classical.not_imp.mp hx with ⟨h1, h2⟩
      exact ⟨h1, Classical.not_not.mp h2⟩
    have heqS : ({c} : Set 𝔄.M) = S := by
      ext x; exact ⟨fun hx' => (hiff x).2 hx', fun hm => (hiff x).1 hm⟩
    exact heqS ▸ hS
  rcases ap_ex (ap_and (ap_mem (.var 0) hsing) hP) with ⟨k, φ, hφ, A, e⟩
  exact ⟨k, φ, hφ, A, fun a => ⟨fun hp => (e a).mp ⟨c, rfl, hp⟩,
    fun hsat => by rcases (e a).mpr hsat with ⟨x, rfl, hp⟩; exact hp⟩⟩

/-- Arithmetically definable subsets belong to `𝔄.sets`. -/
private lemma sets_of_ap (h : IsACA 𝔄) {P : 𝔄.M → Prop}
    (hP : ArithPred 𝔄 (fun a : Fin 1 → 𝔄.M => P (a 0))) : {x | P x} ∈ 𝔄.sets := by
  rcases hP with ⟨k, φ, hφ, A, e⟩
  have hax := h _ (ACA0.arithComp φ hφ)
  have hc := (l2Sat_closeNat 𝔄 _ A).mp ((l2Sat_closeSet 𝔄 _).mp hax A) Fin.elim0
  simp only [l2ExSet, l2Not, l2Sat] at hc
  rcases Classical.not_forall.mp hc with ⟨⟨S, hS⟩, hiff0⟩
  have hiff1 := Classical.not_not.mp hiff0
  have hiff : ∀ x, (x ∈ S → l2Sat 𝔄 (Fin.cases x Fin.elim0) (Fin.cases ⟨S, hS⟩ A) φ.wkSet) ∧
      (l2Sat 𝔄 (Fin.cases x Fin.elim0) (Fin.cases ⟨S, hS⟩ A) φ.wkSet → x ∈ S) := fun x => by
    have hx := hiff1 x
    simp only [l2Iff, l2And, l2Not, l2Sat, l2Eval] at hx
    rcases Classical.not_imp.mp hx with ⟨h1, h2⟩
    exact ⟨h1, Classical.not_not.mp h2⟩
  have heqS : {x | P x} = S := by
    ext x; have hx := hiff x
    simp only [L2Formula.wkSet, l2Sat_rename, Function.comp_id] at hx
    have eA : (Fin.cases (⟨S, hS⟩ : 𝔄.sets) A : Fin (k + 1) → 𝔄.sets) ∘ Fin.succ = A :=
      funext fun _ => rfl
    rw [eA] at hx
    exact (e (Fin.cases x Fin.elim0)).trans ⟨hx.2, hx.1⟩
  exact heqS ▸ hS

/-- Arithmetical comprehension with extra parameters. -/
private lemma ap_param (h : IsACA 𝔄) {m : ℕ} (p : Fin m → 𝔄.M)
    {P : (Fin (m + 1) → 𝔄.M) → Prop} (hP : ArithPred 𝔄 P) :
    {x | P (Fin.cases x p)} ∈ 𝔄.sets := by
  refine sets_of_ap h ?_
  induction m with
  | zero =>
      rcases hP with ⟨k, φ, hφ, A, e⟩
      refine ⟨k, φ, hφ, A, fun a => ?_⟩
      convert e a using 2; funext i; exact Fin.cases rfl (fun j => j.elim0) i
  | succ m ih =>
      let Q : (Fin (m + 1 + 1) → 𝔄.M) → Prop := fun b =>
        P (Fin.cases (b 1) (Fin.cases (b 0) (fun i => b i.succ.succ)))
      have hQ : ArithPred 𝔄 Q := by
        rcases hP with ⟨k, φ, hφ, A, e⟩
        let σ : Fin (m + 1 + 1) → Fin (m + 1 + 1) :=
          Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
        refine ⟨k, φ.rename σ id, isArith_rename _ _ hφ, A, fun b => ?_⟩
        rw [l2Sat_rename, Function.comp_id]; convert e (b ∘ σ) using 2
        funext i; exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
      have h1 := ap_const (p 0) hQ h
      have h2 := ih (fun i => p i.succ) h1
      rcases h2 with ⟨k, φ, hφ, A, e⟩
      refine ⟨k, φ, hφ, A, fun a => (Iff.of_eq ?_).trans (e a)⟩
      dsimp only [Q]; congr 1; funext i
      exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

private lemma set_ind (h : IsACA 𝔄) {S : Set 𝔄.M} (hS : S ∈ 𝔄.sets)
    (h0 : 𝔄.zero ∈ S) (hs : ∀ x, x ∈ S → 𝔄.add x 𝔄.one ∈ S) : ∀ x, x ∈ S :=
  h _ ACA0.setInd ⟨S, hS⟩ h0 hs

private lemma ap_ind (h : IsACA 𝔄) {P : 𝔄.M → Prop}
    (hP : ArithPred 𝔄 (fun a : Fin 1 → 𝔄.M => P (a 0)))
    (h0 : P 𝔄.zero) (hs : ∀ x, P x → P (𝔄.add x 𝔄.one)) : ∀ x, P x :=
  set_ind h (sets_of_ap h hP) h0 hs

private lemma ap_ind_param (h : IsACA 𝔄) {m : ℕ} (p : Fin m → 𝔄.M)
    {P : (Fin (m + 1) → 𝔄.M) → Prop} (hP : ArithPred 𝔄 P)
    (h0 : P (Fin.cases 𝔄.zero p))
    (hs : ∀ x, P (Fin.cases x p) → P (Fin.cases (𝔄.add x 𝔄.one) p)) :
    ∀ x, P (Fin.cases x p) :=
  set_ind h (ap_param h p hP) h0 hs

private lemma ap_subst {m m' : ℕ} (θ : Fin m → L2Term m') {P : (Fin m → 𝔄.M) → Prop}
    (hP : ArithPred 𝔄 P) :
    ArithPred 𝔄 (fun a : Fin m' → 𝔄.M => P (fun i => l2Eval 𝔄 a (θ i))) := by
  rcases hP with ⟨k, φ, hφ, A, e⟩
  exact ⟨k, φ.substNat θ, isArith_substNat θ hφ, A, fun a => (e _).trans (l2Sat_substNat 𝔄 θ a A φ).symm⟩

private lemma ap_finAnd {n : ℕ} : ∀ (K : ℕ) {P : ℕ → (Fin n → 𝔄.M) → Prop},
    (∀ d < K, ArithPred 𝔄 (P d)) → ArithPred 𝔄 (fun a => ∀ d < K, P d a)
  | 0, _, _ => ap_congr ap_true fun _ => by simp
  | K + 1, P, hP => ap_congr
      (ap_and (ap_finAnd K fun d hd => hP d (Nat.lt_succ_of_lt hd)) (hP K (Nat.lt_succ_self K)))
      fun _ => ⟨fun h => ⟨fun d hd => h d (Nat.lt_succ_of_lt hd), h K (Nat.lt_succ_self K)⟩,
        fun ⟨h1, h2⟩ d hd => (Nat.lt_succ_iff_lt_or_eq.mp hd).elim (h1 d) fun e => e ▸ h2⟩

private lemma ap_finOr {n : ℕ} : ∀ (K : ℕ) {P : ℕ → (Fin n → 𝔄.M) → Prop},
    (∀ d < K, ArithPred 𝔄 (P d)) → ArithPred 𝔄 (fun a => ∃ d < K, P d a)
  | 0, _, _ => ap_congr ap_false fun _ => by simp
  | K + 1, P, hP => ap_congr
      (ap_or (ap_finOr K fun d hd => hP d (Nat.lt_succ_of_lt hd)) (hP K (Nat.lt_succ_self K)))
      fun _ => ⟨fun ⟨d, hd, hp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hd).elim
          (fun h => Or.inl ⟨d, h, hp⟩) (fun e => Or.inr (e ▸ hp)),
        fun o => o.elim (fun ⟨d, hd, hp⟩ => ⟨d, Nat.lt_succ_of_lt hd, hp⟩)
          (fun hp => ⟨K, Nat.lt_succ_self K, hp⟩)⟩

/-! #### Ordered commutative semiring + discrete PA properties from `IsACA` -/

private lemma aca_succ_ne_zero (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.add x 𝔄.one ≠ 𝔄.zero :=
  h _ ACA0.succNeZero x

private lemma aca_succ_inj (h : IsACA 𝔄) {x y : 𝔄.M} (e : 𝔄.add x 𝔄.one = 𝔄.add y 𝔄.one) :
    x = y := h _ ACA0.succInj x y e

private lemma aca_add_zero (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.add x 𝔄.zero = x := h _ ACA0.addZero x

private lemma aca_add_succ (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.add x (𝔄.add y 𝔄.one) = 𝔄.add (𝔄.add x y) 𝔄.one := h _ ACA0.addSucc x y

private lemma aca_mul_zero (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.mul x 𝔄.zero = 𝔄.zero :=
  h _ ACA0.mulZero x

private lemma aca_mul_succ (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.mul x (𝔄.add y 𝔄.one) = 𝔄.add (𝔄.mul x y) x := h _ ACA0.mulSucc x y

private lemma aca_not_lt_zero (h : IsACA 𝔄) (x : 𝔄.M) : ¬ 𝔄.lt x 𝔄.zero :=
  h _ ACA0.notLtZero x

private lemma aca_lt_succ (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.lt x (𝔄.add y 𝔄.one) ↔ 𝔄.lt x y ∨ x = y := by
  have h0 : ¬ ((𝔄.lt x (𝔄.add y 𝔄.one) → ¬ 𝔄.lt x y → x = y) →
      ¬ ((¬ 𝔄.lt x y → x = y) → 𝔄.lt x (𝔄.add y 𝔄.one))) := h _ ACA0.ltSucc x y
  rw [Classical.not_imp, Classical.not_not] at h0
  exact ⟨fun hl => Classical.or_iff_not_imp_left.mpr (h0.1 hl),
    fun o => h0.2 fun hnl => o.elim (fun hl => False.elim (hnl hl)) id⟩

private lemma ap_ind1 (h : IsACA 𝔄) (x : 𝔄.M) {P : 𝔄.M → 𝔄.M → Prop}
    (hP : ArithPred 𝔄 (fun a : Fin 2 → 𝔄.M => P (a 1) (a 0)))
    (h0 : P x 𝔄.zero) (hs : ∀ z, P x z → P x (𝔄.add z 𝔄.one)) : ∀ z, P x z :=
  ap_ind_param h (fun _ : Fin 1 => x) (P := fun a => P (a 1) (a 0)) hP h0 hs

private lemma ap_ind2 (h : IsACA 𝔄) (x y : 𝔄.M) {P : 𝔄.M → 𝔄.M → 𝔄.M → Prop}
    (hP : ArithPred 𝔄 (fun a : Fin 3 → 𝔄.M => P (a 1) (a 2) (a 0)))
    (h0 : P x y 𝔄.zero) (hs : ∀ z, P x y z → P x y (𝔄.add z 𝔄.one)) : ∀ z, P x y z :=
  fun z => by
    have hz := ap_ind_param h (Fin.cases x fun _ : Fin 1 => y)
      (P := fun a => P (a 1) (a 2) (a 0)) hP
      (by change P x y 𝔄.zero; exact h0)
      (fun w ih => by change P x y w at ih; change P x y (𝔄.add w 𝔄.one); exact hs w ih) z
    exact hz

private lemma aca_zero_add (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.add 𝔄.zero x = x :=
  ap_ind h (P := fun z => 𝔄.add 𝔄.zero z = z) (ap_eq (.add .zero (.var 0)) (.var 0))
    (aca_add_zero h _) (fun _ ih => by rw [aca_add_succ h, ih]) x

private lemma aca_succ_add (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.add (𝔄.add x 𝔄.one) y = 𝔄.add (𝔄.add x y) 𝔄.one :=
  ap_ind1 h x (P := fun u v => 𝔄.add (𝔄.add u 𝔄.one) v = 𝔄.add (𝔄.add u v) 𝔄.one)
    (ap_eq (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one))
    (by rw [aca_add_zero h, aca_add_zero h])
    (fun _ ih => by rw [aca_add_succ h, ih, aca_add_succ h]) y

private lemma aca_add_comm (h : IsACA 𝔄) (x y : 𝔄.M) : 𝔄.add x y = 𝔄.add y x :=
  ap_ind1 h x (P := fun u v => 𝔄.add u v = 𝔄.add v u)
    (ap_eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    (by rw [aca_add_zero h, aca_zero_add h])
    (fun _ ih => by rw [aca_add_succ h, aca_succ_add h, ih]) y

private lemma aca_add_assoc (h : IsACA 𝔄) (x y z : 𝔄.M) :
    𝔄.add (𝔄.add x y) z = 𝔄.add x (𝔄.add y z) :=
  ap_ind2 h x y (P := fun u v w => 𝔄.add (𝔄.add u v) w = 𝔄.add u (𝔄.add v w))
    (ap_eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))))
    (by rw [aca_add_zero h, aca_add_zero h])
    (fun _ ih => by rw [aca_add_succ h, ih, aca_add_succ h, aca_add_succ h]) z

private lemma aca_zero_mul (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.mul 𝔄.zero x = 𝔄.zero :=
  ap_ind h (P := fun z => 𝔄.mul 𝔄.zero z = 𝔄.zero) (ap_eq (.mul .zero (.var 0)) .zero)
    (aca_mul_zero h _) (fun _ ih => by rw [aca_mul_succ h, ih, aca_add_zero h]) x

private lemma aca_succ_mul (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.mul (𝔄.add x 𝔄.one) y = 𝔄.add (𝔄.mul x y) y :=
  ap_ind1 h x (P := fun u v => 𝔄.mul (𝔄.add u 𝔄.one) v = 𝔄.add (𝔄.mul u v) v)
    (ap_eq (.mul (.add (.var 1) .one) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)))
    (by rw [aca_mul_zero h, aca_mul_zero h, aca_add_zero h])
    (fun z ih => by
      rw [aca_mul_succ h, ih, aca_mul_succ h, aca_add_assoc h, aca_add_assoc h]
      congr 1; rw [← aca_add_assoc h, aca_add_comm h z x, aca_add_assoc h]) y

private lemma aca_mul_comm (h : IsACA 𝔄) (x y : 𝔄.M) : 𝔄.mul x y = 𝔄.mul y x :=
  ap_ind1 h x (P := fun u v => 𝔄.mul u v = 𝔄.mul v u)
    (ap_eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    (by rw [aca_mul_zero h, aca_zero_mul h])
    (fun _ ih => by rw [aca_mul_succ h, aca_succ_mul h, ih]) y

private lemma aca_mul_one (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.mul x 𝔄.one = x := by
  rw [← aca_zero_add h 𝔄.one, aca_mul_succ h, aca_mul_zero h, aca_zero_add h]

private lemma aca_one_mul (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.mul 𝔄.one x = x := by
  rw [aca_mul_comm h, aca_mul_one h]

private lemma aca_left_distrib (h : IsACA 𝔄) (x y z : 𝔄.M) :
    𝔄.mul x (𝔄.add y z) = 𝔄.add (𝔄.mul x y) (𝔄.mul x z) :=
  ap_ind2 h x y (P := fun u v w => 𝔄.mul u (𝔄.add v w) = 𝔄.add (𝔄.mul u v) (𝔄.mul u w))
    (ap_eq (.mul (.var 1) (.add (.var 2) (.var 0)))
           (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))))
    (by rw [aca_add_zero h, aca_mul_zero h, aca_add_zero h])
    (fun _ ih => by rw [aca_add_succ h, aca_mul_succ h, ih, aca_mul_succ h, aca_add_assoc h]) z

private lemma aca_right_distrib (h : IsACA 𝔄) (x y z : 𝔄.M) :
    𝔄.mul (𝔄.add x y) z = 𝔄.add (𝔄.mul x z) (𝔄.mul y z) := by
  rw [aca_mul_comm h, aca_left_distrib h, aca_mul_comm h z, aca_mul_comm h z]

private lemma aca_mul_assoc (h : IsACA 𝔄) (x y z : 𝔄.M) :
    𝔄.mul (𝔄.mul x y) z = 𝔄.mul x (𝔄.mul y z) :=
  ap_ind2 h x y (P := fun u v w => 𝔄.mul (𝔄.mul u v) w = 𝔄.mul u (𝔄.mul v w))
    (ap_eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))))
    (by simp only [aca_mul_zero h])
    (fun _ ih => by rw [aca_mul_succ h, ih, aca_mul_succ h, aca_left_distrib h]) z

private lemma aca_cases (h : IsACA 𝔄) (x : 𝔄.M) : x = 𝔄.zero ∨ ∃ y, x = 𝔄.add y 𝔄.one :=
  ap_ind h (P := fun z => z = 𝔄.zero ∨ ∃ y, z = 𝔄.add y 𝔄.one)
    (ap_or (ap_eq (.var 0) .zero) (ap_ex (ap_eq (.var 1) (.add (.var 0) .one))))
    (Or.inl rfl) (fun y _ => Or.inr ⟨y, rfl⟩) x

private lemma aca_lt_iff_add (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.lt x y ↔ ∃ z, y = 𝔄.add (𝔄.add x z) 𝔄.one :=
  ap_ind1 h x (P := fun u v => 𝔄.lt u v ↔ ∃ z, v = 𝔄.add (𝔄.add u z) 𝔄.one)
    (ap_iff (ap_lt (.var 1) (.var 0))
            (ap_ex (ap_eq (.var 1) (.add (.add (.var 2) (.var 0)) .one))))
    ⟨fun hl => False.elim (aca_not_lt_zero h x hl),
     fun ⟨_, hz⟩ => False.elim (aca_succ_ne_zero h _ hz.symm)⟩
    (fun _ ih => by
      rw [aca_lt_succ h, ih]
      exact ⟨fun o => o.elim (fun ⟨z, hz⟩ => ⟨𝔄.add z 𝔄.one, by rw [hz, aca_add_succ h]⟩)
          (fun hz => ⟨𝔄.zero, by rw [hz, aca_add_zero h]⟩),
        fun ⟨z, heq⟩ => by
          have hw := aca_succ_inj h heq
          rcases aca_cases h z with rfl | ⟨u, rfl⟩
          · exact Or.inr (by rw [hw, aca_add_zero h])
          · exact Or.inl ⟨u, by rw [hw, aca_add_succ h]⟩⟩) y

private lemma aca_add_cancel (h : IsACA 𝔄) {x y z : 𝔄.M} (e : 𝔄.add x y = 𝔄.add x z) :
    y = z :=
  ap_ind2 h y z (P := fun u v w => 𝔄.add w u = 𝔄.add w v → u = v)
    (ap_imp (ap_eq (.add (.var 0) (.var 1)) (.add (.var 0) (.var 2))) (ap_eq (.var 1) (.var 2)))
    (fun e0 => by rwa [aca_zero_add h, aca_zero_add h] at e0)
    (fun _ ih ew => by rw [aca_succ_add h, aca_succ_add h] at ew; exact ih (aca_succ_inj h ew))
    x e

private lemma aca_lt_irrefl (h : IsACA 𝔄) (x : 𝔄.M) : ¬ 𝔄.lt x x := by
  rw [aca_lt_iff_add h]; rintro ⟨z, heq⟩
  have e : 𝔄.add x 𝔄.zero = 𝔄.add x (𝔄.add z 𝔄.one) := by
    rw [aca_add_zero h, ← aca_add_assoc h]; exact heq
  exact aca_succ_ne_zero h z (aca_add_cancel h e).symm

private lemma aca_lt_trans (h : IsACA 𝔄) {x y z : 𝔄.M} (h1 : 𝔄.lt x y) (h2 : 𝔄.lt y z) :
    𝔄.lt x z := by
  rw [aca_lt_iff_add h] at h1 h2 ⊢
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩
  refine ⟨𝔄.add (𝔄.add u v) 𝔄.one, ?_⟩
  rw [aca_add_assoc h (𝔄.add x u) 𝔄.one v, aca_add_comm h 𝔄.one v,
    ← aca_add_assoc h (𝔄.add x u) v 𝔄.one, aca_add_assoc h x u v,
    aca_add_assoc h x (𝔄.add u v) 𝔄.one]

private lemma aca_trichotomy (h : IsACA 𝔄) (x y : 𝔄.M) :
    𝔄.lt x y ∨ x = y ∨ 𝔄.lt y x :=
  ap_ind1 h x (P := fun u v => 𝔄.lt u v ∨ u = v ∨ 𝔄.lt v u)
    (ap_or (ap_lt (.var 1) (.var 0)) (ap_or (ap_eq (.var 1) (.var 0)) (ap_lt (.var 0) (.var 1))))
    (by
      rcases aca_cases h x with rfl | ⟨u, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((aca_lt_iff_add h _ _).mpr ⟨u, by rw [aca_zero_add h]⟩)))
    (fun w ih => by
      rcases ih with hl | heq | hg
      · exact Or.inl ((aca_lt_succ h _ _).mpr (Or.inl hl))
      · exact Or.inl ((aca_lt_succ h _ _).mpr (Or.inr heq))
      · rcases (aca_lt_iff_add h w x).mp hg with ⟨u, hx⟩
        rcases aca_cases h u with rfl | ⟨v, rfl⟩
        · exact Or.inr (Or.inl (by rw [hx, aca_add_zero h]))
        · exact Or.inr (Or.inr ((aca_lt_iff_add h _ _).mpr
            ⟨v, by rw [hx, aca_succ_add h w v, ← aca_add_assoc h w v 𝔄.one]⟩))) y

private def acaNsmul (𝔄 : L2Struct) : ℕ → 𝔄.M → 𝔄.M
  | 0, _ => 𝔄.zero
  | n + 1, x => 𝔄.add (acaNsmul 𝔄 n x) x

private def acaNpow (𝔄 : L2Struct) : ℕ → 𝔄.M → 𝔄.M
  | 0, _ => 𝔄.one
  | n + 1, x => 𝔄.mul (acaNpow 𝔄 n x) x

private abbrev acaSemiring (h : IsACA 𝔄) : CommSemiring 𝔄.M where
  add := 𝔄.add
  add_assoc := aca_add_assoc h
  zero := 𝔄.zero
  zero_add := aca_zero_add h
  add_zero := aca_add_zero h
  nsmul := acaNsmul 𝔄
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm := aca_add_comm h
  mul := 𝔄.mul
  left_distrib := aca_left_distrib h
  right_distrib := aca_right_distrib h
  zero_mul := aca_zero_mul h
  mul_zero := aca_mul_zero h
  mul_assoc := aca_mul_assoc h
  one := 𝔄.one
  one_mul := aca_one_mul h
  mul_one := aca_mul_one h
  npow := acaNpow 𝔄
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm := aca_mul_comm h

open scoped Classical in
private noncomputable abbrev acaLinearOrder (h : IsACA 𝔄) : LinearOrder 𝔄.M where
  le x y := 𝔄.lt x y ∨ x = y
  lt := 𝔄.lt
  lt_iff_le_not_ge x y := ⟨fun hl => ⟨Or.inl hl, fun o => o.elim
      (fun hg => aca_lt_irrefl h x (aca_lt_trans h hl hg))
      (fun e => aca_lt_irrefl h x (e ▸ hl))⟩,
    fun ⟨o, hng⟩ => o.resolve_right fun e => hng (Or.inr e.symm)⟩
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (aca_lt_trans h h1 h2)
      · exact Or.inl h1
    · exact h2
  le_antisymm _ _ h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact False.elim (aca_lt_irrefl h _ (aca_lt_trans h h1 h2))
      · rfl
    · rfl
  le_total x y := by
    rcases aca_trichotomy h x y with hl | rfl | hg
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl hg)
  toDecidableLE := Classical.decRel _

/-- Least-number principle for every arithmetically definable predicate. -/
private lemma aca_least (h : IsACA 𝔄) {P : 𝔄.M → Prop}
    (hP : ArithPred 𝔄 (fun a : Fin 1 → 𝔄.M => P (a 0))) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, 𝔄.lt y x → ¬ P y := by
  by_contra hno
  have hall : ∀ b, ∀ y, 𝔄.lt y b → ¬ P y := by
    refine ap_ind h (P := fun b => ∀ y, 𝔄.lt y b → ¬ P y)
      (ap_all (ap_imp (ap_lt (.var 0) (.var 1)) (ap_not (ap_subst (fun _ => .var 0) hP)))) ?_ ?_
    · intro y hy; exact False.elim (aca_not_lt_zero h y hy)
    · intro b ih y hy
      rcases (aca_lt_succ h y b).mp hy with hl | rfl
      · exact ih y hl
      · exact fun hb => hno ⟨y, hb, ih⟩
  rcases hex with ⟨x, hx⟩
  exact hall (𝔄.add x 𝔄.one) x ((aca_lt_succ h x x).mpr (Or.inr rfl)) hx

/-- Packaged countable `ACA_0` model with semiring/order operations cleanly exposed. -/
private lemma aca_zero_le (h : IsACA 𝔄) (x : 𝔄.M) : 𝔄.lt 𝔄.zero x ∨ 𝔄.zero = x := by
  rcases aca_cases h x with rfl | ⟨u, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ((aca_lt_iff_add h _ _).mpr ⟨u, by rw [aca_zero_add h]⟩)

private lemma aca_le_iff_add (h : IsACA 𝔄) (x y : 𝔄.M) :
    (𝔄.lt x y ∨ x = y) ↔ ∃ z, y = 𝔄.add x z := by
  rw [aca_lt_iff_add h]
  constructor
  · rintro (⟨z, rfl⟩ | rfl)
    · exact ⟨𝔄.add z 𝔄.one, by rw [aca_add_assoc h]⟩
    · exact ⟨𝔄.zero, (aca_add_zero h x).symm⟩
  · rintro ⟨z, rfl⟩
    rcases aca_cases h z with rfl | ⟨u, rfl⟩
    · exact Or.inr (aca_add_zero h x).symm
    · exact Or.inl ⟨u, (aca_add_assoc h x u 𝔄.one).symm⟩

/-- Bundle equipping a countable `ACA_0` model with clean notation. -/
private structure ACABundle where
  str : L2Struct
  isACA : IsACA str
  cntM : Countable str.M
  cntS : Countable str.sets

private abbrev instACASemiring (ℬ : ACABundle) : CommSemiring ℬ.str.M := acaSemiring ℬ.isACA
private instance (ℬ : ACABundle) : CommSemiring ℬ.str.M := instACASemiring ℬ
private noncomputable abbrev instACALinearOrder (ℬ : ACABundle) : LinearOrder ℬ.str.M := acaLinearOrder ℬ.isACA
private noncomputable instance (ℬ : ACABundle) : LinearOrder ℬ.str.M := instACALinearOrder ℬ

section InBundle

variable (ℬ : ACABundle)

private lemma b_lt_iff_add (x y : ℬ.str.M) : x < y ↔ ∃ z, y = x + z + 1 :=
  aca_lt_iff_add ℬ.isACA x y

private lemma b_le_iff_add (x y : ℬ.str.M) : x ≤ y ↔ ∃ z, y = x + z :=
  aca_le_iff_add ℬ.isACA x y

private lemma b_zero_le (x : ℬ.str.M) : (0 : ℬ.str.M) ≤ x := aca_zero_le ℬ.isACA x

private lemma b_zero_lt_one : (0 : ℬ.str.M) < 1 :=
  (b_lt_iff_add ℬ 0 1).mpr ⟨0, by rw [add_zero, zero_add]⟩

private lemma b_succ_ne_zero (x : ℬ.str.M) : x + 1 ≠ 0 := aca_succ_ne_zero ℬ.isACA x

private lemma b_add_cancel {x y z : ℬ.str.M} (e : x + y = x + z) : y = z :=
  aca_add_cancel ℬ.isACA e

private lemma b_add_lt_add_left {y z : ℬ.str.M} (h : y < z) (x : ℬ.str.M) : x + y < x + z := by
  rcases (b_lt_iff_add ℬ y z).mp h with ⟨w, rfl⟩
  exact (b_lt_iff_add ℬ _ _).mpr ⟨w, by simp only [add_assoc]⟩

private lemma b_add_le_add {a b c d : ℬ.str.M} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases (b_le_iff_add ℬ a b).mp h1 with ⟨u, rfl⟩
  rcases (b_le_iff_add ℬ c d).mp h2 with ⟨v, rfl⟩
  exact (b_le_iff_add ℬ _ _).mpr ⟨u + v, by ac_rfl⟩

private lemma b_le_add_right (a b : ℬ.str.M) : a ≤ a + b :=
  (b_le_iff_add ℬ _ _).mpr ⟨b, rfl⟩

private lemma b_cases (x : ℬ.str.M) : x = 0 ∨ ∃ y : ℬ.str.M, x = y + 1 := aca_cases ℬ.isACA x
private lemma b_ind {P : ℬ.str.M → Prop} (hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M => P (a 0)))
    (h0 : P 0) (hs : ∀ z, P z → P (z + 1)) : ∀ z, P z := ap_ind ℬ.isACA hP h0 hs
private lemma b_ind1 (x : ℬ.str.M) {P : ℬ.str.M → ℬ.str.M → Prop}
    (hP : ArithPred ℬ.str (fun a : Fin 2 → ℬ.str.M => P (a 1) (a 0)))
    (h0 : P x 0) (hs : ∀ z, P x z → P x (z + 1)) : ∀ z, P x z := ap_ind1 ℬ.isACA x hP h0 hs
private lemma b_lt_succ_iff (x y : ℬ.str.M) : x < y + 1 ↔ x ≤ y := aca_lt_succ ℬ.isACA x y
private lemma b_add_lt_add_right {a b : ℬ.str.M} (h : a < b) (c : ℬ.str.M) : a + c < b + c := by
  rcases (b_lt_iff_add ℬ a b).mp h with ⟨z, rfl⟩
  exact (b_lt_iff_add ℬ (a + c) _).mpr ⟨z, by ac_rfl⟩

private lemma b_succ_le_iff (x y : ℬ.str.M) : x + 1 ≤ y ↔ x < y := by
  rw [b_le_iff_add, b_lt_iff_add]
  exact ⟨fun ⟨z, e⟩ => ⟨z, by rw [e, add_assoc, add_comm 1 z, ← add_assoc]⟩,
    fun ⟨z, e⟩ => ⟨z, by rw [e, add_assoc, add_comm z 1, ← add_assoc]⟩⟩

private lemma b_mul_pos {a b : ℬ.str.M} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases (b_lt_iff_add ℬ 0 a).mp ha with ⟨u, rfl⟩
  rcases (b_lt_iff_add ℬ 0 b).mp hb with ⟨v, rfl⟩
  exact (b_lt_iff_add ℬ 0 _).mpr ⟨u * v + u + v, by
    simp only [zero_add, add_mul, mul_add, mul_one, one_mul]; ac_rfl⟩

private lemma b_mul_lt_mul_left {a b c : ℬ.str.M} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  rcases (b_lt_iff_add ℬ b c).mp hbc with ⟨w, rfl⟩
  rcases (b_lt_iff_add ℬ 0 (a * (w + 1))).mp
    (b_mul_pos ℬ ha ((b_lt_iff_add ℬ 0 _).mpr ⟨w, by rw [zero_add]⟩)) with ⟨t, ht⟩
  exact (b_lt_iff_add ℬ _ _).mpr ⟨t, by
    rw [zero_add] at ht; rw [add_assoc b w 1, mul_add, ht, add_assoc]⟩

private lemma b_mul_le_mul_left {b c : ℬ.str.M} (hbc : b ≤ c) (a : ℬ.str.M) :
    a * b ≤ a * c := by
  rcases (b_le_iff_add ℬ b c).mp hbc with ⟨w, rfl⟩
  rw [mul_add]; exact b_le_add_right ℬ _ _

private lemma b_mul_cancel_left {a b c : ℬ.str.M} (ha : 0 < a) (e : a * b = a * c) : b = c := by
  rcases lt_trichotomy b c with h | rfl | h
  · exact False.elim (ne_of_lt (b_mul_lt_mul_left ℬ ha h) e)
  · rfl
  · exact False.elim (ne_of_gt (b_mul_lt_mul_left ℬ ha h) e)

private lemma b_natCast_strictMono : StrictMono (Nat.cast : ℕ → ℬ.str.M) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [Nat.cast_succ]; exact (b_lt_iff_add ℬ _ _).mpr ⟨0, by rw [add_zero]⟩

private lemma b_natCast_inj : Function.Injective (Nat.cast : ℕ → ℬ.str.M) :=
  (b_natCast_strictMono ℬ).injective

/-- Euclidean division with unique quotient and remainder. -/
private lemma b_div_mod (a b : ℬ.str.M) (hb : 0 < b) :
    ∃ q r : ℬ.str.M, a = b * q + r ∧ r < b := by
  let P : (Fin 2 → ℬ.str.M) → Prop := fun v =>
    ∃ q r : ℬ.str.M, v 0 = b * q + r ∧ r < v 1
  have hP : ArithPred ℬ.str (fun v : Fin 2 → ℬ.str.M =>
      ∃ q r : ℬ.str.M, v 0 = v 1 * q + r ∧ r < v 1) :=
    ap_ex (ap_ex (ap_and (ap_eq (.var 2) (.add (.mul (.var 3) (.var 1)) (.var 0)))
      (ap_lt (.var 0) (.var 3))))
  exact b_ind1 ℬ b (P := fun v u => ∃ q r : ℬ.str.M, u = v * q + r ∧ r < v) hP
    ⟨0, 0, by rw [mul_zero, add_zero], hb⟩ (fun x ⟨q, r, hx, hrb⟩ => by
      rcases lt_or_eq_of_le ((b_succ_le_iff ℬ r b).mpr hrb) with hlt | heq
      · exact ⟨q, r + 1, by rw [hx, add_assoc], hlt⟩
      · exact ⟨q + 1, 0, by rw [hx, add_assoc, heq, mul_add, mul_one, add_zero], hb⟩) a

private lemma b_div_mod_unique {b q₁ r₁ q₂ r₂ : ℬ.str.M}
    (e : b * q₁ + r₁ = b * q₂ + r₂) (h1 : r₁ < b) (h2 : r₂ < b) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with h | rfl | h
    · rcases (b_lt_iff_add ℬ q₁ q₂).mp h with ⟨w, rfl⟩
      have : b * q₁ + r₁ < b * (q₁ + w + 1) + r₂ := by
        have hlt : b * q₁ + r₁ < b * q₁ + b := b_add_lt_add_left ℬ h1 _
        refine lt_of_lt_of_le hlt ?_
        rw [add_assoc q₁ w 1, mul_add, add_assoc, mul_add, mul_one]
        exact b_add_le_add ℬ le_rfl (by
          rw [add_comm (b * w) b, add_assoc]; exact b_le_add_right ℬ b _)
      exact False.elim (ne_of_lt this e)
    · rfl
    · rcases (b_lt_iff_add ℬ q₂ q₁).mp h with ⟨w, rfl⟩
      have : b * q₂ + r₂ < b * (q₂ + w + 1) + r₁ := by
        have hlt : b * q₂ + r₂ < b * q₂ + b := b_add_lt_add_left ℬ h2 _
        refine lt_of_lt_of_le hlt ?_
        rw [add_assoc q₂ w 1, mul_add, add_assoc, mul_add, mul_one]
        exact b_add_le_add ℬ le_rfl (by
          rw [add_comm (b * w) b, add_assoc]; exact b_le_add_right ℬ b _)
      exact False.elim (ne_of_gt this e)
  subst hq; exact ⟨rfl, b_add_cancel ℬ e⟩

private noncomputable def modM (a b : ℬ.str.M) : ℬ.str.M :=
  if hb : 0 < b then Classical.choose (Classical.choose_spec (b_div_mod ℬ a b hb)) else 0

private lemma modM_spec {a b r : ℬ.str.M} (hb : 0 < b) :
    modM ℬ a b = r ↔ ∃ q, a = b * q + r ∧ r < b := by
  dsimp only [modM]; rw [dif_pos hb]
  set q₀ := Classical.choose (b_div_mod ℬ a b hb)
  set r₀ := Classical.choose (Classical.choose_spec (b_div_mod ℬ a b hb))
  have h₀ : a = b * q₀ + r₀ ∧ r₀ < b :=
    Classical.choose_spec (Classical.choose_spec (b_div_mod ℬ a b hb))
  exact ⟨fun e => ⟨q₀, e ▸ h₀⟩,
    fun ⟨q, hq, hr⟩ => (b_div_mod_unique ℬ (h₀.1.symm.trans hq) h₀.2 hr).2⟩

private lemma modM_lt {a b : ℬ.str.M} (hb : 0 < b) : modM ℬ a b < b := by
  obtain ⟨_, _, h⟩ := (modM_spec ℬ hb).mp rfl; exact h

private lemma modM_le (a b : ℬ.str.M) (hb : 0 < b) : modM ℬ a b ≤ a := by
  obtain ⟨q, hq, _⟩ := (modM_spec ℬ (a := a) (b := b) hb).mp rfl
  conv_rhs => rw [hq, add_comm]
  exact b_le_add_right ℬ _ _

/-! #### Cantor pairing bijection `M × M ≃ M` -/

private def isPairM (x y z : ℬ.str.M) : Prop :=
  (1 + 1) * z = (x + y) * (x + y + 1) + (1 + 1) * y

private def tPairRel : L2Formula 3 0 :=
  let two : L2Term 3 := .add .one .one
  let s : L2Term 3 := .add (.var 0) (.var 1)
  .eq (.mul two (.var 2)) (.add (.mul s (.add s .one)) (.mul two (.var 1)))

private lemma ap_isPair :
    ArithPred ℬ.str (fun a : Fin 3 → ℬ.str.M => isPairM ℬ (a 0) (a 1) (a 2)) :=
  ⟨0, tPairRel, trivial, Fin.elim0, fun _ => Iff.rfl⟩

private lemma b_two_pos : (0 : ℬ.str.M) < 1 + 1 :=
  (b_lt_iff_add ℬ 0 _).mpr ⟨1, by rw [zero_add]⟩

private lemma b_even_tri (s : ℬ.str.M) : ∃ t : ℬ.str.M, (1 + 1) * t = s * (s + 1) := by
  refine b_ind ℬ (P := fun z => ∃ t : ℬ.str.M, (1 + 1) * t = z * (z + 1))
    (ap_ex (ap_eq (.mul (.add .one .one) (.var 0))
      (.mul (.var 1) (.add (.var 1) .one)))) ⟨0, by rw [mul_zero, zero_mul]⟩ ?_ s
  intro u ⟨t, ht⟩
  refine ⟨t + u + 1, ?_⟩
  have e1 : (u + 1) * (u + 1 + 1) = u * (u + 1) + (1 + 1) * (u + 1) := by
    simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl
  rw [e1, ← ht, add_assoc t u 1, mul_add]

private lemma isPairM_exists (x y : ℬ.str.M) : ∃ z, isPairM ℬ x y z := by
  obtain ⟨t, ht⟩ := b_even_tri ℬ (x + y)
  exact ⟨t + y, by unfold isPairM; rw [mul_add, ht]⟩

private lemma isPairM_unique {x y z₁ z₂ : ℬ.str.M}
    (h1 : isPairM ℬ x y z₁) (h2 : isPairM ℬ x y z₂) : z₁ = z₂ :=
  b_mul_cancel_left ℬ (b_two_pos ℬ) (h1.trans h2.symm)

private lemma isPairM_inj {x₁ y₁ x₂ y₂ z : ℬ.str.M}
    (h1 : isPairM ℬ x₁ y₁ z) (h2 : isPairM ℬ x₂ y₂ z) : x₁ = x₂ ∧ y₁ = y₂ := by
  have e : (x₁ + y₁) * (x₁ + y₁ + 1) + (1 + 1) * y₁ =
      (x₂ + y₂) * (x₂ + y₂ + 1) + (1 + 1) * y₂ := h1.symm.trans h2
  have hs : x₁ + y₁ = x₂ + y₂ := by
    have step : ∀ a b c d : ℬ.str.M, a + b < c + d →
        (a + b) * (a + b + 1) + (1 + 1) * b < (c + d) * (c + d + 1) + (1 + 1) * d := by
      intro a b c d hlt
      have hle : a + b + 1 ≤ c + d := (b_succ_le_iff ℬ _ _).mpr hlt
      have h1' : (a + b) * (a + b + 1) + (1 + 1) * b < (a + b + 1) * (a + b + 1 + 1) := by
        have : (a + b + 1) * (a + b + 1 + 1) =
            (a + b) * (a + b + 1) + (1 + 1) * b + ((1 + 1) * a + (1 + 1)) := by
          simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl
        rw [this]
        exact (b_lt_iff_add ℬ _ _).mpr ⟨(1 + 1) * a + 1, by simp only [add_assoc]⟩
      have h2' : (a + b + 1) * (a + b + 1 + 1) ≤ (c + d) * (c + d + 1) := by
        rcases (b_le_iff_add ℬ _ _).mp hle with ⟨w, hw⟩
        rw [hw]
        have : (a + b + 1 + w) * (a + b + 1 + w + 1) =
            (a + b + 1) * (a + b + 1 + 1) +
              (w * (a + b + 1 + 1) + (a + b + 1 + w) * w) := by
          simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl
        rw [this]; exact b_le_add_right ℬ _ _
      exact lt_of_lt_of_le h1' (le_trans h2' (b_le_add_right ℬ _ _))
    rcases lt_trichotomy (x₁ + y₁) (x₂ + y₂) with h | h | h
    · exact False.elim (ne_of_lt (step _ _ _ _ h) e)
    · exact h
    · exact False.elim (ne_of_gt (step _ _ _ _ h) e)
  rw [hs] at e
  have hy : y₁ = y₂ := b_mul_cancel_left ℬ (b_two_pos ℬ) (b_add_cancel ℬ e)
  rw [hy, add_comm x₁, add_comm x₂] at hs
  exact ⟨b_add_cancel ℬ hs, hy⟩

private lemma isPairM_surj (z : ℬ.str.M) : ∃ x y, isPairM ℬ x y z := by
  refine b_ind ℬ (P := fun w => ∃ x y, isPairM ℬ x y w)
    (ap_ex (ap_ex (ap_subst (Fin.cases (.var 1) (Fin.cases (.var 0) fun _ => .var 2))
      (ap_isPair ℬ)))) ⟨0, 0, by unfold isPairM; simp only [mul_zero, add_zero, zero_mul]⟩ ?_ z
  intro w ⟨x, y, hxy⟩
  rcases b_cases ℬ x with rfl | ⟨u, rfl⟩
  · refine ⟨y + 1, 0, ?_⟩
    unfold isPairM at hxy ⊢
    rw [mul_add, hxy]
    simp only [zero_add, add_zero, mul_zero, mul_add, add_mul, mul_one, one_mul]; ac_rfl
  · refine ⟨u, y + 1, ?_⟩
    unfold isPairM at hxy ⊢
    rw [mul_add, hxy]; simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl

private noncomputable def pairM (x y : ℬ.str.M) : ℬ.str.M :=
  Classical.choose (isPairM_exists ℬ x y)

private noncomputable def fstM (z : ℬ.str.M) : ℬ.str.M :=
  Classical.choose (isPairM_surj ℬ z)

private noncomputable def sndM (z : ℬ.str.M) : ℬ.str.M :=
  Classical.choose (Classical.choose_spec (isPairM_surj ℬ z))

private lemma pairM_spec (x y : ℬ.str.M) : isPairM ℬ x y (pairM ℬ x y) :=
  Classical.choose_spec (isPairM_exists ℬ x y)

private lemma fst_snd_spec (z : ℬ.str.M) : isPairM ℬ (fstM ℬ z) (sndM ℬ z) z :=
  Classical.choose_spec (Classical.choose_spec (isPairM_surj ℬ z))

private lemma pairM_iff {x y z : ℬ.str.M} : pairM ℬ x y = z ↔ isPairM ℬ x y z :=
  ⟨fun e => e ▸ pairM_spec ℬ x y, fun h => isPairM_unique ℬ (pairM_spec ℬ x y) h⟩

private lemma fstM_pair (x y : ℬ.str.M) : fstM ℬ (pairM ℬ x y) = x :=
  (isPairM_inj ℬ (fst_snd_spec ℬ _) (pairM_spec ℬ x y)).1

private lemma sndM_pair (x y : ℬ.str.M) : sndM ℬ (pairM ℬ x y) = y :=
  (isPairM_inj ℬ (fst_snd_spec ℬ _) (pairM_spec ℬ x y)).2

private lemma pair_fst_snd (z : ℬ.str.M) : pairM ℬ (fstM ℬ z) (sndM ℬ z) = z :=
  isPairM_unique ℬ (pairM_spec ℬ _ _) (fst_snd_spec ℬ z)

private lemma pairM_inj {x₁ y₁ x₂ y₂ : ℬ.str.M} (e : pairM ℬ x₁ y₁ = pairM ℬ x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  isPairM_inj ℬ (e ▸ pairM_spec ℬ x₁ y₁) (pairM_spec ℬ x₂ y₂)

/-! #### Coded type-`1` functions `InM1` and their closure properties -/

private def graphOf (f : ℬ.str.M → ℬ.str.M) : Set ℬ.str.M :=
  {p | f (fstM ℬ p) = sndM ℬ p}

private def InM1 (f : ℬ.str.M → ℬ.str.M) : Prop :=
  graphOf ℬ f ∈ ℬ.str.sets

private lemma mem_graphOf {f : ℬ.str.M → ℬ.str.M} {x y : ℬ.str.M} :
    pairM ℬ x y ∈ graphOf ℬ f ↔ f x = y := by
  simp [graphOf, fstM_pair, sndM_pair]

private lemma countable_M1 : Countable {f : ℬ.str.M → ℬ.str.M // InM1 ℬ f} := by
  have := ℬ.cntS
  refine Function.Injective.countable (f := fun g : {f // InM1 ℬ f} =>
    (⟨graphOf ℬ g.1, g.2⟩ : ℬ.str.sets)) ?_
  rintro ⟨f₁, _⟩ ⟨f₂, _⟩ h
  have hs : graphOf ℬ f₁ = graphOf ℬ f₂ := congrArg Subtype.val h
  refine Subtype.ext (funext fun x => ?_)
  have : pairM ℬ x (f₁ x) ∈ graphOf ℬ f₂ := hs ▸ (mem_graphOf ℬ).mpr rfl
  exact ((mem_graphOf ℬ).mp this).symm

/-- Any function whose graph is arithmetical belongs to `InM1`. -/
private lemma inM1_of_ap {f : ℬ.str.M → ℬ.str.M}
    (hf : ArithPred ℬ.str (fun a : Fin 2 → ℬ.str.M => f (a 0) = a 1)) : InM1 ℬ f := by
  refine sets_of_ap ℬ.isACA ?_
  have h1 : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M =>
      ∃ x y : ℬ.str.M, isPairM ℬ x y (a 0) ∧ f x = y) :=
    ap_ex (ap_ex (ap_and
      (ap_subst (Fin.cases (.var 1) (Fin.cases (.var 0) fun _ => .var 2)) (ap_isPair ℬ))
      (ap_subst (Fin.cases (.var 1) fun _ => .var 0) hf)))
  rcases h1 with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ?_⟩
  refine ⟨fun h => (e a).mp ⟨fstM ℬ (a 0), sndM ℬ (a 0), fst_snd_spec ℬ _, h⟩, fun h => ?_⟩
  rcases (e a).mpr h with ⟨x, y, hxy, hfx⟩
  rcases isPairM_inj ℬ (fst_snd_spec ℬ (a 0)) hxy with ⟨e1, e2⟩
  rw [e1, e2, hfx]

/-- Graph of an `InM1` function is an arithmetical predicate. -/
private lemma ap_m1 {n : ℕ} {f : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (s t : L2Term n) :
    ArithPred ℬ.str (fun a : Fin n → ℬ.str.M => f (l2Eval ℬ.str a s) = l2Eval ℬ.str a t) := by
  rcases ap_ex (ap_and
      (ap_subst (Fin.cases (s.rename Fin.succ)
        (Fin.cases (t.rename Fin.succ) fun _ => .var 0)) (ap_isPair ℬ))
      (ap_mem (.var 0) hf)) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ?_⟩
  have es : ∀ p, l2Eval ℬ.str (Fin.cases p a) (s.rename Fin.succ) = l2Eval ℬ.str a s :=
    fun _ => l2Eval_rename _ _ _ _
  have et : ∀ p, l2Eval ℬ.str (Fin.cases p a) (t.rename Fin.succ) = l2Eval ℬ.str a t :=
    fun _ => l2Eval_rename _ _ _ _
  refine ⟨fun h => (e a).mp ⟨pairM ℬ (l2Eval ℬ.str a s) (l2Eval ℬ.str a t), ?_,
    (mem_graphOf ℬ).mpr h⟩, fun h => ?_⟩
  · show isPairM ℬ (l2Eval ℬ.str _ (s.rename Fin.succ)) (l2Eval ℬ.str _ (t.rename Fin.succ)) _
    rw [es, et]; exact pairM_spec ℬ (l2Eval ℬ.str a s) (l2Eval ℬ.str a t)
  · rcases (e a).mpr h with ⟨p, hp, hmem⟩
    change isPairM ℬ (l2Eval ℬ.str _ (s.rename Fin.succ)) (l2Eval ℬ.str _ (t.rename Fin.succ)) p at hp
    rw [es, et] at hp
    change p ∈ graphOf ℬ f at hmem
    rw [← (pairM_iff ℬ).mpr hp] at hmem
    exact (mem_graphOf ℬ).mp hmem

/-- Substituting an `InM1`-definable value into an `ArithPred` stays `ArithPred`. -/
private lemma ap_let {n : ℕ} {g : (Fin n → ℬ.str.M) → ℬ.str.M}
    (hg : ArithPred ℬ.str (fun a : Fin (n + 1) → ℬ.str.M =>
      g (fun i => a i.succ) = a 0))
    {P : (Fin (n + 1) → ℬ.str.M) → Prop} (hP : ArithPred ℬ.str P) :
    ArithPred ℬ.str (fun a : Fin n → ℬ.str.M => P (Fin.cases (g a) a)) := by
  rcases ap_ex (ap_and hg hP) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ⟨fun h => (e a).mp ⟨g a, rfl, h⟩, fun h => ?_⟩⟩
  rcases (e a).mpr h with ⟨w, hw, hp⟩; dsimp at hw; rwa [hw]

private lemma inM1_id : InM1 ℬ id := inM1_of_ap ℬ (f := id) (ap_eq (.var 0) (.var 1))

private lemma inM1_const (c : ℬ.str.M) : InM1 ℬ (fun _ => c) := by
  exact inM1_of_ap ℬ (ap_congr (ap_const c (ap_eq (.var 0) (.var 2)) ℬ.isACA) fun _ => Iff.rfl)

private lemma inM1_fst : InM1 ℬ (fstM ℬ) := by
  refine inM1_of_ap ℬ ?_
  rcases ap_ex (ap_subst (Fin.cases (.var 2) (Fin.cases (.var 0) fun _ => .var 1))
    (ap_isPair ℬ)) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ⟨fun h => (e a).mp ⟨sndM ℬ (a 0), by
      show isPairM ℬ (a 1) (sndM ℬ (a 0)) (a 0); rw [← h]; exact fst_snd_spec ℬ (a 0)⟩,
    fun h => by
      rcases (e a).mpr h with ⟨y, hy⟩
      exact (isPairM_inj ℬ (fst_snd_spec ℬ (a 0)) hy).1⟩⟩

private lemma inM1_snd : InM1 ℬ (sndM ℬ) := by
  refine inM1_of_ap ℬ ?_
  rcases ap_ex (ap_subst (Fin.cases (.var 0) (Fin.cases (.var 2) fun _ => .var 1))
    (ap_isPair ℬ)) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ⟨fun h => (e a).mp ⟨fstM ℬ (a 0), by
      show isPairM ℬ (fstM ℬ (a 0)) (a 1) (a 0); rw [← h]; exact fst_snd_spec ℬ (a 0)⟩,
    fun h => by
      rcases (e a).mpr h with ⟨x, hx⟩
      exact (isPairM_inj ℬ (fst_snd_spec ℬ (a 0)) hx).2⟩⟩

private lemma ap_m1_fn {r : ℕ} {f : ℬ.str.M → ℬ.str.M}
    (hf : InM1 ℬ f) (s : L2Term r) :
    ArithPred ℬ.str (fun a : Fin (r + 1) → ℬ.str.M =>
      f (l2Eval ℬ.str (fun j => a j.succ) s) = a 0) :=
  ap_congr (ap_m1 ℬ hf (s.rename Fin.succ) (.var 0))
    fun _ => by simp only [l2Eval_rename, l2Eval]; rfl

private lemma inM1_comp {f g : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (hg : InM1 ℬ g) :
    InM1 ℬ (f ∘ g) := by
  refine inM1_of_ap ℬ ?_
  exact ap_congr (ap_let ℬ (ap_m1_fn ℬ hg (.var 0)) (ap_m1 ℬ hf (.var 0) (.var 2))) fun _ => Iff.rfl

private lemma inM1_pair {f g : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (hg : InM1 ℬ g) :
    InM1 ℬ (fun x => pairM ℬ (f x) (g x)) := by
  refine inM1_of_ap ℬ ?_
  rcases ap_let ℬ (g := fun a : Fin 2 → ℬ.str.M => f (a 0)) (ap_m1_fn ℬ hf (.var 0))
    (ap_let ℬ (g := fun a : Fin 3 → ℬ.str.M => g (a 1)) (ap_m1_fn ℬ hg (.var 1))
      (ap_subst (Fin.cases (.var 1) (Fin.cases (.var 0) fun _ => .var 3)) (ap_isPair ℬ)))
    with ⟨k, φ, hφ, A, e⟩
  exact ⟨k, φ, hφ, A, fun a => (pairM_iff ℬ).trans (e a)⟩

private lemma inM1_add {f g : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (hg : InM1 ℬ g) :
    InM1 ℬ (fun x => f x + g x) :=
  inM1_of_ap ℬ (ap_congr (ap_let ℬ (g := fun a => f (a 0)) (ap_m1_fn ℬ hf (.var 0))
    (ap_let ℬ (g := fun a => g (a 1)) (ap_m1_fn ℬ hg (.var 1))
      (ap_eq (.add (.var 1) (.var 0)) (.var 3)))) fun _ => Iff.rfl)

private lemma inM1_mul {f g : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (hg : InM1 ℬ g) :
    InM1 ℬ (fun x => f x * g x) :=
  inM1_of_ap ℬ (ap_congr (ap_let ℬ (g := fun a => f (a 0)) (ap_m1_fn ℬ hf (.var 0))
    (ap_let ℬ (g := fun a => g (a 1)) (ap_m1_fn ℬ hg (.var 1))
      (ap_eq (.mul (.var 1) (.var 0)) (.var 3)))) fun _ => Iff.rfl)

private lemma inM1_char {S : Set ℬ.str.M} [DecidablePred (· ∈ S)] (hS : S ∈ ℬ.str.sets) :
    InM1 ℬ (fun x => if x ∈ S then (1 : ℬ.str.M) else 0) := by
  refine inM1_of_ap ℬ ?_
  rcases ap_or (ap_and (ap_mem (n := 2) (.var 0) hS) (ap_eq (.var 1) .one))
    (ap_and (ap_not (ap_mem (.var 0) hS)) (ap_eq (.var 1) .zero)) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => (?_ : _ ↔ _).trans (e a)⟩
  change (if a 0 ∈ S then (1 : ℬ.str.M) else 0) = a 1 ↔
    (a 0 ∈ S ∧ a 1 = 1) ∨ (a 0 ∉ S ∧ a 1 = 0)
  by_cases hm : a 0 ∈ S <;> simp [hm, eq_comm]

private lemma sets_of_inM1 {f : ℬ.str.M → ℬ.str.M} (hf : InM1 ℬ f) (v : ℬ.str.M) :
    {x | f x = v} ∈ ℬ.str.sets :=
  sets_of_ap ℬ.isACA (ap_const v (ap_m1 ℬ hf (.var 1) (.var 0)) ℬ.isACA)

private lemma ap_pair_fn {r : ℕ} (s t : L2Term r) :
    ArithPred ℬ.str (fun b : Fin (r + 1) → ℬ.str.M =>
      pairM ℬ (l2Eval ℬ.str (fun j => b j.succ) s) (l2Eval ℬ.str (fun j => b j.succ) t) = b 0) :=
  ap_congr (ap_subst (Fin.cases (s.rename Fin.succ)
    (Fin.cases (t.rename Fin.succ) fun _ => .var 0)) (ap_isPair ℬ))
    fun b => (pairM_iff ℬ).trans (by
      show isPairM ℬ _ _ _ ↔ isPairM ℬ (l2Eval ℬ.str b (s.rename Fin.succ))
        (l2Eval ℬ.str b (t.rename Fin.succ)) (b 0)
      simp only [l2Eval_rename]; rfl)

/-! #### Godel's `β`-function and type-`0` primitive recursion `R_0` -/

private noncomputable def betaM (c d k : ℬ.str.M) : ℬ.str.M :=
  modM ℬ c ((k + 1) * d + 1)

private lemma ap_beta {n : ℕ} (tc td tk tv : L2Term n) :
    ArithPred ℬ.str (fun a : Fin n → ℬ.str.M =>
      betaM ℬ (l2Eval ℬ.str a tc) (l2Eval ℬ.str a td) (l2Eval ℬ.str a tk) =
        l2Eval ℬ.str a tv) := by
  let tmod : L2Term (n + 1) :=
    .add (.mul (.add (tk.rename Fin.succ) .one) (td.rename Fin.succ)) .one
  rcases ap_and (ap_lt tv (.add (.mul (.add tk .one) td) .one))
    (ap_ex (ap_eq (tc.rename Fin.succ) (.add (.mul tmod (.var 0)) (tv.rename Fin.succ))))
    with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => ?_⟩
  have hpos : (0 : ℬ.str.M) < (l2Eval ℬ.str a tk + 1) * l2Eval ℬ.str a td + 1 :=
    (b_lt_iff_add ℬ 0 _).mpr ⟨_, by rw [zero_add]⟩
  refine (modM_spec ℬ hpos).trans ((?_ : _ ↔ _).trans (e a))
  simp only [tmod, l2Eval, l2Eval_rename]
  exact ⟨fun ⟨q, hq, hr⟩ => ⟨hr, q, hq⟩, fun ⟨hr, q, hq⟩ => ⟨q, hq, hr⟩⟩

private lemma ap_beta_fn {r : ℕ} (tc td tk : L2Term r) :
    ArithPred ℬ.str (fun a : Fin (r + 1) → ℬ.str.M =>
      betaM ℬ (l2Eval ℬ.str (fun j => a j.succ) tc) (l2Eval ℬ.str (fun j => a j.succ) td)
        (l2Eval ℬ.str (fun j => a j.succ) tk) = a 0) :=
  ap_congr (ap_beta ℬ (tc.rename Fin.succ) (td.rename Fin.succ) (tk.rename Fin.succ) (.var 0))
    fun _ => by simp only [l2Eval_rename, l2Eval]; rfl

private def dvdM (a b : ℬ.str.M) : Prop := ∃ q, b = a * q

private def isPrimeM (p : ℬ.str.M) : Prop :=
  1 < p ∧ ∀ d, dvdM ℬ d p → d = 1 ∨ d = p

private lemma dvdM_add {d a b : ℬ.str.M} (ha : dvdM ℬ d a) (hb : dvdM ℬ d b) :
    dvdM ℬ d (a + b) := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, (mul_add d q₁ q₂).symm⟩

private lemma dvdM_sub {d a b : ℬ.str.M} (ha : dvdM ℬ d a) (hab : dvdM ℬ d (a + b)) :
    dvdM ℬ d b := by
  rcases ha with ⟨q₁, rfl⟩; rcases hab with ⟨q₂, e⟩
  rcases lt_or_eq_of_le (b_zero_le ℬ d) with hd0 | rfl
  · have hle : q₁ ≤ q₂ := by
      by_contra hnot
      exact not_le_of_gt (b_mul_lt_mul_left ℬ hd0 (lt_of_not_ge hnot))
        (e ▸ b_le_add_right ℬ (d * q₁) b)
    rcases (b_le_iff_add ℬ q₁ q₂).mp hle with ⟨w, rfl⟩
    rw [mul_add] at e; exact ⟨w, b_add_cancel ℬ e⟩
  · simp only [zero_mul, zero_add] at e; exact ⟨0, by rw [e, zero_mul]⟩

private lemma dvdM_mul_right {d a : ℬ.str.M} (ha : dvdM ℬ d a) (b : ℬ.str.M) :
    dvdM ℬ d (a * b) := by rcases ha with ⟨q, rfl⟩; exact ⟨q * b, mul_assoc d q b⟩

private lemma dvdM_trans {a b c : ℬ.str.M} (h1 : dvdM ℬ a b) (h2 : dvdM ℬ b c) :
    dvdM ℬ a c := by rcases h1 with ⟨q₁, rfl⟩; rcases h2 with ⟨q₂, rfl⟩; exact ⟨q₁ * q₂, mul_assoc _ _ _⟩

private lemma dvdM_one {d : ℬ.str.M} (h : dvdM ℬ d 1) : d = 1 := by
  rcases h with ⟨q, hq⟩
  rcases b_cases ℬ d with rfl | ⟨u, rfl⟩
  · rw [zero_mul] at hq; exact False.elim (ne_of_lt (b_zero_lt_one ℬ) hq.symm)
  · rcases b_cases ℬ u with rfl | ⟨v, rfl⟩
    · exact zero_add 1
    · rcases b_cases ℬ q with rfl | ⟨w, rfl⟩
      · rw [mul_zero] at hq; exact False.elim (ne_of_lt (b_zero_lt_one ℬ) hq.symm)
      · exfalso
        have : (1 : ℬ.str.M) < (v + 1 + 1) * (w + 1) :=
          (b_lt_iff_add ℬ 1 _).mpr ⟨v + (v + 1 + 1) * w, by
            simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl⟩
        exact ne_of_lt this hq

private lemma exists_prime_dvd {n : ℬ.str.M} (hn : 1 < n) :
    ∃ p, isPrimeM ℬ p ∧ dvdM ℬ p n := by
  have hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M => 1 < a 0 ∧ dvdM ℬ (a 0) n) :=
    ap_and (ap_lt .one (.var 0))
      (ap_const n (ap_ex (ap_eq (.var 1) (.mul (.var 2) (.var 0)))) ℬ.isACA)
  obtain ⟨p, ⟨hp1, hpn⟩, hmin⟩ := aca_least ℬ.isACA (P := fun x => 1 < x ∧ dvdM ℬ x n) hP ⟨n, hn, 1, (mul_one n).symm⟩
  refine ⟨p, ⟨hp1, fun d hdp => ?_⟩, hpn⟩
  rcases lt_or_eq_of_le (b_zero_le ℬ d) with hd0 | rfl
  · rcases lt_or_eq_of_le ((b_succ_le_iff ℬ 0 d).mpr hd0) with hd1 | heq
    · rw [zero_add] at hd1
      rcases lt_trichotomy d p with hlt | rfl | hgt
      · exact False.elim (hmin d hlt ⟨hd1, dvdM_trans ℬ hdp hpn⟩)
      · exact Or.inr rfl
      · rcases hdp with ⟨q, hq⟩
        rcases b_cases ℬ q with rfl | ⟨w, rfl⟩
        · rw [mul_zero] at hq; exact False.elim (ne_of_lt (lt_trans (b_zero_lt_one ℬ) hp1) hq.symm)
        · have : p < d * (w + 1) := lt_of_lt_of_le hgt (by rw [mul_add, mul_one, add_comm]; exact b_le_add_right ℬ d _)
          exact False.elim (ne_of_lt this hq)
    · exact Or.inl (by rw [← heq, zero_add])
  · rcases hdp with ⟨q, hq⟩; rw [zero_mul] at hq
    exact False.elim (ne_of_lt (lt_trans (b_zero_lt_one ℬ) hp1) hq.symm)

/-- Bezout's identity for positive elements with no common prime divisor. -/
private lemma b_bezout {u v : ℬ.str.M} (hu : 0 < u) (hv : 0 < v)
    (hcop : ∀ p, isPrimeM ℬ p → dvdM ℬ p u → ¬ dvdM ℬ p v) :
    ∃ a b : ℬ.str.M, a * u = b * v + 1 := by
  have hP : ArithPred ℬ.str (fun x : Fin 1 → ℬ.str.M =>
      0 < x 0 ∧ ∃ a b : ℬ.str.M, a * u = b * v + x 0) :=
    ap_and (ap_lt .zero (.var 0))
      (ap_const u (ap_const v (ap_ex (ap_ex
        (ap_eq (.mul (.var 1) (.var 3)) (.add (.mul (.var 0) (.var 2)) (.var 4))))) ℬ.isACA) ℬ.isACA)
  obtain ⟨g, ⟨hg0, a, b, hab⟩, hmin⟩ := aca_least ℬ.isACA (P := fun x => 0 < x ∧ ∃ a b, a * u = b * v + x) hP
    ⟨u, hu, 1, 0, by simp [one_mul, zero_mul, zero_add]⟩
  have hdvd_u : dvdM ℬ g u := by
    obtain ⟨q, r, hur, hrg⟩ := b_div_mod ℬ u g hg0
    rcases lt_or_eq_of_le (b_zero_le ℬ r) with hr0 | rfl
    · exfalso; refine hmin r hrg ⟨hr0, 1 + q * b * v, q * a, ?_⟩
      -- Note: `(1 + q * b) * u = (q * a) * v + r`? Check: `q * (a * u) = q * b * v + q * g`,
      -- and `u = q * g + r`, so `u + q * b * v = q * a * u + r`! Multiply by `(v - 1)` to flip!
      -- Specifically pick `k` with `k * v ≥ q * a`: take `k = q * a`, then
      -- `(1 + q * b * v ... )`: `(q * a * v - q * a) * u` — let's check:
      -- `u + q * b * v = q * a * u + r`! And `v * u = u * v`!
      -- So `(1 + q * a * v - q * a) * u = (q * a * u - q * b) * v + r`!
      -- Take `K := q * a + 1`: `K * v ≥ q * a` since `v ≥ 1` (`K * v = (q * a + 1) * (v' + 1) ≥ q * a + 1`)!
      have hv1 : 1 ≤ v := by simpa [zero_add] using (b_succ_le_iff ℬ 0 v).mpr hv
      rcases (b_le_iff_add ℬ (q * a) (q * a * v)).mp (by
        simpa [mul_one] using b_mul_le_mul_left ℬ hv1 (q * a)) with ⟨s, hs⟩
      have hle2 : q * b ≤ q * a * u := by
        have e2 : q * (a * u) = q * (b * v) + q * g := by rw [hab, mul_add]
        rw [← mul_assoc] at e2
        have : q * b ≤ q * (b * v) := by
          rw [← mul_assoc]; simpa [mul_one] using b_mul_le_mul_left ℬ hv1 (q * b)
        exact le_trans this (e2 ▸ b_le_add_right ℬ _ _)
      rcases (b_le_iff_add ℬ (q * b) (q * a * u)).mp hle2 with ⟨t, ht⟩
      exact False.elim (hmin r hrg ⟨hr0, 1 + s, t, by
        have key : q * a * u + ((1 + s) * u) = q * a * u + (t * v + r) := by
          have lhs : q * a * u + (1 + s) * u = u + (q * a + s) * u := by
            simp only [add_mul, one_mul]; ac_rfl
          rw [lhs, ← hs]
          have e1 : u + q * b * v = q * a * u + r := by
            have e2 : q * a * u = q * b * v + g * q := by
              rw [mul_assoc q a u, hab, mul_add, mul_assoc q b v, mul_comm q g]
            conv_lhs => rw [hur]
            rw [add_right_comm (g * q) r (q * b * v), add_comm (g * q) (q * b * v), ← e2]
          have rhs : q * a * u + (t * v + r) = (q * a * u + r) + t * v := by
            ac_rfl
          rw [rhs, ← e1, add_assoc u, ← add_mul, ← ht, mul_assoc (q * a) v u,
            mul_comm v u, ← mul_assoc]
        exact b_add_cancel ℬ key⟩)
    · exact ⟨q, by rw [hur, add_zero]⟩
  have hdvd_v : dvdM ℬ g v := by
    obtain ⟨q, r, hvr, hrg⟩ := b_div_mod ℬ v g hg0
    rcases lt_or_eq_of_le (b_zero_le ℬ r) with hr0 | rfl
    · exfalso
      rcases (b_lt_iff_add ℬ r g).mp hrg with ⟨w, hw⟩
      rcases (b_lt_iff_add ℬ 0 r).mp hr0 with ⟨r', rfl⟩
      refine hmin (w + 1) ((b_lt_iff_add ℬ (w + 1) g).mpr
        ⟨r', by rw [hw]; simp only [zero_add]; ac_rfl⟩)
        ⟨(b_lt_iff_add ℬ 0 _).mpr ⟨w, by rw [zero_add]⟩, (q + 1) * a, (q + 1) * b + 1, ?_⟩
      have e2 : (q + 1) * a * u = (q + 1) * b * v + (q + 1) * g := by
        rw [mul_assoc (q + 1) a u, hab, mul_add, mul_assoc (q + 1) b v]
      have e3 : (q + 1) * g = v + (w + 1) := by
        rw [add_mul, one_mul, mul_comm q g, hvr, hw]
        simp only [zero_add]; ac_rfl
      rw [e2, e3, add_mul ((q + 1) * b) 1 v, one_mul, add_assoc]
    · exact ⟨q, by rw [hvr, add_zero]⟩
  rcases lt_or_eq_of_le ((b_succ_le_iff ℬ 0 g).mpr hg0) with hg1 | heq
  · rw [zero_add] at hg1
    obtain ⟨p, hp, hpg⟩ := exists_prime_dvd ℬ hg1
    exact False.elim (hcop p hp (dvdM_trans ℬ hpg hdvd_u) (dvdM_trans ℬ hpg hdvd_v))
  · exact ⟨a, b, by rw [hab, ← heq, zero_add]⟩

private lemma prime_dvd_mul {p a b : ℬ.str.M} (hp : isPrimeM ℬ p) (hab : dvdM ℬ p (a * b)) :
    dvdM ℬ p a ∨ dvdM ℬ p b := by
  by_cases hpa : dvdM ℬ p a
  · exact Or.inl hpa
  · right
    rcases lt_or_eq_of_le (b_zero_le ℬ a) with ha0 | rfl
    · have hp0 : 0 < p := lt_trans (b_zero_lt_one ℬ) hp.1
      obtain ⟨s, t, hst⟩ := b_bezout ℬ ha0 hp0 fun q hq hqa hqp => by
        rcases hp.2 q hqp with h1 | rfl
        · exact ne_of_gt hq.1 h1
        · exact hpa hqa
      have e : s * (a * b) = t * (p * b) + b := by
        have := congrArg (· * b) hst
        simpa only [add_mul, one_mul, mul_assoc] using this
      have hdab : dvdM ℬ p (s * (a * b)) := by
        rcases hab with ⟨k, hk⟩; exact ⟨s * k, by rw [hk]; ac_rfl⟩
      rw [e] at hdab
      exact dvdM_sub ℬ ⟨t * b, by ac_rfl⟩ hdab
    · exact False.elim (hpa ⟨0, (mul_zero p).symm⟩)

private lemma exists_common_mult (B : ℬ.str.M) :
    ∃ D : ℬ.str.M, 0 < D ∧ ∀ j, 0 < j → j ≤ B → dvdM ℬ j D := by
  refine b_ind ℬ (P := fun z => ∃ D, 0 < D ∧ ∀ j, 0 < j → j ≤ z → dvdM ℬ j D)
    (ap_ex (ap_and (ap_lt .zero (.var 0))
      (ap_all (ap_imp (ap_lt .zero (.var 0))
        (ap_imp (ap_le (.var 0) (.var 2))
          (ap_ex (ap_eq (.var 2) (.mul (.var 1) (.var 0)))))))))
    ⟨1, b_zero_lt_one ℬ, fun j hj0 hle => False.elim (not_lt_of_ge hle hj0)⟩ ?_ B
  intro b ⟨D, hD0, hD⟩
  have hb1 : 0 < b + 1 := (b_lt_iff_add ℬ 0 _).mpr ⟨b, by rw [zero_add]⟩
  refine ⟨D * (b + 1), b_mul_pos ℬ hD0 hb1, fun j hj0 hle => ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact dvdM_mul_right ℬ (hD j hj0 ((b_lt_succ_iff ℬ j b).mp hlt)) (b + 1)
  · exact ⟨D, mul_comm D (b + 1)⟩

/-- Extending a finite `β`-coded sequence by one more value `v` at index `m`. -/
private lemma beta_extend (c d m v : ℬ.str.M) :
    ∃ c' d' : ℬ.str.M, (∀ k < m, betaM ℬ c' d' k = betaM ℬ c d k) ∧ betaM ℬ c' d' m = v := by
  let B := c + m + v + 1
  obtain ⟨D, hD0, hD⟩ := exists_common_mult ℬ B
  have hBD : B ≤ D := by
    have hB0 : 0 < B := (b_lt_iff_add ℬ 0 B).mpr ⟨c + m + v, by rw [zero_add]⟩
    rcases hD B hB0 le_rfl with ⟨q, hq⟩
    rcases b_cases ℬ q with rfl | ⟨w, rfl⟩
    · rw [mul_zero] at hq; exact False.elim (ne_of_gt hD0 hq)
    · rw [hq, mul_add, mul_one, add_comm]; exact b_le_add_right ℬ B (B * w)
  let μ (k : ℬ.str.M) : ℬ.str.M := (k + 1) * D + 1
  have hμ_gt : ∀ k, B < μ k := fun k => by
    have hDle : D ≤ (k + 1) * D := by rw [add_mul, one_mul, add_comm]; exact b_le_add_right ℬ D _
    exact lt_of_le_of_lt (le_trans hBD hDle) ((b_lt_iff_add ℬ _ _).mpr ⟨0, by rw [add_zero]⟩)
  -- Encode target sequence `val k = if k < m then betaM c d k else v` arithmetically.
  let val (k : ℬ.str.M) : ℬ.str.M := if k < m then betaM ℬ c d k else v
  have hval_lt : ∀ k, val k < μ k := fun k => by
    refine lt_of_le_of_lt ?_ (hμ_gt k)
    dsimp only [val]; split_ifs
    · have hc : betaM ℬ c d k ≤ c :=
        modM_le ℬ c _ ((b_lt_iff_add ℬ 0 _).mpr ⟨_, by rw [zero_add]⟩)
      exact le_trans hc (by dsimp [B]; simp only [add_assoc]; exact b_le_add_right ℬ c _)
    · dsimp [B]
      have : c + m + v + 1 = v + (c + m + 1) := by ac_rfl
      rw [this]; exact b_le_add_right ℬ v _
  -- Build `(C, P)` for `k < s` (for `s ≤ m + 1`) by arithmetical induction on `s`!
  have hcrt : ∀ s : ℬ.str.M, s ≤ m + 1 →
      ∃ C P : ℬ.str.M, 0 < P ∧
        (∀ p, isPrimeM ℬ p → dvdM ℬ p P → ∃ j < s, dvdM ℬ p (μ j)) ∧
        ∀ j < s, dvdM ℬ (μ j) P ∧ modM ℬ C (μ j) = val j := by
    have hgoal : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M =>
        a 0 ≤ m + 1 → ∃ C P : ℬ.str.M, 0 < P ∧
          (∀ p, isPrimeM ℬ p → dvdM ℬ p P → ∃ j < a 0, dvdM ℬ p (μ j)) ∧
          ∀ j < a 0, dvdM ℬ (μ j) P ∧ modM ℬ C (μ j) = val j) := by
      -- Introduce `c, d, m, v, D` as parameters via `ap_const`.
      have apDvd : ∀ {r} (s t : L2Term r),
          ArithPred ℬ.str (fun u : Fin r → ℬ.str.M =>
            dvdM ℬ (l2Eval ℬ.str u s) (l2Eval ℬ.str u t)) := fun s t =>
        ap_congr (ap_ex (ap_eq (t.rename Fin.succ) (.mul (s.rename Fin.succ) (.var 0))))
          fun _ => exists_congr fun _ => by simp only [l2Eval, l2Eval_rename]; rfl
      have apPr : ∀ {r} (s : L2Term r),
          ArithPred ℬ.str (fun u : Fin r → ℬ.str.M => isPrimeM ℬ (l2Eval ℬ.str u s)) := fun s =>
        ap_and (ap_lt .one s) (ap_congr (ap_all (ap_imp (apDvd (.var 0) (s.rename Fin.succ))
          (ap_or (ap_eq (.var 0) .one) (ap_eq (.var 0) (s.rename Fin.succ)))))
          fun _ => forall_congr' fun _ => by simp only [l2Eval, l2Eval_rename]; rfl)
      have hpart1 : ArithPred ℬ.str (fun u : Fin 8 → ℬ.str.M =>
          ∀ p, isPrimeM ℬ p → dvdM ℬ p (u 0) →
            ∃ j < u 7, dvdM ℬ p ((j + 1) * u 2 + 1)) :=
        ap_congr (ap_all (ap_imp (apPr (.var 0)) (ap_imp (apDvd (.var 0) (.var 1))
          (ap_ex (ap_and (ap_lt (.var 0) (.var 9))
            (apDvd (.var 1) (.add (.mul (.add (.var 0) .one) (.var 4)) .one)))))))
          (fun _ => Iff.rfl)
      have hpart2 : ArithPred ℬ.str (fun u : Fin 8 → ℬ.str.M =>
          ∀ j < u 7, dvdM ℬ ((j + 1) * u 2 + 1) (u 0) ∧
            (j < u 4 → betaM ℬ (u 1) (u 2) j = betaM ℬ (u 6) (u 5) j) ∧
            (¬ j < u 4 → betaM ℬ (u 1) (u 2) j = u 3)) :=
        ap_congr (ap_all (ap_imp (ap_lt (.var 0) (.var 8)) (ap_and
          (apDvd (.add (.mul (.add (.var 0) .one) (.var 3)) .one) (.var 1)) (ap_and
          (ap_imp (ap_lt (.var 0) (.var 5))
            (ap_let ℬ (g := fun b : Fin 9 → ℬ.str.M => betaM ℬ (b 7) (b 6) (b 0))
              (ap_beta_fn ℬ (.var 7) (.var 6) (.var 0))
              (ap_beta ℬ (.var 3) (.var 4) (.var 1) (.var 0))))
          (ap_imp (ap_not (ap_lt (.var 0) (.var 5)))
            (ap_beta ℬ (.var 2) (.var 3) (.var 0) (.var 4)))))))
          (fun a => forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ =>
            and_congr (imp_congr_right fun _ => by
              have c3 : Fin.cases (betaM ℬ (Fin.cases x a 7) (Fin.cases x a 6) (Fin.cases x a 0))
                  (fun i => Fin.cases x a i) 3 = a 1 := rfl
              have c4 : Fin.cases (betaM ℬ (Fin.cases x a 7) (Fin.cases x a 6) (Fin.cases x a 0))
                  (fun i => Fin.cases x a i) 4 = a 2 := rfl
              have c1 : Fin.cases (betaM ℬ (Fin.cases x a 7) (Fin.cases x a 6) (Fin.cases x a 0))
                  (fun i => Fin.cases x a i) 1 = x := rfl
              have c0 : Fin.cases (betaM ℬ (Fin.cases x a 7) (Fin.cases x a 6) (Fin.cases x a 0))
                  (fun i => Fin.cases x a i) 0 = betaM ℬ (a 6) (a 5) x := rfl
              dsimp only [l2Eval]
              rw [c3, c4, c1, c0]) Iff.rfl)
      have hgen : ArithPred ℬ.str (fun w : Fin 6 → ℬ.str.M =>
          w 5 ≤ w 2 + 1 → ∃ C P : ℬ.str.M, 0 < P ∧
            (∀ p, isPrimeM ℬ p → dvdM ℬ p P →
              ∃ j < w 5, dvdM ℬ p ((j + 1) * w 0 + 1)) ∧
            ∀ j < w 5, dvdM ℬ ((j + 1) * w 0 + 1) P ∧
              (j < w 2 → betaM ℬ C (w 0) j = betaM ℬ (w 4) (w 3) j) ∧
              (¬ j < w 2 → betaM ℬ C (w 0) j = w 1)) :=
        ap_congr (ap_imp (ap_le (.var 5) (.add (.var 2) .one))
          (ap_ex (ap_ex (ap_and (ap_lt .zero (.var 0)) (ap_and hpart1 hpart2)))))
          (fun _ => Iff.rfl)
      have h5 := ap_const c (ap_const d (ap_const m (ap_const v (ap_const D hgen
        ℬ.isACA) ℬ.isACA) ℬ.isACA) ℬ.isACA) ℬ.isACA
      rcases h5 with ⟨k, φ, hφ, A, e⟩
      refine ⟨k, φ, hφ, A, fun a => (?_ : _ ↔ _).trans (e a)⟩
      refine imp_congr_right fun _ => exists_congr fun C => exists_congr fun P =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
          imp_congr_right fun _ => and_congr_right fun _ => ?_
      change modM ℬ C (μ j) = val j ↔
        (j < m → betaM ℬ C D j = betaM ℬ c d j) ∧ (¬ j < m → betaM ℬ C D j = v)
      by_cases hjm : j < m <;> simp [val, betaM, μ, hjm, eq_comm]
    refine b_ind ℬ (P := fun s => s ≤ m + 1 → _) hgoal (fun _ => ⟨0, 1, b_zero_lt_one ℬ,
      fun p hp h1 => False.elim (ne_of_gt hp.1 (dvdM_one ℬ h1)),
      fun j hj => False.elim (aca_not_lt_zero ℬ.isACA j hj)⟩) ?_
    intro s₀ ih hs1
    have hs : s₀ ≤ m := (b_lt_succ_iff ℬ s₀ m).mp ((b_succ_le_iff ℬ s₀ (m + 1)).mp hs1)
    obtain ⟨C, P, hP0, hPpr, hC⟩ := ih (le_trans hs (b_le_add_right ℬ m 1))
    have hμ0 : 0 < μ s₀ := (b_lt_iff_add ℬ 0 _).mpr ⟨_, by rw [zero_add]⟩
    have hcop : ∀ p, isPrimeM ℬ p → dvdM ℬ p P → ¬ dvdM ℬ p (μ s₀) := by
      intro p hp hpP hpμ
      obtain ⟨j, hjs, hpj⟩ := hPpr p hp hpP
      rcases (b_lt_iff_add ℬ j s₀).mp hjs with ⟨w, rfl⟩
      have hdiff : μ (j + w + 1) = μ j + (w + 1) * D := by
        dsimp only [μ]; simp only [add_mul]; ac_rfl
      have hpd : dvdM ℬ p ((w + 1) * D) := dvdM_sub ℬ hpj (hdiff ▸ hpμ)
      have hpD : dvdM ℬ p D := by
        rcases prime_dvd_mul ℬ hp hpd with hpw | hpD
        · refine dvdM_trans ℬ hpw (hD (w + 1) ((b_lt_iff_add ℬ 0 _).mpr ⟨w, by rw [zero_add]⟩) ?_)
          have : w + 1 ≤ j + w + 1 := by
            rw [add_assoc j w 1, add_comm j]; exact b_le_add_right ℬ (w + 1) j
          refine le_trans this (le_trans hs ?_)
          dsimp [B]
          have : c + m + v + 1 = m + (c + v + 1) := by ac_rfl
          rw [this]; exact b_le_add_right ℬ m _
        · exact hpD
      have hp1 : dvdM ℬ p 1 := by
        rcases hpD with ⟨kD, hkD⟩
        exact dvdM_sub ℬ ⟨(j + 1) * kD, by rw [hkD]; ac_rfl⟩ hpj
      exact ne_of_gt hp.1 (dvdM_one ℬ hp1)
    obtain ⟨u, q, huq⟩ := b_bezout ℬ hP0 hμ0 hcop
    -- Solve `C + t * P ≡ val s (mod μ s₀)`: take `t = u * (val s + μ s₀ * C - C)`.
    have hCle : C ≤ C * μ s₀ := by
      have h1 : 1 ≤ μ s₀ := by simpa [zero_add] using (b_succ_le_iff ℬ 0 _).mpr hμ0
      simpa [mul_one] using b_mul_le_mul_left ℬ h1 C
    rcases (b_le_iff_add ℬ C (val s₀ + C * μ s₀)).mp
      (le_trans hCle (by rw [add_comm]; exact b_le_add_right ℬ _ _)) with ⟨δ, hδ⟩
    let C' := C + δ * u * P
    refine ⟨C', P * μ s₀, b_mul_pos ℬ hP0 hμ0, fun p hp hd => ?_, fun j hj => ?_⟩
    · rcases prime_dvd_mul ℬ hp hd with h1 | h2
      · obtain ⟨j, hjs, hpj⟩ := hPpr p hp h1
        exact ⟨j, lt_of_lt_of_le hjs (b_le_add_right ℬ s₀ 1), hpj⟩
      · exact ⟨s₀, (b_lt_succ_iff ℬ s₀ s₀).mpr le_rfl, h2⟩
    · rcases (b_lt_succ_iff ℬ j s₀).mp hj with hlt | heqj
      · obtain ⟨⟨rP, hrP⟩, hCj⟩ := hC j hlt
        refine ⟨⟨rP * μ s₀, by rw [hrP, mul_assoc]⟩, ?_⟩
        have hμj0 : 0 < μ j := (b_lt_iff_add ℬ 0 _).mpr ⟨_, by rw [zero_add]⟩
        obtain ⟨qj, hqj, hrj⟩ := (modM_spec ℬ hμj0).mp hCj
        refine (modM_spec ℬ hμj0).mpr ⟨qj + δ * u * rP, ?_, hrj⟩
        dsimp only [C']; rw [hqj, hrP]
        simp only [mul_add]; ac_rfl
      · subst heqj; refine ⟨⟨P, mul_comm P (μ j)⟩, (modM_spec ℬ hμ0).mpr ⟨δ * q + C, ?_, hval_lt j⟩⟩
        have e1 : C + δ * u * P = C + δ * (q * μ j + 1) := by rw [mul_assoc δ u P, huq]
        dsimp only [C']; rw [e1, mul_add, mul_one, add_comm (δ * (q * μ j)) δ, ← add_assoc, ← hδ]
        simp only [mul_add]; ac_rfl
  obtain ⟨C, _, _, _, hC⟩ := hcrt (m + 1) le_rfl
  refine ⟨C, D, fun k hkm => ?_, ?_⟩
  · have := hC k (lt_of_lt_of_le hkm (b_le_add_right ℬ m 1))
    simpa [val, hkm, betaM, μ] using this.2
  · have := hC m ((b_lt_succ_iff ℬ m m).mpr le_rfl)
    simpa [val, lt_irrefl m, betaM, μ] using this.2

/-- Relation stating that `(c, d)` codes the `R_0`-trace of `(g, m)` up to `n` ending at `y`. -/
private def isRecTrace (g : ℬ.str.M → ℬ.str.M → ℬ.str.M) (m n y : ℬ.str.M) : Prop :=
  ∃ c d : ℬ.str.M, betaM ℬ c d 0 = m ∧
    (∀ k < n, betaM ℬ c d (k + 1) = g k (betaM ℬ c d k)) ∧ betaM ℬ c d n = y

private lemma ap_isRecTrace {r : ℕ} {u : ℬ.str.M → ℬ.str.M} (hu : InM1 ℬ u)
    (ti tm tn ty : L2Term r) :
    ArithPred ℬ.str (fun a : Fin r → ℬ.str.M =>
      isRecTrace ℬ (fun k w => u (pairM ℬ (l2Eval ℬ.str a ti) (pairM ℬ k w)))
        (l2Eval ℬ.str a tm) (l2Eval ℬ.str a tn) (l2Eval ℬ.str a ty)) := by
  have hstep : ArithPred ℬ.str (fun a : Fin (r + 3) → ℬ.str.M =>
      -- 0 = k, 1 = d, 2 = c, 3.. = outer
      betaM ℬ (a 2) (a 1) (a 0 + 1) =
        u (pairM ℬ (l2Eval ℬ.str (fun j => a j.succ.succ.succ) ti)
          (pairM ℬ (a 0) (betaM ℬ (a 2) (a 1) (a 0))))) := by
    let ti3 : L2Term (r + 6) := ti.rename (fun j => j.succ.succ.succ.succ.succ.succ)
    have h0 :=
      ap_let ℬ (g := fun b : Fin (r + 3) → ℬ.str.M => betaM ℬ (b 2) (b 1) (b 0))
        (ap_beta_fn ℬ (.var 2) (.var 1) (.var 0))
        (ap_let ℬ (g := fun b : Fin (r + 4) → ℬ.str.M => betaM ℬ (b 3) (b 2) (b 1 + 1))
          (ap_beta_fn ℬ (.var 3) (.var 2) (.add (.var 1) .one))
          (ap_let ℬ (g := fun b : Fin (r + 5) → ℬ.str.M => pairM ℬ (b 2) (b 1))
            (ap_pair_fn ℬ (.var 2) (.var 1))
            (ap_let ℬ (g := fun b : Fin (r + 6) → ℬ.str.M => pairM ℬ (l2Eval ℬ.str b ti3) (b 0))
              (ap_pair_fn ℬ ti3 (.var 0))
              (ap_m1 ℬ hu (.var 0) (.var 2)))))
    rcases h0 with ⟨k, φ, hφ, A, e⟩
    refine ⟨k, φ, hφ, A, fun a => (?_ : _ ↔ _).trans (e a)⟩
    have eti : ∀ x₁ x₂ x₃, l2Eval ℬ.str (Fin.cases x₁ (Fin.cases x₂ (Fin.cases x₃ a))) ti3 =
        l2Eval ℬ.str (fun j => a j.succ.succ.succ) ti :=
      fun _ _ _ => by dsimp only [ti3]; rw [l2Eval_rename]; rfl
    let v0 := betaM ℬ (a 2) (a 1) (a 0)
    let v1 := betaM ℬ (a 2) (a 1) (a 0 + 1)
    let v2 := pairM ℬ (a 0) v0
    show v1 = u (pairM ℬ (l2Eval ℬ.str (fun j => a j.succ.succ.succ) ti) v2) ↔
      u (pairM ℬ (l2Eval ℬ.str (Fin.cases v2 (Fin.cases v1 (Fin.cases v0 a))) ti3) v2) = v1
    rw [eti, eq_comm]
  let wk2 : ∀ {q}, L2Term q → L2Term (q + 2) := fun t => t.rename (fun j => j.succ.succ)
  rcases ap_ex (ap_ex (ap_and (ap_beta ℬ (.var 1) (.var 0) .zero (wk2 tm))
    (ap_and (ap_all (ap_imp (ap_lt (.var 0) ((wk2 tn).rename Fin.succ)) hstep))
      (ap_beta ℬ (.var 1) (.var 0) (wk2 tn) (wk2 ty))))) with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => (?_ : isRecTrace ℬ _ _ _ _ ↔ _).trans (e a)⟩
  have ew : ∀ (s : L2Term r) c d, l2Eval ℬ.str (Fin.cases d (Fin.cases c a)) (wk2 s) =
      l2Eval ℬ.str a s := fun _ _ _ => by rw [l2Eval_rename]; rfl
  have ew3 : ∀ (s : L2Term r) k c d,
      l2Eval ℬ.str (Fin.cases k (Fin.cases d (Fin.cases c a))) ((wk2 s).rename Fin.succ) =
      l2Eval ℬ.str a s := fun _ _ _ _ => by rw [l2Eval_rename, l2Eval_rename]; rfl
  simp only [isRecTrace, ew, ew3]; rfl

private lemma isRecTrace_exists {g : ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) (m n : ℬ.str.M) :
    ∃ y, isRecTrace ℬ g m n y := by
  let u (q : ℬ.str.M) : ℬ.str.M := g (fstM ℬ (sndM ℬ q)) (sndM ℬ (sndM ℬ q))
  have hu : InM1 ℬ u := inM1_comp ℬ hg (inM1_snd ℬ)
  have hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M => ∃ y, isRecTrace ℬ g m (a 0) y) := by
    have h0 := ap_const (n := 1) m (ap_ex (ap_isRecTrace ℬ hu .zero (.var 1) (.var 2) (.var 0))) ℬ.isACA
    rcases h0 with ⟨k, φ, hφ, A, e⟩
    refine ⟨k, φ, hφ, A, fun a => (?_ : _ ↔ _).trans (e a)⟩
    refine exists_congr fun y => ?_
    have eu : (fun k w => u (pairM ℬ 0 (pairM ℬ k w))) = g :=
      funext fun k => funext fun w => by dsimp only [u]; rw [sndM_pair, fstM_pair, sndM_pair]
    change isRecTrace ℬ g m (a 0) y ↔ isRecTrace ℬ (fun k w => u (pairM ℬ 0 (pairM ℬ k w))) m (a 0) y
    rw [eu]
  refine b_ind ℬ (P := fun z => ∃ y, isRecTrace ℬ g m z y) hP ?_ ?_ n
  · obtain ⟨c, d, -, h0⟩ := beta_extend ℬ 0 0 0 m
    exact ⟨m, c, d, h0, fun k hk => False.elim (aca_not_lt_zero ℬ.isACA k hk), h0⟩
  · rintro n' ⟨y, c, d, h0, hstep, hn⟩
    obtain ⟨c', d', hprev, hlast⟩ := beta_extend ℬ c d (n' + 1) (g n' y)
    have hlt1 : ∀ k ≤ n', k < n' + 1 := fun k hk => (b_lt_succ_iff ℬ k n').mpr hk
    refine ⟨g n' y, c', d', (hprev 0 (hlt1 0 (b_zero_le ℬ n'))).trans h0, fun k hk => ?_, hlast⟩
    rcases lt_or_eq_of_le ((b_lt_succ_iff ℬ k n').mp hk) with hkn | rfl
    · rw [hprev (k + 1) (hlt1 _ ((b_succ_le_iff ℬ k n').mpr hkn)),
        hprev k (hlt1 k (le_of_lt hkn)), hstep k hkn]
    · rw [hlast, hprev k (hlt1 k le_rfl), hn]

private lemma isRecTrace_unique {g : ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) {m n y₁ y₂ : ℬ.str.M}
    (h1 : isRecTrace ℬ g m n y₁) (h2 : isRecTrace ℬ g m n y₂) : y₁ = y₂ := by
  rcases h1 with ⟨c₁, d₁, h01, hs1, hn1⟩; rcases h2 with ⟨c₂, d₂, h02, hs2, hn2⟩
  have hagree : ∀ k, k ≤ n → betaM ℬ c₁ d₁ k = betaM ℬ c₂ d₂ k := by
    have hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M =>
        a 0 ≤ n → betaM ℬ c₁ d₁ (a 0) = betaM ℬ c₂ d₂ (a 0)) :=
      ap_congr (ap_const c₁ (ap_const d₁ (ap_const c₂ (ap_const d₂ (ap_const n
        (ap_imp (ap_le (.var 5) (.var 0))
          (ap_let ℬ (g := fun b => betaM ℬ (b 4) (b 3) (b 5))
            (ap_beta_fn ℬ (.var 4) (.var 3) (.var 5))
            (ap_beta ℬ (.var 3) (.var 2) (.var 6) (.var 0))))
        ℬ.isACA) ℬ.isACA) ℬ.isACA) ℬ.isACA) ℬ.isACA)
        (fun a => imp_congr Iff.rfl (eq_comm (a := betaM ℬ c₁ d₁ (a 0))))
    refine b_ind ℬ (P := fun z => z ≤ n → betaM ℬ c₁ d₁ z = betaM ℬ c₂ d₂ z)
      hP (fun _ => h01.trans h02.symm) (fun k ih hk1 => ?_)
    have hkn : k < n := (b_succ_le_iff ℬ k n).mp hk1
    rw [hs1 k hkn, hs2 k hkn, ih (le_of_lt hkn)]
  have _ := hg
  exact hn1.symm.trans ((hagree n le_rfl).trans hn2)

private noncomputable def rec0M (g : ℬ.str.M → ℬ.str.M → ℬ.str.M)
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) (m n : ℬ.str.M) : ℬ.str.M :=
  Classical.choose (isRecTrace_exists ℬ hg m n)

private lemma rec0M_iff {g : ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) {m n y : ℬ.str.M} :
    rec0M ℬ g hg m n = y ↔ isRecTrace ℬ g m n y :=
  ⟨fun e => e ▸ Classical.choose_spec (isRecTrace_exists ℬ hg m n),
    fun h => isRecTrace_unique ℬ hg (Classical.choose_spec (isRecTrace_exists ℬ hg m n)) h⟩

private lemma rec0M_zero {g : ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) (m : ℬ.str.M) :
    rec0M ℬ g hg m 0 = m := by
  obtain ⟨c, d, -, h0⟩ := beta_extend ℬ 0 0 0 m
  exact (rec0M_iff ℬ hg).mpr ⟨c, d, h0, fun k hk => False.elim (aca_not_lt_zero ℬ.isACA k hk), h0⟩

private lemma rec0M_succ {g : ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hg : InM1 ℬ (fun p => g (fstM ℬ p) (sndM ℬ p))) (m n : ℬ.str.M) :
    rec0M ℬ g hg m (n + 1) = g n (rec0M ℬ g hg m n) := by
  obtain ⟨c, d, h0, hs, hn⟩ := (rec0M_iff ℬ hg).mp (rfl : rec0M ℬ g hg m n = _)
  obtain ⟨c', d', hprev, hlast⟩ := beta_extend ℬ c d (n + 1) (g n (rec0M ℬ g hg m n))
  refine (rec0M_iff ℬ hg).mpr ⟨c', d',
    (hprev 0 ((b_lt_succ_iff ℬ 0 n).mpr (b_zero_le ℬ n))).trans h0, fun k hk => ?_, hlast⟩
  rcases lt_or_eq_of_le ((b_lt_succ_iff ℬ k n).mp hk) with hkn | rfl
  · rw [hprev (k + 1) ((b_lt_succ_iff ℬ _ n).mpr ((b_succ_le_iff ℬ k n).mpr hkn)),
      hprev k ((b_lt_succ_iff ℬ k n).mpr (le_of_lt hkn)), hs k hkn]
  · rw [hlast, hprev k ((b_lt_succ_iff ℬ k k).mpr le_rfl), hn]

private lemma inM1_rec0 {G : ℬ.str.M → ℬ.str.M → ℬ.str.M → ℬ.str.M}
    (hG : ∀ i, InM1 ℬ (fun p => G i (fstM ℬ p) (sndM ℬ p)))
    (hu : InM1 ℬ (fun p => G (fstM ℬ p) (fstM ℬ (sndM ℬ p)) (sndM ℬ (sndM ℬ p))))
    {fm fn : ℬ.str.M → ℬ.str.M} (hfm : InM1 ℬ fm) (hfn : InM1 ℬ fn) :
    InM1 ℬ (fun i => rec0M ℬ (G i) (hG i) (fm i) (fn i)) := by
  refine inM1_of_ap ℬ ?_
  have h0 := ap_let ℬ (g := fun b : Fin 2 → ℬ.str.M => fm (b 0)) (ap_m1_fn ℬ hfm (.var 0))
    (ap_let ℬ (g := fun b : Fin 3 → ℬ.str.M => fn (b 1)) (ap_m1_fn ℬ hfn (.var 1))
      (ap_isRecTrace ℬ hu (.var 2) (.var 1) (.var 0) (.var 3)))
  rcases h0 with ⟨k, φ, hφ, A, e⟩
  refine ⟨k, φ, hφ, A, fun a => (rec0M_iff ℬ (hG (a 0))).trans ((?_ : _ ↔ _).trans (e a))⟩
  have eg : G (a 0) = (fun k w => G (fstM ℬ (pairM ℬ (a 0) (pairM ℬ k w)))
      (fstM ℬ (sndM ℬ (pairM ℬ (a 0) (pairM ℬ k w))))
      (sndM ℬ (sndM ℬ (pairM ℬ (a 0) (pairM ℬ k w))))) :=
    funext fun k => funext fun w => by simp only [fstM_pair, sndM_pair]
  show isRecTrace ℬ (G (a 0)) (fm (a 0)) (fn (a 0)) (a 1) ↔
    isRecTrace ℬ (fun k w => G (fstM ℬ (pairM ℬ (a 0) (pairM ℬ k w)))
      (fstM ℬ (sndM ℬ (pairM ℬ (a 0) (pairM ℬ k w))))
      (sndM ℬ (sndM ℬ (pairM ℬ (a 0) (pairM ℬ k w))))) (fm (a 0)) (fn (a 0)) (a 1)
  rw [← eg]

/-! #### Exponential `2^n` in `ℬ` -/

private lemma inM1_dblStep : InM1 ℬ (fun p : ℬ.str.M => sndM ℬ p + sndM ℬ p) :=
  inM1_add ℬ (inM1_snd ℬ) (inM1_snd ℬ)

private noncomputable def exp2M (n : ℬ.str.M) : ℬ.str.M :=
  rec0M ℬ (fun _ a => a + a) (inM1_dblStep ℬ) 1 n

private lemma exp2M_zero : exp2M ℬ 0 = 1 := rec0M_zero ℬ _ 1

private lemma exp2M_succ (n : ℬ.str.M) : exp2M ℬ (n + 1) = (1 + 1) * exp2M ℬ n := by
  rw [exp2M, rec0M_succ, add_mul, one_mul]; rfl

private lemma inM1_exp2M : InM1 ℬ (exp2M ℬ) :=
  inM1_rec0 ℬ (fun _ => inM1_dblStep ℬ)
    (inM1_comp ℬ (inM1_dblStep ℬ) (inM1_snd ℬ)) (inM1_const ℬ 1) (inM1_id ℬ)

private lemma exp2M_pos (n : ℬ.str.M) : 0 < exp2M ℬ n :=
  b_ind ℬ (P := fun z => 0 < exp2M ℬ z) (ap_let ℬ (ap_m1_fn ℬ (inM1_exp2M ℬ) (.var 0)) (ap_lt .zero (.var 0)))
    (by rw [exp2M_zero]; exact b_zero_lt_one ℬ)
    (fun k ih => by rw [exp2M_succ]; exact b_mul_pos ℬ (b_two_pos ℬ) ih) n

private lemma exp2M_add (n m : ℬ.str.M) : exp2M ℬ (n + m) = exp2M ℬ n * exp2M ℬ m :=
  b_ind ℬ (P := fun z => exp2M ℬ (n + z) = exp2M ℬ n * exp2M ℬ z) (ap_const n
    (ap_let ℬ (g := fun b => exp2M ℬ (b 0 + b 1))
      (ap_m1_fn ℬ (inM1_exp2M ℬ) (.add (.var 0) (.var 1)))
      (ap_let ℬ (g := fun b => exp2M ℬ (b 1)) (ap_m1_fn ℬ (inM1_exp2M ℬ) (.var 1))
        (ap_let ℬ (g := fun b => exp2M ℬ (b 3)) (ap_m1_fn ℬ (inM1_exp2M ℬ) (.var 3))
          (ap_eq (.var 2) (.mul (.var 1) (.var 0)))))) ℬ.isACA)
    (by rw [add_zero, exp2M_zero, mul_one])
    (fun k ih => by
      rw [← add_assoc, exp2M_succ, ih, exp2M_succ]
      ac_rfl) m

private lemma lt_exp2M (n : ℬ.str.M) : n < exp2M ℬ n :=
  b_ind ℬ (P := fun z => z < exp2M ℬ z) (ap_let ℬ (ap_m1_fn ℬ (inM1_exp2M ℬ) (.var 0)) (ap_lt (.var 1) (.var 0)))
    (by rw [exp2M_zero]; exact b_zero_lt_one ℬ)
    (fun k ih => by
      rw [exp2M_succ, add_mul, one_mul]
      have h1 : 1 ≤ exp2M ℬ k := by
        simpa [zero_add] using (b_succ_le_iff ℬ 0 _).mpr (exp2M_pos ℬ k)
      exact lt_of_lt_of_le (b_add_lt_add_right ℬ ih 1) (b_add_le_add ℬ le_rfl h1)) n

end InBundle
end ACAModelSec

/-! ### Part 3: Plot higher-order type structure, `¬NIN`, and `L_2`-conservativity -/

section PlotModel

variable (ℬ : ACABundle)

/-- The plot type structure over `ℬ`: `PlotObj ℬ σ = ⟨A_σ, Plot_σ⟩`, where `A_0 = M`,
`Plot_0 = InM1`, and morphisms at `ρ → τ` are functions mapping `ρ`-plots to `τ`-plots. -/
private abbrev PlotObj : Ty → Σ X : Type, (ℬ.str.M → X) → Prop
  | .zero => ⟨ℬ.str.M, InM1 ℬ⟩
  | .arrow ρ τ =>
      let D := PlotObj ρ
      let C := PlotObj τ
      ⟨{f : D.1 → C.1 // ∀ y, D.2 y → C.2 (fun p => f (y p))},
       fun g => ∀ y, D.2 y → C.2 (fun p => (g (fstM ℬ p)).1 (y (sndM ℬ p)))⟩

private abbrev PCar (σ : Ty) : Type := (PlotObj ℬ σ).1
private abbrev PPlot (σ : Ty) : (ℬ.str.M → PCar ℬ σ) → Prop := (PlotObj ℬ σ).2

private lemma pplot_precomp : ∀ {σ : Ty} {x : ℬ.str.M → PCar ℬ σ} {h : ℬ.str.M → ℬ.str.M},
    PPlot ℬ σ x → InM1 ℬ h → PPlot ℬ σ (x ∘ h)
  | .zero, _, _, hx, hh => inM1_comp ℬ hx hh
  | .arrow ρ τ, x, h, hx, hh => fun y hy => by
      have hxy := hx y hy
      have hpair : InM1 ℬ (fun p => pairM ℬ (h (fstM ℬ p)) (sndM ℬ p)) :=
        inM1_pair ℬ (inM1_comp ℬ hh (inM1_fst ℬ)) (inM1_snd ℬ)
      have := pplot_precomp hxy hpair
      simpa only [Function.comp_def, fstM_pair, sndM_pair] using this

private lemma pplot_const : ∀ {σ : Ty} (z : PCar ℬ σ), PPlot ℬ σ (fun _ => z)
  | .zero, z => inM1_const ℬ z
  | .arrow _ _, z => fun _ hy => z.2 _ (pplot_precomp ℬ hy (inM1_snd ℬ))

private lemma pplot_app {ρ τ : Ty} {f : ℬ.str.M → PCar ℬ (.arrow ρ τ)}
    {x : ℬ.str.M → PCar ℬ ρ} (hf : PPlot ℬ (.arrow ρ τ) f) (hx : PPlot ℬ ρ x) :
    PPlot ℬ τ (fun p => (f p).1 (x p)) := by
  have := pplot_precomp ℬ (hf x hx) (inM1_pair ℬ (inM1_id ℬ) (inM1_id ℬ))
  simpa only [Function.comp_def, fstM_pair, sndM_pair, id] using this

private def mkArrow {ρ τ : Ty} (f : PCar ℬ ρ → PCar ℬ τ)
    (hf : ∀ y, PPlot ℬ ρ y → PPlot ℬ τ (fun p => f (y p))) : PCar ℬ (.arrow ρ τ) :=
  ⟨f, hf⟩

private def mkArrow2 {δ ρ τ : Ty} (f : PCar ℬ δ → PCar ℬ ρ → PCar ℬ τ)
    (hf : ∀ x y, PPlot ℬ δ x → PPlot ℬ ρ y → PPlot ℬ τ (fun p => f (x p) (y p))) :
    PCar ℬ (.arrow δ (.arrow ρ τ)) :=
  mkArrow ℬ (fun x => mkArrow ℬ (f x) (fun y hy => hf _ y (pplot_const ℬ x) hy))
    (fun _ hx _ hy => hf _ _ (pplot_precomp ℬ hx (inM1_fst ℬ)) (pplot_precomp ℬ hy (inM1_snd ℬ)))

private def mkArrow3 {α δ ρ τ : Ty} (f : PCar ℬ α → PCar ℬ δ → PCar ℬ ρ → PCar ℬ τ)
    (hf : ∀ w x y, PPlot ℬ α w → PPlot ℬ δ x → PPlot ℬ ρ y →
      PPlot ℬ τ (fun p => f (w p) (x p) (y p))) :
    PCar ℬ (.arrow α (.arrow δ (.arrow ρ τ))) :=
  mkArrow ℬ (fun w => mkArrow2 ℬ (f w) (fun x y hx hy => hf _ x y (pplot_const ℬ w) hx hy))
    (fun _w hw _x hx _y hy => hf _ _ _
      (pplot_precomp ℬ hw (inM1_comp ℬ (inM1_fst ℬ) (inM1_fst ℬ)))
      (pplot_precomp ℬ hx (inM1_comp ℬ (inM1_snd ℬ) (inM1_fst ℬ)))
      (pplot_precomp ℬ hy (inM1_snd ℬ)))

private lemma pcar_ty1_inM1 (f : PCar ℬ ty1) : InM1 ℬ f.1 := f.2 id (inM1_id ℬ)

private def ofInM1 (f : ℬ.str.M → ℬ.str.M) (hf : InM1 ℬ f) : PCar ℬ ty1 :=
  ⟨f, fun _ hy => inM1_comp ℬ hf hy⟩

private lemma pplot_ty1_uncurry {g : ℬ.str.M → PCar ℬ ty1} (hg : PPlot ℬ ty1 g) :
    InM1 ℬ (fun p => (g (fstM ℬ p)).1 (sndM ℬ p)) :=
  hg id (inM1_id ℬ)

/-- Interpretation of the primitive constants of `RCA_0^ω` in the plot type structure. -/
private noncomputable def evalConst : {σ : Ty} → HOConst σ → PCar ℬ σ
  | _, .zero => (0 : ℬ.str.M)
  | _, .one => (1 : ℬ.str.M)
  | _, .add => mkArrow2 ℬ (· + ·) (fun _ _ hx hy => inM1_add ℬ hx hy)
  | _, .mul => mkArrow2 ℬ (· * ·) (fun _ _ hx hy => inM1_mul ℬ hx hy)
  | _, .kComb _ _ => mkArrow2 ℬ (fun x _ => x) (fun _ _ hx _ => hx)
  | _, .sComb _ _ _ => mkArrow3 ℬ (fun f g x => (f.1 x).1 (g.1 x))
      (fun _ _ _ hf hg hx => pplot_app ℬ (pplot_app ℬ hf hx) (pplot_app ℬ hg hx))
  | _, .rec0 => mkArrow3 ℬ
      (fun g m n => rec0M ℬ (fun k w => (g.1 k).1 w)
        (pplot_app ℬ (pplot_app ℬ (pplot_const ℬ g) (inM1_fst ℬ)) (inM1_snd ℬ)) m n)
      (fun g m n hg hm hn => by
        have hGi : ∀ i, InM1 ℬ (fun p => ((g i).1 (fstM ℬ p)).1 (sndM ℬ p)) := fun i =>
          pplot_app ℬ (pplot_app ℬ (pplot_const ℬ (g i)) (inM1_fst ℬ)) (inM1_snd ℬ)
        have hu : InM1 ℬ (fun p =>
            ((g (fstM ℬ p)).1 (fstM ℬ (sndM ℬ p))).1 (sndM ℬ (sndM ℬ p))) :=
          pplot_app ℬ
            (pplot_app ℬ (pplot_precomp ℬ hg (inM1_fst ℬ))
              (inM1_comp ℬ (inM1_fst ℬ) (inM1_snd ℬ)))
            (inM1_comp ℬ (inM1_snd ℬ) (inM1_snd ℬ))
        exact inM1_rec0 ℬ hGi hu hm hn)

/-- Higher-order environments and satisfaction in the plot model. -/
private abbrev HOEnv : List Ty → Type
  | [] => PUnit
  | σ :: Γ => PCar ℬ σ × HOEnv Γ

private def HOEnv.get {ℬ : ACABundle} :
    {Γ : List Ty} → {σ : Ty} → HOEnv ℬ Γ → HOVar Γ σ → PCar ℬ σ
  | _ :: _, _, (x, _), .vz => x
  | _ :: _, _, (_, γ), .vs v => HOEnv.get γ v

private abbrev hcons {Γ : List Ty} {σ : Ty} (x : PCar ℬ σ) (γ : HOEnv ℬ Γ) :
    HOEnv ℬ (σ :: Γ) := (x, γ)

private noncomputable def hoEval {Γ : List Ty} (γ : HOEnv ℬ Γ) :
    {σ : Ty} → HOTerm Γ σ → PCar ℬ σ
  | _, .var v => γ.get v
  | _, .const c => evalConst ℬ c
  | _, .app f a => (hoEval γ f).1 (hoEval γ a)

private lemma hoEval_plot {Γ : List Ty} {σ τ : Ty} (γ : HOEnv ℬ Γ)
    (t : HOTerm (σ :: Γ) τ) {x : ℬ.str.M → PCar ℬ σ} (hx : PPlot ℬ σ x) :
    PPlot ℬ τ (fun p => hoEval ℬ (hcons ℬ (x p) γ) t) := by
  induction t with
  | var v => cases v with
    | vz => exact hx
    | vs w => exact pplot_const ℬ (γ.get w)
  | const c => exact pplot_const ℬ (evalConst ℬ c)
  | app f a ihf iha => exact pplot_app ℬ ihf iha

private def hoSat : {Γ : List Ty} → HOEnv ℬ Γ → HOFormula Γ → Prop
  | _, _, .falsum => False
  | _, γ, .eq0 s t => hoEval ℬ γ s = hoEval ℬ γ t
  | _, γ, .lt0 s t => hoEval ℬ γ s < hoEval ℬ γ t
  | _, γ, .imp φ ψ => hoSat γ φ → hoSat γ ψ
  | _, γ, .all σ φ => ∀ x : PCar ℬ σ, hoSat (hcons ℬ x γ) φ

private lemma hoEval_rename' {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ)
    (γ : HOEnv ℬ Γ) (δ : HOEnv ℬ Δ) (h : ∀ {σ} (v : HOVar Γ σ), δ.get (ξ v) = γ.get v)
    {σ : Ty} (t : HOTerm Γ σ) : hoEval ℬ δ (t.rename ξ) = hoEval ℬ γ t := by
  induction t with
  | var v => exact h v
  | const _ => rfl
  | app _ _ ih1 ih2 => simp [HOTerm.rename, hoEval, ih1, ih2]

private lemma hoEval_wk {Γ : List Ty} {τ σ : Ty} (x : PCar ℬ τ) (γ : HOEnv ℬ Γ)
    (t : HOTerm Γ σ) : hoEval ℬ (hcons ℬ x γ) t.wk = hoEval ℬ γ t :=
  hoEval_rename' ℬ HOVar.vs γ (hcons ℬ x γ) (fun _ => rfl) t

private lemma hoEval_subst {Γ Δ : List Ty} (θ : ∀ {σ}, HOVar Γ σ → HOTerm Δ σ)
    (γ : HOEnv ℬ Γ) (δ : HOEnv ℬ Δ) (h : ∀ {σ} (v : HOVar Γ σ), hoEval ℬ δ (θ v) = γ.get v)
    {σ : Ty} (t : HOTerm Γ σ) : hoEval ℬ δ (t.subst θ) = hoEval ℬ γ t := by
  induction t with
  | var v => exact h v
  | const _ => rfl
  | app _ _ ih1 ih2 => simp [HOTerm.subst, hoEval, ih1, ih2]

private lemma hoSat_rename :
    ∀ {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ) (γ : HOEnv ℬ Γ) (δ : HOEnv ℬ Δ),
      (∀ {σ} (v : HOVar Γ σ), δ.get (ξ v) = γ.get v) →
      ∀ φ : HOFormula Γ, hoSat ℬ δ (φ.rename ξ) ↔ hoSat ℬ γ φ
  | _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, ξ, γ, δ, h, .eq0 s t => by
      simp [HOFormula.rename, hoSat, hoEval_rename' ℬ ξ γ δ h]
  | _, _, ξ, γ, δ, h, .lt0 s t => by
      simp [HOFormula.rename, hoSat, hoEval_rename' ℬ ξ γ δ h]
  | _, _, ξ, γ, δ, h, .imp φ ψ => by
      simp [HOFormula.rename, hoSat, hoSat_rename ξ γ δ h φ, hoSat_rename ξ γ δ h ψ]
  | _, _, ξ, γ, δ, h, .all σ φ =>
      forall_congr' fun x => hoSat_rename (liftRen ξ) (hcons ℬ x γ) (hcons ℬ x δ)
        (fun v => by cases v with | vz => rfl | vs w => exact h w) φ

private lemma hoSat_wk {Γ : List Ty} {τ : Ty} (x : PCar ℬ τ) (γ : HOEnv ℬ Γ)
    (φ : HOFormula Γ) : hoSat ℬ (hcons ℬ x γ) φ.wk ↔ hoSat ℬ γ φ :=
  hoSat_rename ℬ HOVar.vs γ (hcons ℬ x γ) (fun _ => rfl) φ

private lemma hoSat_subst :
    ∀ {Γ Δ : List Ty} (θ : ∀ {σ}, HOVar Γ σ → HOTerm Δ σ) (γ : HOEnv ℬ Γ) (δ : HOEnv ℬ Δ),
      (∀ {σ} (v : HOVar Γ σ), hoEval ℬ δ (θ v) = γ.get v) →
      ∀ φ : HOFormula Γ, hoSat ℬ δ (φ.subst θ) ↔ hoSat ℬ γ φ
  | _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, θ, γ, δ, h, .eq0 s t => by
      simp [HOFormula.subst, hoSat, hoEval_subst ℬ θ γ δ h]
  | _, _, θ, γ, δ, h, .lt0 s t => by
      simp [HOFormula.subst, hoSat, hoEval_subst ℬ θ γ δ h]
  | _, _, θ, γ, δ, h, .imp φ ψ => by
      simp [HOFormula.subst, hoSat, hoSat_subst θ γ δ h φ, hoSat_subst θ γ δ h ψ]
  | _, _, θ, γ, δ, h, .all σ φ =>
      forall_congr' fun x => hoSat_subst (liftSub θ) (hcons ℬ x γ) (hcons ℬ x δ)
        (fun v => by cases v with | vz => rfl | vs w => exact (hoEval_wk ℬ x δ _).trans (h w)) φ

private lemma hoSat_inst {Γ : List Ty} {τ : Ty} (γ : HOEnv ℬ Γ)
    (φ : HOFormula (τ :: Γ)) (u : HOTerm Γ τ) :
    hoSat ℬ γ (φ.inst u) ↔ hoSat ℬ (hcons ℬ (hoEval ℬ γ u) γ) φ :=
  hoSat_subst ℬ (singleSub u) (hcons ℬ (hoEval ℬ γ u) γ) γ
    (fun v => by cases v with | vz => rfl | vs _ => rfl) φ

private lemma hoSat_closeAll :
    ∀ {Γ : List Ty} (φ : HOFormula Γ),
      hoSat ℬ PUnit.unit (closeAll φ) ↔ ∀ γ : HOEnv ℬ Γ, hoSat ℬ γ φ
  | [], _φ => ⟨fun h ⟨⟩ => h, fun h => h PUnit.unit⟩
  | σ :: _, φ => (hoSat_closeAll (.all σ φ)).trans
      ⟨fun h (x, γ) => h γ x, fun h γ x => h (x, γ)⟩

/-- Defined extensional equality `hoEqTy` coincides with literal equality on `PCar ℬ σ`! -/
private lemma hoSat_eqTy :
    ∀ {σ : Ty} {Γ : List Ty} (γ : HOEnv ℬ Γ) (s t : HOTerm Γ σ),
      hoSat ℬ γ (hoEqTy σ s t) ↔ hoEval ℬ γ s = hoEval ℬ γ t
  | .zero, _, _, _, _ => Iff.rfl
  | .arrow ρ τ, _, γ, s, t => by
      simp only [hoEqTy, hoSat, hoSat_eqTy, hoEval, hoEval_wk]
      exact ⟨fun h => Subtype.ext (funext h), fun h x => congrFun (congrArg Subtype.val h) x⟩

@[simp] private lemma hoSat_not {Γ : List Ty} (γ : HOEnv ℬ Γ) (φ : HOFormula Γ) :
    hoSat ℬ γ (hoNot φ) ↔ ¬ hoSat ℬ γ φ := Iff.rfl

@[simp] private lemma hoSat_and {Γ : List Ty} (γ : HOEnv ℬ Γ) (φ ψ : HOFormula Γ) :
    hoSat ℬ γ (hoAnd φ ψ) ↔ hoSat ℬ γ φ ∧ hoSat ℬ γ ψ := by
  simp [hoAnd, hoSat, Classical.not_imp]

@[simp] private lemma hoSat_or {Γ : List Ty} (γ : HOEnv ℬ Γ) (φ ψ : HOFormula Γ) :
    hoSat ℬ γ (hoOr φ ψ) ↔ hoSat ℬ γ φ ∨ hoSat ℬ γ ψ := by
  simp [hoOr, hoSat]; exact Classical.or_iff_not_imp_left.symm

@[simp] private lemma hoSat_iff {Γ : List Ty} (γ : HOEnv ℬ Γ) (φ ψ : HOFormula Γ) :
    hoSat ℬ γ (hoIff φ ψ) ↔ (hoSat ℬ γ φ ↔ hoSat ℬ γ ψ) := by
  simp [hoIff, hoSat, iff_iff_implies_and_implies]

@[simp] private lemma hoSat_ex {Γ : List Ty} (γ : HOEnv ℬ Γ) (σ : Ty) (φ : HOFormula (σ :: Γ)) :
    hoSat ℬ γ (hoEx σ φ) ↔ ∃ x : PCar ℬ σ, hoSat ℬ (hcons ℬ x γ) φ := by
  simp [hoEx, hoSat]

@[simp] private lemma hoSat_le0 {Γ : List Ty} (γ : HOEnv ℬ Γ) (s t : HOTerm Γ .zero) :
    hoSat ℬ γ (hoLe0 s t) ↔ hoEval ℬ γ s ≤ hoEval ℬ γ t := by
  simp [hoLe0, hoSat]; rfl

/-- Every quantifier-free formula in `L_ω` has an `ArithPred` (even `InM1`) truth slice! -/
private lemma qf_char_inM1 :
    ∀ {Γ : List Ty} {φ : HOFormula Γ}, φ.IsQF →
      ∀ (γ : ℬ.str.M → HOEnv ℬ Γ),
        (∀ {σ} (v : HOVar Γ σ), PPlot ℬ σ (fun p => (γ p).get v)) →
        ∃ c : ℬ.str.M → ℬ.str.M, InM1 ℬ c ∧ ∀ p, c p = 0 ↔ hoSat ℬ (γ p) φ
  | _, .falsum, _, _, _ =>
      ⟨fun _ => 1, inM1_const ℬ 1, fun _ => ⟨fun h => absurd h.symm (ne_of_lt (b_zero_lt_one ℬ)), False.elim⟩⟩
  | _, .eq0 s t, _, γ, hγ => by
      have termPlot : ∀ {σ} (u : HOTerm _ σ), PPlot ℬ σ (fun p => hoEval ℬ (γ p) u) := by
        intro σ u; induction u with
        | var v => exact hγ v
        | const c => exact pplot_const ℬ (evalConst ℬ c)
        | app _ _ ih1 ih2 => exact pplot_app ℬ ih1 ih2
      have hs : InM1 ℬ (fun p => hoEval ℬ (γ p) s) := termPlot s
      have ht : InM1 ℬ (fun p => hoEval ℬ (γ p) t) := termPlot t
      have hS : {p | hoEval ℬ (γ p) s = hoEval ℬ (γ p) t} ∈ ℬ.str.sets :=
        sets_of_ap ℬ.isACA (ap_let ℬ
          (g := fun a : Fin 1 → ℬ.str.M => hoEval ℬ (γ (a 0)) s) (ap_m1_fn ℬ hs (.var 0))
          (ap_let ℬ (g := fun a : Fin 2 → ℬ.str.M => hoEval ℬ (γ (a 1)) t)
            (ap_m1_fn ℬ ht (.var 1)) (ap_eq (.var 1) (.var 0))))
      classical
      refine ⟨fun p => if p ∈ {q | ¬ hoEval ℬ (γ q) s = hoEval ℬ (γ q) t} then 1 else 0, ?_, ?_⟩
      · refine inM1_char ℬ (sets_of_ap ℬ.isACA (P := fun q => ¬ hoEval ℬ (γ q) s = hoEval ℬ (γ q) t) (ap_not (ap_mem (.var 0) hS)))
      · intro p; by_cases he : hoEval ℬ (γ p) s = hoEval ℬ (γ p) t
        · simp [hoSat, he]
        · simp [hoSat, he, ne_of_gt (b_zero_lt_one ℬ)]
  | _, .lt0 s t, _, γ, hγ => by
      have termPlot : ∀ {σ} (u : HOTerm _ σ), PPlot ℬ σ (fun p => hoEval ℬ (γ p) u) := by
        intro σ u; induction u with
        | var v => exact hγ v
        | const c => exact pplot_const ℬ (evalConst ℬ c)
        | app _ _ ih1 ih2 => exact pplot_app ℬ ih1 ih2
      have hs : InM1 ℬ (fun p => hoEval ℬ (γ p) s) := termPlot s
      have ht : InM1 ℬ (fun p => hoEval ℬ (γ p) t) := termPlot t
      have hS : {p | ¬ hoEval ℬ (γ p) s < hoEval ℬ (γ p) t} ∈ ℬ.str.sets :=
        sets_of_ap ℬ.isACA (ap_not (ap_let ℬ (g := fun a : Fin 1 → ℬ.str.M => hoEval ℬ (γ (a 0)) s)
          (ap_m1_fn ℬ hs (.var 0))
          (ap_let ℬ (g := fun a : Fin 2 → ℬ.str.M => hoEval ℬ (γ (a 1)) t)
            (ap_m1_fn ℬ ht (.var 1)) (ap_lt (.var 1) (.var 0)))))
      classical
      refine ⟨fun p => if p ∈ {q | ¬ hoEval ℬ (γ q) s < hoEval ℬ (γ q) t} then 1 else 0,
        inM1_char ℬ hS, fun p => ?_⟩
      by_cases hl : hoEval ℬ (γ p) s < hoEval ℬ (γ p) t
      · simp [hoSat, hl]
      · simp [hoSat, hl, ne_of_gt (b_zero_lt_one ℬ)]
  | _, .imp φ ψ, hqp, γ, hγ => by
      rcases hqp with ⟨hφ, hψ⟩
      obtain ⟨c₁, hc₁, e₁⟩ := qf_char_inM1 hφ γ hγ
      obtain ⟨c₂, hc₂, e₂⟩ := qf_char_inM1 hψ γ hγ
      have hS : {p | c₁ p = 0 ∧ c₂ p ≠ 0} ∈ ℬ.str.sets :=
        sets_of_ap ℬ.isACA (ap_and (ap_m1 ℬ hc₁ (.var 0) .zero)
          (ap_not (ap_m1 ℬ hc₂ (.var 0) .zero)))
      classical
      refine ⟨fun p => if p ∈ {q | c₁ q = 0 ∧ c₂ q ≠ 0} then 1 else 0,
        inM1_char ℬ hS, fun p => ?_⟩
      simp only [hoSat, ← e₁ p, ← e₂ p]
      change (if c₁ p = 0 ∧ c₂ p ≠ 0 then (1 : ℬ.str.M) else 0) = 0 ↔ (c₁ p = 0 → c₂ p = 0)
      by_cases h : c₁ p = 0 ∧ c₂ p ≠ 0
      · rw [if_pos h]
        exact ⟨fun e => absurd e.symm (ne_of_lt (b_zero_lt_one ℬ)), fun hf => absurd (hf h.1) h.2⟩
      · rw [if_neg h]
        exact ⟨fun _ h1 => Classical.byContradiction fun h2 => h ⟨h1, h2⟩, fun _ => rfl⟩

/-- Soundness of `RCA_0^ω` in the plot type structure `PlotObj ℬ`. -/
private lemma plot_models_rca0 (ψ : HOFormula []) (hψ : RCA0Omega ψ) :
    hoSat ℬ PUnit.unit ψ := by
  cases hψ with
  | succNeZero => exact fun x => b_succ_ne_zero ℬ x
  | succInj => exact fun x y e => aca_succ_inj ℬ.isACA e
  | addZero => exact fun x => add_zero x
  | addSucc => exact fun x y => aca_add_succ ℬ.isACA x y
  | mulZero => exact fun x => mul_zero x
  | mulSucc => exact fun x y => aca_mul_succ ℬ.isACA x y
  | notLtZero => exact fun x => aca_not_lt_zero ℬ.isACA x
  | ltSucc =>
      intro x y
      exact (hoSat_iff ℬ _ _ _).mpr ((b_lt_succ_iff ℬ x y).trans
        (hoSat_le0 ℬ (Γ := [.zero, .zero]) (y, (x, PUnit.unit)) (.var (.vs .vz)) (.var .vz)).symm)
  | kAx ρ τ => exact fun x y => (hoSat_eqTy ℬ _ _ _).mpr rfl
  | sAx δ ρ τ => exact fun f g x => (hoSat_eqTy ℬ _ _ _).mpr rfl
  | recZero => exact fun f m => rec0M_zero ℬ (pplot_app ℬ (pplot_app ℬ (pplot_const ℬ f) (inM1_fst ℬ)) (inM1_snd ℬ)) m
  | recSucc => exact fun f m n => rec0M_succ ℬ (pplot_app ℬ (pplot_app ℬ (pplot_const ℬ f) (inM1_fst ℬ)) (inM1_snd ℬ)) m n
  | ext ρ τ =>
      intro f x y hxy
      rw [hoSat_eqTy] at hxy ⊢
      exact congrArg f.1 hxy
  | @qfInd Γ φ hqf =>
      rw [hoSat_closeAll]; intro γ h0 hstep
      rw [hoSat_inst] at h0
      have hγ : ∀ {σ} (v : HOVar (.zero :: Γ) σ), PPlot ℬ σ (fun p => ((p, γ) : HOEnv ℬ _).get v)
        | _, .vz => inM1_id ℬ
        | _, .vs w => pplot_const ℬ (γ.get w)
      obtain ⟨c, hc, ec⟩ := qf_char_inM1 ℬ hqf (fun p => (p, γ)) hγ
      have hS := sets_of_inM1 ℬ hc 0
      intro x; refine (ec x).mp (set_ind ℬ.isACA hS ((ec 0).mpr h0) (fun y hy => (ec (y + 1)).mpr ?_) x)
      have hs := hstep y ((ec y).mp hy)
      exact (hoSat_subst ℬ succTopSub (hcons ℬ (σ := .zero) (y + 1) γ) (hcons ℬ (σ := .zero) y γ)
        (fun v => by cases v with | vz => rfl | vs _ => rfl) φ).mp hs
  | @qfAC10 Γ φ hqf =>
      rw [hoSat_closeAll]; intro γ hall
      replace hall : ∀ f : PCar ℬ ty1, ∃ x : ℬ.str.M, hoSat ℬ (hcons ℬ (σ := .zero) x (hcons ℬ f γ)) φ :=
        fun f => (hoSat_ex ℬ _ _ _).mp (hall f)
      have hforPlot : ∀ (g : ℬ.str.M → PCar ℬ ty1), PPlot ℬ ty1 g →
          ∃ c : ℬ.str.M → ℬ.str.M, InM1 ℬ c ∧
            ∀ p, c p = 0 ↔ hoSat ℬ (hcons ℬ (σ := .zero) (sndM ℬ p) (hcons ℬ (g (fstM ℬ p)) γ)) φ := fun g hg =>
        qf_char_inM1 ℬ hqf (fun p => (sndM ℬ p, (g (fstM ℬ p), γ))) fun v => by
          cases v with
          | vz => exact inM1_snd ℬ
          | vs v' => cases v' with
            | vz => exact pplot_precomp ℬ hg (inM1_fst ℬ)
            | vs w => exact pplot_const ℬ (γ.get w)
      have hmin : ∀ f : PCar ℬ ty1, ∃ x : ℬ.str.M,
          hoSat ℬ (hcons ℬ (σ := .zero) x (hcons ℬ f γ)) φ ∧ ∀ z < x, ¬ hoSat ℬ (hcons ℬ (σ := .zero) z (hcons ℬ f γ)) φ := by
        intro f
        obtain ⟨c, hc, ec⟩ := hforPlot (fun _ => f) (pplot_const ℬ f)
        have hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M => c (pairM ℬ 0 (a 0)) = 0) :=
          ap_m1 ℬ (inM1_comp ℬ hc (inM1_pair ℬ (inM1_const ℬ 0) (inM1_id ℬ))) (.var 0) .zero
        obtain ⟨x, hx, hlt⟩ := aca_least ℬ.isACA (P := _) hP
          (let ⟨w, hw⟩ := hall f; ⟨w, (ec (pairM ℬ 0 w)).mpr (by simpa [sndM_pair] using hw)⟩)
        exact ⟨x, by simpa [sndM_pair] using (ec (pairM ℬ 0 x)).mp hx,
          fun z hz hsat => hlt z hz ((ec (pairM ℬ 0 z)).mpr (by simpa [sndM_pair] using hsat))⟩
      let Φ : PCar ℬ ty2 := ⟨fun f => Classical.choose (hmin f), fun g hg => by
        obtain ⟨c, hc, ec⟩ := hforPlot g hg
        refine inM1_of_ap ℬ ?_
        have hpair0 : ∀ {n} (s t : L2Term n),
            ArithPred ℬ.str (fun a : Fin n → ℬ.str.M =>
              c (pairM ℬ (l2Eval ℬ.str a s) (l2Eval ℬ.str a t)) = 0) := fun s t =>
          ap_let ℬ (ap_pair_fn ℬ s t)
            (ap_m1 ℬ hc (.var 0) .zero)
        rcases ap_and (hpair0 (n := 2) (.var 0) (.var 1))
          (ap_all (ap_imp (ap_lt (.var 0) (.var 2)) (ap_not (hpair0 (n := 3) (.var 1) (.var 0)))))
          with ⟨k, θ, hθ, A, e⟩
        refine ⟨k, θ, hθ, A, fun a => (?_ : Classical.choose (hmin (g (a 0))) = a 1 ↔ _).trans (e a)⟩
        have hsp := Classical.choose_spec (hmin (g (a 0)))
        have eci : ∀ y, c (pairM ℬ (a 0) y) = 0 ↔ hoSat ℬ (hcons ℬ (σ := .zero) y (hcons ℬ (g (a 0)) γ)) φ := fun y => by
          simpa [fstM_pair, sndM_pair] using ec (pairM ℬ (a 0) y)
        show Classical.choose (hmin (g (a 0))) = a 1 ↔
          c (pairM ℬ (a 0) (a 1)) = 0 ∧ ∀ z < a 1, ¬ c (pairM ℬ (a 0) z) = 0
        simp only [eci]
        refine ⟨fun heq => heq ▸ hsp, fun ⟨hy, hlt⟩ => ?_⟩
        rcases lt_trichotomy (Classical.choose (hmin (g (a 0)))) (a 1) with hl | he | hg
        · exact False.elim (hlt _ hl hsp.1)
        · exact he
        · exact False.elim (hsp.2 _ hg hy)⟩
      rw [hoSat_ex]; refine ⟨Φ, fun f => ?_⟩
      exact (hoSat_subst ℬ ac10Sub (hcons ℬ (σ := .zero) (Φ.1 f) (hcons ℬ f γ)) (hcons ℬ f (hcons ℬ Φ γ))
        (fun {σ} v => by
          cases v with
          | vz => rfl
          | vs v' => cases v' with
            | vz => rfl
            | vs _ => cases σ with
              | zero => rfl
              | arrow a b => cases a <;> cases b <;> rfl) φ).mpr
        (Classical.choose_spec (hmin f)).1

/-- Soundness of Kleene's quantifier `(∃^2)` in the plot type structure. -/
private lemma plot_models_exists2 : hoSat ℬ PUnit.unit exists2Ax := by
  classical
  let E : PCar ℬ ty2 := ⟨fun f => if ∃ n : ℬ.str.M, f.1 n = 0 then 0 else 1, fun g hg => by
    have hu : InM1 ℬ (fun p => (g (fstM ℬ p)).1 (sndM ℬ p)) := pplot_ty1_uncurry ℬ hg
    have hS : {i : ℬ.str.M | ¬ ∃ n : ℬ.str.M, (g i).1 n = 0} ∈ ℬ.str.sets := by
      refine sets_of_ap ℬ.isACA (ap_not (ap_ex (P := fun a : Fin 2 → ℬ.str.M => (g (a 1)).1 (a 0) = 0) ?_))
      have h0 := ap_let ℬ (g := fun a : Fin 2 → ℬ.str.M => pairM ℬ (a 1) (a 0))
        (ap_pair_fn ℬ (.var 1) (.var 0)) (ap_m1 ℬ hu (.var 0) .zero)
      rcases h0 with ⟨k, θ, hθ, A, e⟩
      refine ⟨k, θ, hθ, A, fun a => (?_ : (g (a 1)).1 (a 0) = 0 ↔ _).trans (e a)⟩
      change (g (a 1)).1 (a 0) = 0 ↔
        (g (fstM ℬ (pairM ℬ (a 1) (a 0)))).1 (sndM ℬ (pairM ℬ (a 1) (a 0))) = 0
      rw [fstM_pair, sndM_pair]
    have hc := inM1_char ℬ hS
    convert hc using 1; funext i
    by_cases h : ∃ n, (g i).1 n = 0 <;> simp [h]⟩
  rw [exists2Ax, hoSat_ex]; refine ⟨E, fun f => ?_⟩
  rw [hoSat_iff, hoSat_ex]
  change (if ∃ n, f.1 n = 0 then (0 : ℬ.str.M) else 1) = 0 ↔ ∃ n, f.1 n = 0
  by_cases h : ∃ n, f.1 n = 0
  · simp [h]
  · simp [h, ne_of_gt (b_zero_lt_one ℬ)]

/-! #### Universal sliced chain and the plot injection `Y : PCar ty1 ↪ M` -/

/-- Merge two sliced families `u, v ∈ InM1` along even and odd indices. -/
private noncomputable def mergeSlices (u v : ℬ.str.M → ℬ.str.M) (p : ℬ.str.M) : ℬ.str.M :=
  let a := fstM ℬ p
  let n := sndM ℬ p
  let q := Classical.choose (b_div_mod ℬ a (1 + 1) (b_two_pos ℬ))
  let r := Classical.choose (Classical.choose_spec (b_div_mod ℬ a (1 + 1) (b_two_pos ℬ)))
  if r = 0 then u (pairM ℬ q n) else v (pairM ℬ q n)

private lemma mergeSlices_even (u v : ℬ.str.M → ℬ.str.M) (e n : ℬ.str.M) :
    mergeSlices ℬ u v (pairM ℬ ((1 + 1) * e) n) = u (pairM ℬ e n) := by
  dsimp only [mergeSlices]; simp only [fstM_pair, sndM_pair]
  have hsp := Classical.choose_spec (Classical.choose_spec
    (b_div_mod ℬ ((1 + 1) * e) (1 + 1) (b_two_pos ℬ)))
  obtain ⟨hq, hr⟩ := b_div_mod_unique ℬ (hsp.1.symm.trans (add_zero _).symm) hsp.2 (b_two_pos ℬ)
  rw [if_pos hr, hq]

private lemma mergeSlices_odd (u v : ℬ.str.M → ℬ.str.M) (e n : ℬ.str.M) :
    mergeSlices ℬ u v (pairM ℬ ((1 + 1) * e + 1) n) = v (pairM ℬ e n) := by
  dsimp only [mergeSlices]; simp only [fstM_pair, sndM_pair]
  have hsp := Classical.choose_spec (Classical.choose_spec
    (b_div_mod ℬ ((1 + 1) * e + 1) (1 + 1) (b_two_pos ℬ)))
  have h12 : (1 : ℬ.str.M) < 1 + 1 := (b_lt_iff_add ℬ 1 _).mpr ⟨0, by rw [add_zero]⟩
  obtain ⟨hq, hr⟩ := b_div_mod_unique ℬ hsp.1.symm hsp.2 h12
  rw [if_neg (hr.symm ▸ ne_of_gt (b_zero_lt_one ℬ)), hq]

private lemma inM1_mergeSlices {u v : ℬ.str.M → ℬ.str.M} (hu : InM1 ℬ u) (hv : InM1 ℬ v) :
    InM1 ℬ (mergeSlices ℬ u v) := by
  refine inM1_of_ap ℬ ?_
  have hp : ∀ (f : ℬ.str.M → ℬ.str.M), InM1 ℬ f →
      ArithPred ℬ.str (fun a : Fin 5 → ℬ.str.M => f (pairM ℬ (a 0) (a 1)) = a 4) := fun f hf =>
    ap_let ℬ (g := fun b : Fin 5 → ℬ.str.M => pairM ℬ (b 0) (b 1)) (ap_pair_fn ℬ (.var 0) (.var 1))
      (ap_m1 ℬ hf (.var 0) (.var 5))
  let two : L2Term 5 := .add .one .one
  have h0 := ap_ex (ap_ex (ap_and
    (ap_subst (Fin.cases (.var 1) (Fin.cases (.var 0) fun _ => .var 2)) (ap_isPair ℬ))
    (ap_ex (ap_or
      (ap_and (ap_eq (.var 2) (.mul two (.var 0))) (hp u hu))
      (ap_and (ap_eq (.var 2) (.add (.mul two (.var 0)) .one)) (hp v hv))))))
  rcases h0 with ⟨k, θ, hθ, A, e⟩
  refine ⟨k, θ, hθ, A, fun a => (?_ : mergeSlices ℬ u v (a 0) = a 1 ↔ _).trans (e a)⟩
  have hpr := (pair_fst_snd ℬ (a 0)).symm
  obtain ⟨q, r, hqr, hr2⟩ := b_div_mod ℬ (fstM ℬ (a 0)) (1 + 1) (b_two_pos ℬ)
  have hr01 : r = 0 ∨ r = 1 := by
    rcases b_cases ℬ r with rfl | ⟨w, rfl⟩
    · exact Or.inl rfl
    · right
      have hw0 : w ≤ 0 := by
        have := (b_lt_succ_iff ℬ (w + 1) 1).mp hr2
        rcases (b_le_iff_add ℬ (w + 1) 1).mp this with ⟨z, hz⟩
        have e1 : 1 + 0 = 1 + (w + z) := by
          conv_lhs => rw [add_zero, hz]
          ac_rfl
        rcases b_cases ℬ w with rfl | ⟨t, rfl⟩
        · exact le_rfl
        · exfalso; have := (b_add_cancel ℬ e1).symm
          rw [add_assoc t 1 z, add_comm 1 z, ← add_assoc] at this
          exact b_succ_ne_zero ℬ _ this
      rcases lt_or_eq_of_le hw0 with hlt | rfl
      · exact False.elim (aca_not_lt_zero ℬ.isACA w hlt)
      · exact zero_add 1
  constructor
  · intro hm
    refine ⟨fstM ℬ (a 0), sndM ℬ (a 0), fst_snd_spec ℬ (a 0), q, ?_⟩
    rcases hr01 with rfl | rfl
    · rw [add_zero] at hqr
      exact Or.inl ⟨hqr, by rw [hpr, hqr, mergeSlices_even] at hm; exact hm⟩
    · exact Or.inr ⟨hqr, by rw [hpr, hqr, mergeSlices_odd] at hm; exact hm⟩
  · rintro ⟨x, y, hxy, q', ⟨hqe, hu'⟩ | ⟨hqo, hv'⟩⟩
    · change x = (1 + 1) * q' at hqe; change u (pairM ℬ q' y) = a 1 at hu'
      rcases isPairM_inj ℬ (fst_snd_spec ℬ (a 0)) hxy with ⟨hx, hy⟩
      change fstM ℬ (a 0) = x at hx; change sndM ℬ (a 0) = y at hy
      rw [hpr, hx, hy, hqe, mergeSlices_even]; exact hu'
    · change x = (1 + 1) * q' + 1 at hqo; change v (pairM ℬ q' y) = a 1 at hv'
      rcases isPairM_inj ℬ (fst_snd_spec ℬ (a 0)) hxy with ⟨hx, hy⟩
      change fstM ℬ (a 0) = x at hx; change sndM ℬ (a 0) = y at hy
      rw [hpr, hx, hy, hqo, mergeSlices_odd]; exact hv'

/-- Existence of an injective functional `Y : PCar ℬ ty1 → ℬ.str.M` inside `PCar ℬ ty2`! -/
private lemma exists_plot_injection :
    ∃ Y : PCar ℬ ty2, ∀ f g : PCar ℬ ty1, Y.1 f = Y.1 g → f = g := by
  have : Countable {f : ℬ.str.M → ℬ.str.M // InM1 ℬ f} := countable_M1 ℬ
  have : Nonempty {f : ℬ.str.M → ℬ.str.M // InM1 ℬ f} := ⟨⟨id, inM1_id ℬ⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {f : ℬ.str.M → ℬ.str.M // InM1 ℬ f}
  let W : ℕ → {f : ℬ.str.M → ℬ.str.M // InM1 ℬ f} :=
    Nat.rec (enum 0) (fun k acc => ⟨mergeSlices ℬ acc.1 (enum (k + 1)).1,
      inM1_mergeSlices ℬ acc.2 (enum (k + 1)).2⟩)
  have hcover : ∀ (k : ℕ) (i : ℬ.str.M),
      ∃ e : ℬ.str.M, ∀ n, (W k).1 (pairM ℬ e n) = (enum k).1 (pairM ℬ i n) := by
    intro k i; cases k with
    | zero => exact ⟨i, fun _ => rfl⟩
    | succ k => exact ⟨(1 + 1) * i + 1, fun n => mergeSlices_odd ℬ _ _ i n⟩
  let hasSlice (k : ℕ) (f : ℬ.str.M → ℬ.str.M) : Prop :=
    ∃ e : ℬ.str.M, ∀ n, (W k).1 (pairM ℬ e n) = f n
  have hhas_exists : ∀ f : PCar ℬ ty1, ∃ k : ℕ, hasSlice k f.1 := by
    intro f
    have hv : InM1 ℬ (fun p => f.1 (sndM ℬ p)) := inM1_comp ℬ (pcar_ty1_inM1 ℬ f) (inM1_snd ℬ)
    obtain ⟨k, hk⟩ := henum ⟨_, hv⟩
    obtain ⟨e, he⟩ := hcover k 0
    exact ⟨k, e, fun n => (he n).trans (by
      have := congrFun (congrArg Subtype.val hk) (pairM ℬ 0 n)
      simpa [sndM_pair] using this)⟩
  classical
  let kOf (f : PCar ℬ ty1) : ℕ := Nat.find (hhas_exists f)
  have he_min : ∀ f : PCar ℬ ty1, ∃ e : ℬ.str.M,
      (∀ n, (W (kOf f)).1 (pairM ℬ e n) = f.1 n) ∧
      ∀ e' < e, ¬ ∀ n, (W (kOf f)).1 (pairM ℬ e' n) = f.1 n := by
    intro f
    have hP : ArithPred ℬ.str (fun a : Fin 1 → ℬ.str.M =>
        ∀ n, (W (kOf f)).1 (pairM ℬ (a 0) n) = f.1 n) :=
      ap_all (ap_let ℬ (g := fun b : Fin 2 → ℬ.str.M => pairM ℬ (b 1) (b 0))
        (ap_pair_fn ℬ (.var 1) (.var 0))
        (ap_let ℬ (g := fun b : Fin 3 → ℬ.str.M => f.1 (b 1))
          (ap_m1_fn ℬ (pcar_ty1_inM1 ℬ f) (.var 1))
          (ap_m1 ℬ (W (kOf f)).2 (.var 1) (.var 0))))
    exact aca_least ℬ.isACA (P := fun e => ∀ n, (W (kOf f)).1 (pairM ℬ e n) = f.1 n)
      hP (Nat.find_spec (hhas_exists f))
  let eOf (f : PCar ℬ ty1) : ℬ.str.M := Classical.choose (he_min f)
  let yFn (f : PCar ℬ ty1) : ℬ.str.M := pairM ℬ (kOf f : ℬ.str.M) (eOf f)
  have hy_inj : ∀ f g : PCar ℬ ty1, yFn f = yFn g → f = g := by
    intro f g heq
    obtain ⟨hk, he⟩ := pairM_inj ℬ heq
    have hkeq : kOf f = kOf g := b_natCast_inj ℬ hk
    have hf := (Classical.choose_spec (he_min f)).1
    have hg := (Classical.choose_spec (he_min g)).1
    refine Subtype.ext (funext fun n => ?_)
    have h1 : (W (kOf f)).1 (pairM ℬ (eOf f) n) = (W (kOf g)).1 (pairM ℬ (eOf g) n) := by
      have : ∀ k₁ k₂ e₁ e₂, k₁ = k₂ → e₁ = e₂ →
          (W k₁).1 (pairM ℬ e₁ n) = (W k₂).1 (pairM ℬ e₂ n) := by rintro _ _ _ _ rfl rfl; rfl
      exact this _ _ _ _ hkeq he
    exact (hf n).symm.trans (h1.trans (hg n))
  have hy_plot : ∀ g : ℬ.str.M → PCar ℬ ty1, PPlot ℬ ty1 g → InM1 ℬ (fun i => yFn (g i)) := by
    intro g hg
    let u (p : ℬ.str.M) : ℬ.str.M := (g (fstM ℬ p)).1 (sndM ℬ p)
    have hu : InM1 ℬ u := pplot_ty1_uncurry ℬ hg
    obtain ⟨K, hK⟩ := henum ⟨u, hu⟩
    have hk_le : ∀ i : ℬ.str.M, kOf (g i) < K + 1 := fun i =>
      Nat.lt_succ_of_le (Nat.find_min' (hhas_exists (g i)) (by
        obtain ⟨e, he⟩ := hcover K i
        exact ⟨e, fun n => (he n).trans (by
          have := congrFun (congrArg Subtype.val hK) (pairM ℬ i n)
          simpa [u, fstM_pair, sndM_pair] using this)⟩))
    -- Show `eqSlice d : (i, e) ↦ ∀ n, W_d(pair e n) = u(pair i n)` is `ArithPred` for every `d`!
    have apSlice : ∀ (d : ℕ) {r : ℕ} (ti te : L2Term r),
        ArithPred ℬ.str (fun a : Fin r → ℬ.str.M =>
          ∀ n, (W d).1 (pairM ℬ (l2Eval ℬ.str a te) n) =
            u (pairM ℬ (l2Eval ℬ.str a ti) n)) := fun d {r} ti te => by
      let te1 : L2Term (r + 1) := te.rename Fin.succ
      let ti2 : L2Term (r + 2) := ti.rename (fun j => j.succ.succ)
      have h0 := ap_all
        (ap_let ℬ (g := fun b : Fin (r + 1) → ℬ.str.M => pairM ℬ (l2Eval ℬ.str b te1) (b 0))
          (ap_pair_fn ℬ te1 (.var 0))
          (ap_let ℬ (g := fun b : Fin (r + 2) → ℬ.str.M => pairM ℬ (l2Eval ℬ.str b ti2) (b 1))
            (ap_pair_fn ℬ ti2 (.var 1))
            (ap_let ℬ (g := fun b : Fin (r + 3) → ℬ.str.M => u (b 0))
              (ap_m1_fn ℬ hu (.var 0))
              (ap_m1 ℬ (W d).2 (.var 2) (.var 0)))))
      rcases h0 with ⟨k, θ, hθ, A, e⟩
      refine ⟨k, θ, hθ, A, fun a => (?_ : _ ↔ _).trans (e a)⟩
      refine forall_congr' fun n => ?_
      have ete : l2Eval ℬ.str (Fin.cases n a) te1 = l2Eval ℬ.str a te := by
        dsimp only [te1]; rw [l2Eval_rename]; rfl
      have eti : ∀ x, l2Eval ℬ.str (Fin.cases x (Fin.cases n a)) ti2 = l2Eval ℬ.str a ti :=
        fun _ => by dsimp only [ti2]; rw [l2Eval_rename]; rfl
      change (W d).1 (pairM ℬ (l2Eval ℬ.str a te) n) = u (pairM ℬ (l2Eval ℬ.str a ti) n) ↔
        (W d).1 (pairM ℬ (l2Eval ℬ.str (Fin.cases n a) te1) n) =
          u (pairM ℬ (l2Eval ℬ.str _ ti2) n)
      rw [ete, eti]
    have apCase : ∀ d : ℕ, ArithPred ℬ.str (fun a : Fin 2 → ℬ.str.M =>
        (∀ d' < d, ¬ ∃ e, ∀ n, (W d').1 (pairM ℬ e n) = (g (a 0)).1 n) ∧
        ∃ e, isPairM ℬ (d : ℬ.str.M) e (a 1) ∧
          (∀ n, (W d).1 (pairM ℬ e n) = (g (a 0)).1 n) ∧
          ∀ e' < e, ¬ ∀ n, (W d).1 (pairM ℬ e' n) = (g (a 0)).1 n) := fun d => by
      have eu : ∀ i n, u (pairM ℬ i n) = (g i).1 n := fun i n => by
        simp [u, fstM_pair, sndM_pair]
      have h1 : ArithPred ℬ.str (fun a : Fin 2 → ℬ.str.M =>
          ∀ d' < d, ¬ ∃ e, ∀ n, (W d').1 (pairM ℬ e n) = u (pairM ℬ (a 0) n)) :=
        ap_finAnd d fun d' _ => ap_not (ap_ex (apSlice d' (.var 1) (.var 0)))
      have h2 : ArithPred ℬ.str (fun a : Fin 2 → ℬ.str.M =>
          ∃ e, isPairM ℬ (d : ℬ.str.M) e (a 1) ∧
            (∀ n, (W d).1 (pairM ℬ e n) = u (pairM ℬ (a 0) n)) ∧
            ∀ e' < e, ¬ ∀ n, (W d).1 (pairM ℬ e' n) = u (pairM ℬ (a 0) n)) :=
        ap_ex (ap_and
          (ap_const (d : ℬ.str.M)
            (ap_subst (Fin.cases (.var 0) (Fin.cases (.var 1) fun _ => .var 3)) (ap_isPair ℬ))
            ℬ.isACA)
          (ap_and (apSlice d (.var 1) (.var 0))
            (ap_all (ap_imp (ap_lt (.var 0) (.var 1)) (ap_not (apSlice d (.var 2) (.var 0)))))))
      rcases ap_and h1 h2 with ⟨k, θ, hθ, A, e⟩
      exact ⟨k, θ, hθ, A, fun a => (by simp only [eu] : _ ↔ _).trans (e a)⟩
    refine inM1_of_ap ℬ ?_
    rcases ap_finOr (K + 1) (fun d _ => apCase d) with ⟨k, θ, hθ, A, e⟩
    refine ⟨k, θ, hθ, A, fun a => (?_ : yFn (g (a 0)) = a 1 ↔ _).trans (e a)⟩
    constructor
    · intro hy
      refine ⟨kOf (g (a 0)), hk_le (a 0),
        fun d' hd' => Nat.find_min (hhas_exists (g (a 0))) hd',
        eOf (g (a 0)), hy ▸ pairM_spec ℬ _ _, Classical.choose_spec (he_min (g (a 0)))⟩
    · rintro ⟨d, _, hmin_d, e₀, hpr, he₀, hmin_e⟩
      have hd : kOf (g (a 0)) = d := by
        refine le_antisymm (Nat.find_min' _ ⟨e₀, he₀⟩) ?_
        by_contra hlt
        exact hmin_d _ (lt_of_not_ge hlt) (Nat.find_spec (hhas_exists (g (a 0))))
      subst hd
      have hsp := Classical.choose_spec (he_min (g (a 0)))
      have hee : eOf (g (a 0)) = e₀ := by
        rcases lt_trichotomy (eOf (g (a 0))) e₀ with hl | heq | hg
        · exact False.elim (hmin_e _ hl hsp.1)
        · exact heq
        · exact False.elim (hsp.2 _ hg he₀)
      rw [← hee] at hpr
      exact (pairM_iff ℬ).mpr hpr
  exact ⟨⟨yFn, hy_plot⟩, hy_inj⟩

/-! #### Dedekind cuts of Cauchy reals in `ℬ` and satisfaction of `¬NIN` -/

private def ratDistLeM (x : ℬ.str.M → ℬ.str.M) (n : ℬ.str.M)
    (y : ℬ.str.M → ℬ.str.M) (m : ℬ.str.M) (num : ℕ) (k : ℬ.str.M) : Prop :=
  let three : ℬ.str.M := 1 + 1 + 1
  let a1 := x (three * n); let b1 := x (three * n + 1); let c1 := x (three * n + (1 + 1)) + 1
  let a2 := y (three * m); let b2 := y (three * m + 1); let c2 := y (three * m + (1 + 1)) + 1
  let lhs := a1 * c2 + b2 * c1
  let rhs := b1 * c2 + a2 * c1
  let p := exp2M ℬ k
  let err := (num : ℬ.str.M) * (c1 * c2)
  p * lhs ≤ p * rhs + err ∧ p * rhs ≤ p * lhs + err

private def isRealM (x : ℬ.str.M → ℬ.str.M) : Prop :=
  ∀ n i : ℬ.str.M, ratDistLeM ℬ x n x (n + i) 1 n

private def realEqM (x y : ℬ.str.M → ℬ.str.M) : Prop :=
  ∀ n : ℬ.str.M, ratDistLeM ℬ x n y n 2 n

/-- Strict rational lower cut `(a - b) / (d + 1) + 2^{-n} < q_x(n)` for some `n`. -/
private def ratLtRealM (a b d : ℬ.str.M) (x : ℬ.str.M → ℬ.str.M) : Prop :=
  let three : ℬ.str.M := 1 + 1 + 1
  let D := d + 1
  ∃ n : ℬ.str.M,
    let an := x (three * n); let bn := x (three * n + 1); let cn := x (three * n + (1 + 1)) + 1
    exp2M ℬ n * (a * cn + bn * D) + D * cn < exp2M ℬ n * (b * cn + an * D)

private lemma c_pos (x : ℬ.str.M → ℬ.str.M) (n : ℬ.str.M) :
    0 < x ((1 + 1 + 1) * n + (1 + 1)) + 1 :=
  (b_lt_iff_add ℬ 0 _).mpr ⟨_, by rw [zero_add]⟩

private lemma ratLtRealM_of_realEq {x y : ℬ.str.M → ℬ.str.M}
    (hx : isRealM ℬ x) (hxy : realEqM ℬ x y) {a b d : ℬ.str.M}
    (h : ratLtRealM ℬ a b d x) : ratLtRealM ℬ a b d y := by
  let three : ℬ.str.M := 1 + 1 + 1
  let D := d + 1
  have hD : 0 < D := (b_lt_iff_add ℬ 0 _).mpr ⟨d, by rw [zero_add]⟩
  rcases h with ⟨n, hn⟩
  set an := x (three * n); set bn := x (three * n + 1); set cn := x (three * n + (1 + 1)) + 1
  have hcn : 0 < cn := c_pos ℬ x n
  -- Gap `exp2M n * (a*cn + bn*D) + D*cn + 1 ≤ exp2M n * (b*cn + an*D)`.
  have hgap : exp2M ℬ n * (a * cn + bn * D) + D * cn + 1 ≤ exp2M ℬ n * (b * cn + an * D) :=
    (b_succ_le_iff ℬ _ _).mpr hn
  -- Choose `i := 4 * D * cn`, `m := n + i`, so `4 * D * cn < exp2M i` and `exp2M m = exp2M n * exp2M i`.
  let four : ℬ.str.M := (1 + 1) + (1 + 1)
  let i := four * (D * cn)
  let m := n + i
  have hi : four * (D * cn) < exp2M ℬ i := lt_exp2M ℬ i
  set am := x (three * m); set bm := x (three * m + 1); set cm := x (three * m + (1 + 1)) + 1
  set gm := y (three * m); set fm := y (three * m + 1); set em := y (three * m + (1 + 1)) + 1
  have hcm : 0 < cm := c_pos ℬ x m
  have hem : 0 < em := c_pos ℬ y m
  have hpn : 0 < exp2M ℬ n := exp2M_pos ℬ n
  have hpi : 0 < exp2M ℬ i := exp2M_pos ℬ i
  have hpm : exp2M ℬ m = exp2M ℬ n * exp2M ℬ i := exp2M_add ℬ n i
  -- From `hgap` * `exp2M i` and `4 * D * cn < exp2M i`:
  -- `exp2M m * (a*cn + bn*D) + exp2M i * (D*cn) + 4*D*cn < exp2M m * (b*cn + an*D)`.
  have h1 : exp2M ℬ m * (a * cn + bn * D) + exp2M ℬ i * (D * cn) + four * (D * cn) <
      exp2M ℬ m * (b * cn + an * D) := by
    have hm1 := b_mul_le_mul_left ℬ hgap (exp2M ℬ i)
    have hlt1 : exp2M ℬ i * (exp2M ℬ n * (a * cn + bn * D)) + exp2M ℬ i * (D * cn) +
        four * (D * cn) < exp2M ℬ i * (exp2M ℬ n * (a * cn + bn * D) + D * cn + 1) := by
      simp only [mul_add, mul_one]
      exact b_add_lt_add_left ℬ hi _
    refine lt_of_lt_of_le (by
      simpa only [hpm, mul_comm (exp2M ℬ n) (exp2M ℬ i), mul_assoc] using hlt1)
      (by simpa only [hpm, mul_comm (exp2M ℬ n) (exp2M ℬ i), mul_assoc] using hm1)
  -- From `hx n i`: `exp2M n * (an*cm + bm*cn) ≤ exp2M n * (bn*cm + am*cn) + cn*cm`.
  have h2 : exp2M ℬ m * (an * cm + bm * cn) ≤
      exp2M ℬ m * (bn * cm + am * cn) + exp2M ℬ i * (cn * cm) := by
    have := b_mul_le_mul_left ℬ (hx n i).1 (exp2M ℬ i)
    have e1 : ((1 : ℕ) : ℬ.str.M) = 1 := Nat.cast_one
    change exp2M ℬ i * (exp2M ℬ n * (an * cm + bm * cn)) ≤
      exp2M ℬ i * (exp2M ℬ n * (bn * cm + am * cn) + (1 : ℕ) * (cn * cm)) at this
    rw [e1, one_mul, mul_add (exp2M ℬ i)] at this
    have el : exp2M ℬ i * (exp2M ℬ n * (an * cm + bm * cn)) =
        exp2M ℬ m * (an * cm + bm * cn) := by rw [← mul_assoc, mul_comm (exp2M ℬ i), ← hpm]
    have er : exp2M ℬ i * (exp2M ℬ n * (bn * cm + am * cn)) =
        exp2M ℬ m * (bn * cm + am * cn) := by rw [← mul_assoc, mul_comm (exp2M ℬ i), ← hpm]
    rwa [el, er] at this
  -- From `hxy m`: `exp2M m * (am*em + fm*cm) ≤ exp2M m * (bm*em + gm*cm) + 2*cm*em`.
  have h3 : exp2M ℬ m * (am * em + fm * cm) ≤
      exp2M ℬ m * (bm * em + gm * cm) + (1 + 1) * (cm * em) := by
    have := (hxy m).1
    have e2 : ((2 : ℕ) : ℬ.str.M) = 1 + 1 := by change ((0 : ℬ.str.M) + 1) + 1 = 1 + 1; rw [zero_add]
    simpa only [e2] using this
  -- Show `m` witnesses `ratLtRealM a b d y`: multiply everything by `cn * cm > 0` and cancel!
  refine ⟨m, ?_⟩
  change exp2M ℬ m * (a * em + fm * D) + D * em < exp2M ℬ m * (b * em + gm * D)
  by_contra hnot
  have hge : exp2M ℬ m * (b * em + gm * D) ≤ exp2M ℬ m * (a * em + fm * D) + D * em :=
    le_of_not_gt hnot
  -- Scale: `h1` by `cm * em`, `h2` by `D * em`, `h3` by `D * cn`, `hge` by `cn * cm`!
  have s1 := b_mul_lt_mul_left ℬ (b_mul_pos ℬ hcm hem) h1
  have s2 := b_mul_le_mul_left ℬ h2 (D * em)
  have s3 := b_mul_le_mul_left ℬ h3 (D * cn)
  have s4 := b_mul_le_mul_left ℬ hge (cn * cm)
  -- Sum `s1 + s2 + s3 + s4`: LHS is strictly less than RHS, yet after cancelling common terms
  -- `LHS = K + four * (D * cn * cm * em)` and `RHS = K + (1 + 1 + 1) * (D * cn * cm * em)`!
  have hsum :
      (cm * em) * (exp2M ℬ m * (a * cn + bn * D) + exp2M ℬ i * (D * cn) + four * (D * cn)) +
      ((D * em) * (exp2M ℬ m * (an * cm + bm * cn)) +
       ((D * cn) * (exp2M ℬ m * (am * em + fm * cm)) +
        (cn * cm) * (exp2M ℬ m * (b * em + gm * D)))) <
      (cm * em) * (exp2M ℬ m * (b * cn + an * D)) +
      ((D * em) * (exp2M ℬ m * (bn * cm + am * cn) + exp2M ℬ i * (cn * cm)) +
       ((D * cn) * (exp2M ℬ m * (bm * em + gm * cm) + (1 + 1) * (cm * em)) +
        (cn * cm) * (exp2M ℬ m * (a * em + fm * D) + D * em))) := by
    have hrest := b_add_le_add ℬ s2 (b_add_le_add ℬ s3 s4)
    rcases (b_lt_iff_add ℬ _ _).mp s1 with ⟨u, hu⟩
    rcases (b_le_iff_add ℬ _ _).mp hrest with ⟨v, hv⟩
    exact lt_of_lt_of_le (b_add_lt_add_right ℬ s1 _) (b_add_le_add ℬ le_rfl hrest)
  -- Cancel all shared terms by showing `RHS + D*cn*cm*em = LHS`!
  let P := exp2M ℬ m
  let Pi := exp2M ℬ i
  let W := D * (cn * (cm * em))
  have hcontra :
      (cm * em) * (P * (b * cn + an * D)) +
      ((D * em) * (P * (bn * cm + am * cn) + Pi * (cn * cm)) +
       ((D * cn) * (P * (bm * em + gm * cm) + (1 + 1) * (cm * em)) +
        (cn * cm) * (P * (a * em + fm * D) + D * em))) + W =
      (cm * em) * (P * (a * cn + bn * D) + Pi * (D * cn) + four * (D * cn)) +
      ((D * em) * (P * (an * cm + bm * cn)) +
       ((D * cn) * (P * (am * em + fm * cm)) +
        (cn * cm) * (P * (b * em + gm * D)))) := by
    dsimp only [four, W]
    have t1 : (cm * em) * (P * (a * cn)) = (cn * cm) * (P * (a * em)) := by ac_rfl
    have t2 : (cm * em) * (P * (bn * D)) = (D * em) * (P * (bn * cm)) := by ac_rfl
    have t3 : (cm * em) * (Pi * (D * cn)) = (D * em) * (Pi * (cn * cm)) := by ac_rfl
    have t4 : (D * em) * (P * (an * cm)) = (cm * em) * (P * (an * D)) := by ac_rfl
    have t5 : (D * em) * (P * (bm * cn)) = (D * cn) * (P * (bm * em)) := by ac_rfl
    have t6 : (D * cn) * (P * (am * em)) = (D * em) * (P * (am * cn)) := by ac_rfl
    have t7 : (D * cn) * (P * (fm * cm)) = (cn * cm) * (P * (fm * D)) := by ac_rfl
    have t8 : (cn * cm) * (P * (b * em)) = (cm * em) * (P * (b * cn)) := by ac_rfl
    have t9 : (cn * cm) * (P * (gm * D)) = (D * cn) * (P * (gm * cm)) := by ac_rfl
    have t10 : (D * cn) * (cm * em) = D * (cn * (cm * em)) := by ac_rfl
    have t11 : (cn * cm) * (D * em) = D * (cn * (cm * em)) := by ac_rfl
    have t12 : (cm * em) * (D * cn) = D * (cn * (cm * em)) := by ac_rfl
    simp only [mul_add, add_mul, one_mul, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
    ac_rfl
  exact not_le_of_gt hsum (hcontra ▸ b_le_add_right ℬ _ W)

private lemma realEqM_of_same_cut {x y : ℬ.str.M → ℬ.str.M}
    (hx : isRealM ℬ x) (hy : isRealM ℬ y)
    (hcut : ∀ a b d : ℬ.str.M, ratLtRealM ℬ a b d x ↔ ratLtRealM ℬ a b d y) :
    realEqM ℬ x y := by
  have half : ∀ {u v : ℬ.str.M → ℬ.str.M}, isRealM ℬ v →
      (∀ a b d, ratLtRealM ℬ a b d u → ratLtRealM ℬ a b d v) →
      ∀ n : ℬ.str.M,
        let t : ℬ.str.M := 1 + 1 + 1
        let an := u (t * n); let bn := u (t * n + 1); let cn := u (t * n + (1 + 1)) + 1
        let gn := v (t * n); let fn := v (t * n + 1); let en := v (t * n + (1 + 1)) + 1
        exp2M ℬ n * (an * en + fn * cn) ≤
          exp2M ℬ n * (bn * en + gn * cn) + (1 + 1) * (cn * en) := by
    intro u v hv huv n
    let t : ℬ.str.M := 1 + 1 + 1
    set an := u (t * n); set bn := u (t * n + 1); set cn := u (t * n + (1 + 1)) + 1
    set gn := v (t * n); set fn := v (t * n + 1); set en := v (t * n + (1 + 1)) + 1
    have hcn : 0 < cn := c_pos ℬ u n
    have hen : 0 < en := c_pos ℬ v n
    by_contra hnot
    have hgap : exp2M ℬ n * (bn * en + gn * cn) + (1 + 1) * (cn * en) + 1 ≤
        exp2M ℬ n * (an * en + fn * cn) := (b_succ_le_iff ℬ _ _).mpr (lt_of_not_ge hnot)
    let i := cn * en
    let m := n + i
    have hi : cn * en < exp2M ℬ i := lt_exp2M ℬ i
    have hpm : exp2M ℬ m = exp2M ℬ n * exp2M ℬ i := exp2M_add ℬ n i
    have hD0 : 0 < cn * exp2M ℬ m := b_mul_pos ℬ hcn (exp2M_pos ℬ m)
    rcases (b_lt_iff_add ℬ 0 (cn * exp2M ℬ m)).mp hD0 with ⟨d, hd⟩
    rw [zero_add] at hd
    let D := d + 1
    have hDeq : D = cn * exp2M ℬ m := hd.symm
    let a := an * exp2M ℬ m
    let b := bn * exp2M ℬ m + cn * exp2M ℬ i + cn
    -- Step 1: `ratLtRealM a b d u` (witnessed by `n`).
    have hltu : ratLtRealM ℬ a b d u := by
      refine ⟨n, ?_⟩
      change exp2M ℬ n * (a * cn + bn * D) + D * cn < exp2M ℬ n * (b * cn + an * D)
      have elhs : exp2M ℬ n * (b * cn + an * D) =
          exp2M ℬ n * (a * cn + bn * D) + D * cn + exp2M ℬ n * (cn * cn) := by
        dsimp only [a, b]; rw [hDeq, hpm]
        simp only [mul_add, add_mul]; ac_rfl
      rw [elhs]
      have hpos : 0 < exp2M ℬ n * (cn * cn) :=
        b_mul_pos ℬ (exp2M_pos ℬ n) (b_mul_pos ℬ hcn hcn)
      rcases (b_lt_iff_add ℬ 0 _).mp hpos with ⟨w, hw⟩
      exact (b_lt_iff_add ℬ _ _).mpr ⟨w, by rw [zero_add] at hw; rw [hw]; ac_rfl⟩
    -- Step 2: `ratLtRealM a b d v` yields `k` with `q + 2^{-k} < q_v(k)`.
    obtain ⟨k, hk⟩ := huv a b d hltu
    set gk := v (t * k); set fk := v (t * k + 1); set ek := v (t * k + (1 + 1)) + 1
    have hek : 0 < ek := c_pos ℬ v k
    -- Deduce `exp2M n * (a * en + fn * D) < exp2M n * (b * en + gn * D) + D * en`!
    have hqlt : exp2M ℬ n * (a * en + fn * D) < exp2M ℬ n * (b * en + gn * D) + D * en := by
      rcases le_total n k with hnk | hkn
      · rcases (b_le_iff_add ℬ n k).mp hnk with ⟨j, rfl⟩
        have hpk : exp2M ℬ (n + j) = exp2M ℬ n * exp2M ℬ j := exp2M_add ℬ n j
        -- From `hk`: `exp2M n * (a * ek + fk * D) < exp2M n * (b * ek + gk * D)`.
        have hk' : exp2M ℬ n * (a * ek + fk * D) < exp2M ℬ n * (b * ek + gk * D) := by
          have : exp2M ℬ j * (exp2M ℬ n * (a * ek + fk * D)) <
              exp2M ℬ j * (exp2M ℬ n * (b * ek + gk * D)) := by
            have e1 : exp2M ℬ j * (exp2M ℬ n * (a * ek + fk * D)) =
                exp2M ℬ (n + j) * (a * ek + fk * D) := by rw [hpk]; ac_rfl
            have e2 : exp2M ℬ j * (exp2M ℬ n * (b * ek + gk * D)) =
                exp2M ℬ (n + j) * (b * ek + gk * D) := by rw [hpk]; ac_rfl
            rw [e1, e2]
            exact lt_of_le_of_lt (b_le_add_right ℬ _ (D * ek)) hk
          by_contra hge
          exact not_le_of_gt this (b_mul_le_mul_left ℬ (le_of_not_gt hge) (exp2M ℬ j))
        have hv' : exp2M ℬ n * (gk * en + fn * ek) ≤
            exp2M ℬ n * (fk * en + gn * ek) + ek * en := by
          have h := (hv n j).2
          change exp2M ℬ n * (fn * ek + gk * en) ≤
            exp2M ℬ n * (gn * ek + fk * en) + (1 : ℕ) * (en * ek) at h
          have e1 : ((1 : ℕ) : ℬ.str.M) = 1 := Nat.cast_one
          rwa [e1, one_mul, add_comm (fn * ek), add_comm (gn * ek), mul_comm en ek] at h
        have s1 := b_mul_lt_mul_left ℬ hen hk'
        have s2 := b_mul_le_mul_left ℬ hv' D
        have hsum : en * (exp2M ℬ n * (a * ek + fk * D)) + D * (exp2M ℬ n * (gk * en + fn * ek)) <
            en * (exp2M ℬ n * (b * ek + gk * D)) +
              D * (exp2M ℬ n * (fk * en + gn * ek) + ek * en) := by
          exact lt_of_lt_of_le (b_add_lt_add_right ℬ s1 _) (b_add_le_add ℬ le_rfl s2)
        by_contra hge
        have s3 := b_mul_le_mul_left ℬ (le_of_not_gt hge) ek
        have eq1 :
            en * (exp2M ℬ n * (b * ek + gk * D)) +
              D * (exp2M ℬ n * (fk * en + gn * ek) + ek * en) +
              ek * (exp2M ℬ n * (b * en + gn * D) + D * en) =
            en * (exp2M ℬ n * (b * ek + gk * D)) +
              D * (exp2M ℬ n * (fk * en + gn * ek) + ek * en) +
              ek * (exp2M ℬ n * (b * en + gn * D) + D * en) := rfl
        let _ := eq1
        let K := en * (exp2M ℬ n * (fk * D)) + D * (exp2M ℬ n * (gk * en))
        have el : en * (exp2M ℬ n * (a * ek + fk * D)) + D * (exp2M ℬ n * (gk * en + fn * ek)) =
            K + ek * (exp2M ℬ n * (a * en + fn * D)) := by
          dsimp only [K]; simp only [mul_add]; ac_rfl
        have er : en * (exp2M ℬ n * (b * ek + gk * D)) +
              D * (exp2M ℬ n * (fk * en + gn * ek) + ek * en) =
            K + ek * (exp2M ℬ n * (b * en + gn * D) + D * en) := by
          dsimp only [K]; simp only [mul_add]; ac_rfl
        rw [el, er] at hsum
        exact not_le_of_gt hsum (b_add_le_add ℬ le_rfl s3)
      · rcases (b_le_iff_add ℬ k n).mp hkn with ⟨j, rfl⟩
        have hv' : exp2M ℬ k * (gk * en + fn * ek) ≤
            exp2M ℬ k * (fk * en + gn * ek) + ek * en := by
          have h := (hv k j).1
          change exp2M ℬ k * (gk * en + fn * ek) ≤
            exp2M ℬ k * (fk * en + gn * ek) + (1 : ℕ) * (ek * en) at h
          have e1 : ((1 : ℕ) : ℬ.str.M) = 1 := Nat.cast_one
          rwa [e1, one_mul] at h
        have s1 := b_mul_lt_mul_left ℬ hen hk
        have s2 := b_mul_le_mul_left ℬ hv' D
        have hsum :
            en * (exp2M ℬ k * (a * ek + fk * D) + D * ek) +
              D * (exp2M ℬ k * (gk * en + fn * ek)) <
            en * (exp2M ℬ k * (b * ek + gk * D)) +
              D * (exp2M ℬ k * (fk * en + gn * ek) + ek * en) := by
          exact lt_of_lt_of_le (b_add_lt_add_right ℬ s1 _) (b_add_le_add ℬ le_rfl s2)
        have hab : a * en + fn * D < b * en + gn * D := by
          by_contra hge
          have s3 := b_mul_le_mul_left ℬ (le_of_not_gt hge) (ek * exp2M ℬ k)
          let K := en * (exp2M ℬ k * (fk * D)) + D * (exp2M ℬ k * (gk * en)) + D * (ek * en)
          have el : en * (exp2M ℬ k * (a * ek + fk * D) + D * ek) +
                D * (exp2M ℬ k * (gk * en + fn * ek)) =
              K + (ek * exp2M ℬ k) * (a * en + fn * D) := by
            dsimp only [K]; simp only [mul_add]; ac_rfl
          have er : en * (exp2M ℬ k * (b * ek + gk * D)) +
                D * (exp2M ℬ k * (fk * en + gn * ek) + ek * en) =
              K + (ek * exp2M ℬ k) * (b * en + gn * D) := by
            dsimp only [K]; simp only [mul_add]; ac_rfl
          rw [el, er] at hsum
          exact not_le_of_gt hsum (b_add_le_add ℬ le_rfl s3)
        exact lt_of_lt_of_le (b_mul_lt_mul_left ℬ (exp2M_pos ℬ (k + j)) hab)
          (b_le_add_right ℬ _ _)
    -- Step 3: Expand `a, b, D` in `hqlt` and contradict `hgap` + `hi`!
    -- `hqlt` simplifies (cancelling `cn * exp2M n`) to
    -- `exp2M m * (an * en + fn * cn) < exp2M m * (bn * en + gn * cn) + 2 * exp2M i * cn * en + exp2M n * en`?
    -- Check: `a = an * P_m`, `b = bn * P_m + cn * P_i + cn`, `D = cn * P_m`:
    -- `P_n * (an * P_m * en + fn * cn * P_m) < P_n * (bn * P_m * en + cn * P_i * en + cn * en + gn * cn * P_m) + cn * P_m * en`
    -- Factor `P_n`: `P_m * (an * en + fn * cn) < P_m * (bn * en + gn * cn) + 2 * P_i * (cn * en) + cn * en`!
    -- Meanwhile `hgap * P_i`: `P_m * (bn * en + gn * cn) + 2 * P_i * (cn * en) + P_i ≤ P_m * (an * en + fn * cn)`!
    -- Since `cn * en < P_i`, CONTRADICTION!!
    have hqlt' : exp2M ℬ m * (an * en + fn * cn) <
        exp2M ℬ m * (bn * en + gn * cn) + (1 + 1) * (exp2M ℬ i * (cn * en)) + cn * en := by
      have hsc : exp2M ℬ n * (exp2M ℬ m * (an * en + fn * cn)) <
          exp2M ℬ n * (exp2M ℬ m * (bn * en + gn * cn) +
            (1 + 1) * (exp2M ℬ i * (cn * en)) + cn * en) := by
        convert hqlt using 1
        · dsimp only [a]; rw [hDeq]; simp only [mul_add]; ac_rfl
        · dsimp only [b]; rw [hDeq, hpm]; simp only [mul_add, add_mul, one_mul]; ac_rfl
      by_contra hge
      exact not_le_of_gt hsc (b_mul_le_mul_left ℬ (le_of_not_gt hge) (exp2M ℬ n))
    have hgap' : exp2M ℬ m * (bn * en + gn * cn) +
        (1 + 1) * (exp2M ℬ i * (cn * en)) + exp2M ℬ i ≤
        exp2M ℬ m * (an * en + fn * cn) := by
      have := b_mul_le_mul_left ℬ hgap (exp2M ℬ i)
      convert this using 1
      · rw [hpm]; simp only [mul_add, add_mul, mul_one, one_mul]; ac_rfl
      · rw [hpm]; ac_rfl
    have := lt_of_le_of_lt hgap' hqlt'
    exact not_le_of_gt this (b_add_le_add ℬ le_rfl (le_of_lt hi))
  intro n
  have e2 : ((2 : ℕ) : ℬ.str.M) = 1 + 1 := by change ((0 : ℬ.str.M) + 1) + 1 = 1 + 1; rw [zero_add]
  refine ⟨?_, ?_⟩
  · rw [e2]; exact half hy (fun a b d => (hcut a b d).mp) n
  · rw [e2]; have h := half hx (fun a b d => (hcut a b d).mpr) n
    let t : ℬ.str.M := 1 + 1 + 1
    change exp2M ℬ n * (y (t * n) * (x (t * n + (1 + 1)) + 1) +
        x (t * n + 1) * (y (t * n + (1 + 1)) + 1)) ≤
      exp2M ℬ n * (y (t * n + 1) * (x (t * n + (1 + 1)) + 1) +
        x (t * n) * (y (t * n + (1 + 1)) + 1)) +
      (1 + 1) * ((y (t * n + (1 + 1)) + 1) * (x (t * n + (1 + 1)) + 1)) at h
    rwa [add_comm (y (t * n) * (x (t * n + (1 + 1)) + 1)),
         add_comm (y (t * n + 1) * (x (t * n + (1 + 1)) + 1)),
         mul_comm (y (t * n + (1 + 1)) + 1)] at h

/-- Soundness of `¬NIN` in the plot type structure over any countable model `ℬ` of `ACA_0`! -/
private lemma plot_models_notNin : hoSat ℬ PUnit.unit notNinAx := by
  -- First check that `hoExp2` evaluates to `exp2M ℬ`, so `hoIsReal` / `hoRealEq` match `isRealM` / `realEqM`.
  have heval_nat : ∀ {Γ} (γ : HOEnv ℬ Γ) (k : ℕ), hoEval ℬ γ (hoNat k) = (k : ℬ.str.M) := by
    intro Γ γ k; induction k with
    | zero => exact Nat.cast_zero.symm
    | succ k ih => change hoEval ℬ γ (hoNat k) + 1 = _; rw [ih, Nat.cast_succ]
  have heval_exp2 : ∀ {Γ} (γ : HOEnv ℬ Γ) (t : HOTerm Γ .zero),
      hoEval ℬ γ (hoExp2 t) = exp2M ℬ (hoEval ℬ γ t) := fun γ t => rfl
  have hsat_dist : ∀ {Γ} (γ : HOEnv ℬ Γ) (x : HOTerm Γ ty1) (n : HOTerm Γ .zero)
      (y : HOTerm Γ ty1) (m : HOTerm Γ .zero) (num : ℕ) (k : HOTerm Γ .zero),
      hoSat ℬ γ (hoRatDistLe x n y m num k) ↔
        ratDistLeM ℬ (hoEval ℬ γ x).1 (hoEval ℬ γ n) (hoEval ℬ γ y).1 (hoEval ℬ γ m) num
          (hoEval ℬ γ k) := by
    intro Γ γ x n y m num k
    simp only [hoRatDistLe, hoSat_and, hoSat_le0]
    have e3 : hoEval ℬ γ (hoNat 3) = (1 : ℬ.str.M) + 1 + 1 := by
      change (((0 : ℬ.str.M) + 1) + 1) + 1 = _; rw [zero_add]
    have e1 : hoEval ℬ γ (hoNat 1) = (1 : ℬ.str.M) := zero_add 1
    have e2 : hoEval ℬ γ (hoNat 2) = (1 : ℬ.str.M) + 1 := by
      change ((0 : ℬ.str.M) + 1) + 1 = _; rw [zero_add]
    have en : hoEval ℬ γ (hoNat num) = (num : ℬ.str.M) := heval_nat γ num
    change _ ∧ _ ↔ _ ∧ _
    simp only [hoAdd, hoMul, hoSucc, hoEval, evalConst, mkArrow2, mkArrow, e3, e1, e2, en]
    rfl
  have hsat_real : ∀ {Γ} (γ : HOEnv ℬ Γ) (x : HOTerm Γ ty1),
      hoSat ℬ γ (hoIsReal x) ↔ isRealM ℬ (hoEval ℬ γ x).1 := fun γ x =>
    forall_congr' fun n => forall_congr' fun i =>
      (hsat_dist _ _ _ _ _ _ _).trans (by
        have ex : hoEval ℬ (hcons ℬ i (hcons ℬ n γ)) x.wk.wk = hoEval ℬ γ x := by
          rw [hoEval_wk, hoEval_wk]
        simp only [ex]; rfl)
  have hsat_eq : ∀ {Γ} (γ : HOEnv ℬ Γ) (x y : HOTerm Γ ty1),
      hoSat ℬ γ (hoRealEq x y) ↔ realEqM ℬ (hoEval ℬ γ x).1 (hoEval ℬ γ y).1 := fun γ x y =>
    forall_congr' fun n => (hsat_dist _ _ _ _ _ _ _).trans (by
      have ex : hoEval ℬ (hcons ℬ n γ) x.wk = hoEval ℬ γ x := hoEval_wk ℬ n γ x
      have ey : hoEval ℬ (hcons ℬ n γ) y.wk = hoEval ℬ γ y := hoEval_wk ℬ n γ y
      rw [ex, ey]; rfl)
  -- Construct the Dedekind-cut operator `cut : PCar ℬ ty1 → PCar ℬ ty1` preserving plots.
  classical
  let cutRaw (x : ℬ.str.M → ℬ.str.M) (p : ℬ.str.M) : ℬ.str.M :=
    if ratLtRealM ℬ (fstM ℬ p) (fstM ℬ (sndM ℬ p)) (sndM ℬ (sndM ℬ p)) x then 1 else 0
  have hcut_uncurry : ∀ g : ℬ.str.M → PCar ℬ ty1, PPlot ℬ ty1 g →
      InM1 ℬ (fun q => cutRaw (g (fstM ℬ q)).1 (sndM ℬ q)) := by
    intro g hg
    let u (q : ℬ.str.M) : ℬ.str.M := (g (fstM ℬ q)).1 (sndM ℬ q)
    have hu : InM1 ℬ u := pplot_ty1_uncurry ℬ hg
    have huAt : ∀ {r} (ti tk : L2Term r) {P : (Fin (r + 1) → ℬ.str.M) → Prop},
        ArithPred ℬ.str P →
        ArithPred ℬ.str (fun v : Fin r → ℬ.str.M =>
          P (Fin.cases (u (pairM ℬ (l2Eval ℬ.str v ti) (l2Eval ℬ.str v tk))) v)) :=
      fun {r} ti tk {_} hP =>
        ap_let ℬ (g := fun v : Fin r → ℬ.str.M => u (pairM ℬ (l2Eval ℬ.str v ti) (l2Eval ℬ.str v tk)))
          (ap_congr (ap_let ℬ
            (g := fun b : Fin (r + 1) → ℬ.str.M =>
              pairM ℬ (l2Eval ℬ.str b (ti.rename Fin.succ)) (l2Eval ℬ.str b (tk.rename Fin.succ)))
            (ap_pair_fn ℬ (ti.rename Fin.succ) (tk.rename Fin.succ))
            (ap_m1 ℬ hu (.var 0) (.var 1)))
            (fun b => by
              change u (pairM ℬ (l2Eval ℬ.str (fun j => b j.succ) ti)
                (l2Eval ℬ.str (fun j => b j.succ) tk)) = b 0 ↔
                u (pairM ℬ (l2Eval ℬ.str b (ti.rename Fin.succ))
                  (l2Eval ℬ.str b (tk.rename Fin.succ))) = b 0
              simp only [l2Eval_rename]; rfl)) hP
    let threeT : ∀ {r}, L2Term r := .add (.add .one .one) .one
    let twoT : ∀ {r}, L2Term r := .add .one .one
    -- Context for inner formula: 0=n, 1=d, 2=b, 3=a, 4=i
    have hinner : ArithPred ℬ.str (fun v : Fin 5 → ℬ.str.M =>
        let D := v 1 + 1
        let an := u (pairM ℬ (v 4) ((1 + 1 + 1) * v 0))
        let bn := u (pairM ℬ (v 4) ((1 + 1 + 1) * v 0 + 1))
        let cn := u (pairM ℬ (v 4) ((1 + 1 + 1) * v 0 + (1 + 1))) + 1
        exp2M ℬ (v 0) * (v 3 * cn + bn * D) + D * cn <
          exp2M ℬ (v 0) * (v 2 * cn + an * D)) := by
      have h0 :=
        ap_let ℬ (g := fun b : Fin 5 → ℬ.str.M => exp2M ℬ (b 0)) (ap_m1_fn ℬ (inM1_exp2M ℬ) (.var 0))
          (huAt (.var 5) (.mul threeT (.var 1)) -- 0 = an, 1 = exp2 n
            (huAt (.var 6) (.add (.mul threeT (.var 2)) .one) -- 0 = bn, 1 = an, 2 = exp2 n
              (huAt (.var 7) (.add (.mul threeT (.var 3)) twoT) -- 0 = cn-1, 1=bn, 2=an, 3=exp2 n, 4=n, 5=d, 6=b, 7=a, 8=i
                (let cn : L2Term 9 := .add (.var 0) .one
                 let D : L2Term 9 := .add (.var 5) .one
                 ap_lt (.add (.mul (.var 3) (.add (.mul (.var 7) cn) (.mul (.var 1) D)))
                             (.mul D cn))
                       (.mul (.var 3) (.add (.mul (.var 6) cn) (.mul (.var 2) D)))))))
      rcases h0 with ⟨k, θ, hθ, A, e⟩
      exact ⟨k, θ, hθ, A, fun v => e v⟩
    have hf1 : ∀ {r} (s : L2Term r), ArithPred ℬ.str (fun b : Fin (r + 1) → ℬ.str.M =>
        fstM ℬ (l2Eval ℬ.str (fun j => b j.succ) s) = b 0) :=
      fun s => ap_m1_fn ℬ (inM1_fst ℬ) s
    have hs1 : ∀ {r} (s : L2Term r), ArithPred ℬ.str (fun b : Fin (r + 1) → ℬ.str.M =>
        sndM ℬ (l2Eval ℬ.str (fun j => b j.succ) s) = b 0) :=
      fun s => ap_m1_fn ℬ (inM1_snd ℬ) s
    have hS : {q : ℬ.str.M |
        ratLtRealM ℬ (fstM ℬ (sndM ℬ q)) (fstM ℬ (sndM ℬ (sndM ℬ q)))
          (sndM ℬ (sndM ℬ (sndM ℬ q))) (g (fstM ℬ q)).1} ∈ ℬ.str.sets := by
      refine sets_of_ap ℬ.isACA ?_
      have h0 :=
        ap_let ℬ (g := fun b : Fin 1 → ℬ.str.M => fstM ℬ (b 0)) (hf1 (.var 0))
          (ap_let ℬ (g := fun b : Fin 2 → ℬ.str.M => sndM ℬ (b 1)) (hs1 (.var 1))
            (ap_let ℬ (g := fun b : Fin 3 → ℬ.str.M => fstM ℬ (b 0)) (hf1 (.var 0))
              (ap_let ℬ (g := fun b : Fin 4 → ℬ.str.M => sndM ℬ (b 1)) (hs1 (.var 1))
                (ap_let ℬ (g := fun b : Fin 5 → ℬ.str.M => fstM ℬ (b 0)) (hf1 (.var 0))
                  (ap_let ℬ (g := fun b : Fin 6 → ℬ.str.M => sndM ℬ (b 1)) (hs1 (.var 1))
                    (ap_ex (ap_subst
                      (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
                        (Fin.cases (.var 4) fun _ => .var 6)))) hinner)))))))
      rcases h0 with ⟨k, θ, hθ, A, e⟩
      refine ⟨k, θ, hθ, A, fun v => (?_ : _ ↔ _).trans (e v)⟩
      have eu : ∀ i k, u (pairM ℬ i k) = (g i).1 k := fun _ _ => by simp [u, fstM_pair, sndM_pair]
      simp only [ratLtRealM, eu]; rfl
    exact inM1_char ℬ hS
  have hcut_m1 : ∀ x : PCar ℬ ty1, InM1 ℬ (cutRaw x.1) := fun x => by
    have := inM1_comp ℬ (hcut_uncurry (fun _ => x) (pplot_const ℬ x))
      (inM1_pair ℬ (inM1_const ℬ 0) (inM1_id ℬ))
    simpa only [Function.comp_def, fstM_pair, sndM_pair, id] using this
  obtain ⟨Y₀, hY₀_inj⟩ := exists_plot_injection ℬ
  let Y : PCar ℬ ty2 := ⟨fun x => Y₀.1 (ofInM1 ℬ (cutRaw x.1) (hcut_m1 x)), fun g hg =>
    Y₀.2 (fun i => ofInM1 ℬ (cutRaw (g i).1) (hcut_m1 (g i))) fun y hy => by
      have := inM1_comp ℬ (hcut_uncurry g hg) (inM1_pair ℬ (inM1_fst ℬ) (inM1_comp ℬ hy (inM1_snd ℬ)))
      simpa only [Function.comp_def, fstM_pair, sndM_pair, ofInM1] using this⟩
  -- Verify `Y` refutes `ninAx`: it is `=_ℝ`-extensional AND injective on `ℝ`!
  intro hnin
  have hext : hoSat ℬ (Γ := [ty2]) (Y, PUnit.unit) (hoIsRealToNat (.var .vz)) := by
    intro x y hx hy hxy
    rw [hsat_real] at hx hy; rw [hsat_eq] at hxy
    change Y.1 x = Y.1 y
    have hceq : cutRaw x.1 = cutRaw y.1 := funext fun p => by
      have hiff : ratLtRealM ℬ (fstM ℬ p) (fstM ℬ (sndM ℬ p)) (sndM ℬ (sndM ℬ p)) x.1 ↔
          ratLtRealM ℬ (fstM ℬ p) (fstM ℬ (sndM ℬ p)) (sndM ℬ (sndM ℬ p)) y.1 :=
        ⟨ratLtRealM_of_realEq ℬ hx hxy,
          ratLtRealM_of_realEq ℬ hy (fun n => by
            rcases hxy n with ⟨h1, h2⟩
            let t : ℬ.str.M := 1 + 1 + 1
            let dx := x.1 (t * n + (1 + 1)) + 1
            let dy := y.1 (t * n + (1 + 1)) + 1
            have h1' : exp2M ℬ n * (x.1 (t * n) * dy + y.1 (t * n + 1) * dx) ≤
                exp2M ℬ n * (x.1 (t * n + 1) * dy + y.1 (t * n) * dx) + (2 : ℕ) * (dx * dy) := h1
            have h2' : exp2M ℬ n * (x.1 (t * n + 1) * dy + y.1 (t * n) * dx) ≤
                exp2M ℬ n * (x.1 (t * n) * dy + y.1 (t * n + 1) * dx) + (2 : ℕ) * (dx * dy) := h2
            show exp2M ℬ n * (y.1 (t * n) * dx + x.1 (t * n + 1) * dy) ≤
                exp2M ℬ n * (y.1 (t * n + 1) * dx + x.1 (t * n) * dy) + (2 : ℕ) * (dy * dx) ∧
              exp2M ℬ n * (y.1 (t * n + 1) * dx + x.1 (t * n) * dy) ≤
                exp2M ℬ n * (y.1 (t * n) * dx + x.1 (t * n + 1) * dy) + (2 : ℕ) * (dy * dx)
            exact ⟨by rw [add_comm (y.1 (t * n) * dx), add_comm (y.1 (t * n + 1) * dx),
                          mul_comm dy dx]; exact h2',
                   by rw [add_comm (y.1 (t * n + 1) * dx), add_comm (y.1 (t * n) * dx),
                          mul_comm dy dx]; exact h1'⟩)⟩
      simp only [cutRaw, hiff]
    exact congrArg Y₀.1 (Subtype.ext hceq)
  have hex := hnin Y hext
  rw [hoSat_ex] at hex; rcases hex with ⟨x, hex⟩
  rw [hoSat_ex] at hex; rcases hex with ⟨y, h⟩
  simp only [hoSat_and, hoSat_not, hsat_real, hsat_eq] at h
  rcases h with ⟨hx, hy, hneq, hYeq⟩
  change Y.1 x = Y.1 y at hYeq
  have hceq : cutRaw x.1 = cutRaw y.1 := congrArg Subtype.val (hY₀_inj _ _ hYeq)
  refine hneq (realEqM_of_same_cut ℬ hx hy fun a b d => ?_)
  have hp := congrFun hceq (pairM ℬ a (pairM ℬ b d))
  dsimp only [cutRaw] at hp
  rw [fstM_pair, sndM_pair, fstM_pair, sndM_pair] at hp
  have ite_iff : ∀ (P Q : Prop) [dP : Decidable P] [dQ : Decidable Q],
      (@ite ℬ.str.M P dP 1 0 = @ite ℬ.str.M Q dQ 1 0) → (P ↔ Q) := by
    intro P Q dP dQ e
    cases dP with
    | isFalse hP => cases dQ with
      | isFalse hQ => exact ⟨fun h => absurd h hP, fun h => absurd h hQ⟩
      | isTrue _ => exact absurd e (ne_of_lt (b_zero_lt_one ℬ))
    | isTrue hP => cases dQ with
      | isFalse _ => exact absurd e.symm (ne_of_lt (b_zero_lt_one ℬ))
      | isTrue hQ => exact ⟨fun _ => hQ, fun _ => hP⟩
  exact ite_iff _ _ hp

private lemma plot_sound {T : Set (HOFormula [])}
    (hT : ∀ ψ ∈ T, hoSat ℬ PUnit.unit ψ) {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ : HOFormula Γ} (hd : HODerives T Δ φ) :
    ∀ γ : HOEnv ℬ Γ, (∀ θ ∈ Δ, hoSat ℬ γ θ) → hoSat ℬ γ φ := by
  induction hd with
  | hyp hm => exact fun _ hΔ => hΔ _ hm
  | ax ha =>
      exact fun γ _ => (hoSat_rename ℬ (fun v => nomatch v.elim0) PUnit.unit γ
        (fun v => nomatch v.elim0) _).mpr (hT _ ha)
  | impI _ ih => exact fun γ hΔ hφ => ih γ (fun _ h => (List.mem_cons.mp h).elim (· ▸ hφ) (hΔ _))
  | impE _ _ ih1 ih2 => exact fun γ hΔ => ih1 γ hΔ (ih2 γ hΔ)
  | dne _ ih => exact fun γ hΔ => Classical.not_not.mp (ih γ hΔ)
  | allI _ ih =>
      exact fun γ hΔ x => ih (x, γ) fun _ h => by
        rcases List.mem_map.mp h with ⟨θ, hθ, rfl⟩; exact (hoSat_wk ℬ x γ θ).mpr (hΔ θ hθ)
  | allE u _ ih => exact fun γ hΔ => (hoSat_inst ℬ γ _ u).mpr (ih γ hΔ (hoEval ℬ γ u))
  | eqRefl _ => exact fun _ _ => rfl
  | eqSubst ψ _ _ ih1 ih2 =>
      intro γ hΔ
      rw [hoSat_inst]
      have h2 := (hoSat_inst ℬ γ ψ _).mp (ih2 γ hΔ)
      have he : hoEval ℬ γ _ = hoEval ℬ γ _ := ih1 γ hΔ
      rwa [he] at h2

/-- Agreement between `hoSat` on `embedL2Formula` and two-sorted `l2Sat` on `ℬ.str`! -/
private noncomputable def mkL2SetEnv : {k : ℕ} → (Fin k → ℬ.str.sets) → HOEnv ℬ (l2SetCtx k)
  | 0, _ => PUnit.unit
  | _ + 1, A =>
      letI := Classical.propDecidable
      (ofInM1 ℬ (fun x => if x ∈ (A 0).1 then 1 else 0) (inM1_char ℬ (A 0).2),
       mkL2SetEnv (fun j => A j.succ))

private noncomputable def mkL2Env :
    {m k : ℕ} → (Fin m → ℬ.str.M) → (Fin k → ℬ.str.sets) → HOEnv ℬ (l2Ctx m k)
  | 0, _, _, A => mkL2SetEnv ℬ A
  | _ + 1, _, a, A => (a 0, mkL2Env (fun i => a i.succ) A)

private lemma mkL2Env_nat :
    ∀ {m k : ℕ} (a : Fin m → ℬ.str.M) (A : Fin k → ℬ.str.sets) (i : Fin m),
      (mkL2Env ℬ a A).get (l2NatVar i) = a i
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, a, A, i => Fin.cases rfl (fun j => mkL2Env_nat (fun l => a l.succ) A j) i

private lemma mkL2SetEnv_get :
    ∀ {k : ℕ} (A : Fin k → ℬ.str.sets) (j : Fin k) (x : ℬ.str.M),
      ((mkL2SetEnv ℬ A).get (l2SetVar0 j)).1 x = 1 ↔ x ∈ (A j).1
  | 0, _, j, _ => j.elim0
  | _ + 1, A, j, x => Fin.cases
      (by classical
        change (if x ∈ (A 0).1 then (1 : ℬ.str.M) else 0) = 1 ↔ x ∈ (A 0).1
        by_cases h : x ∈ (A 0).1
        · simp [h]
        · simp [h, (ne_of_gt (b_zero_lt_one ℬ)).symm])
      (fun j' => mkL2SetEnv_get (fun l => A l.succ) j' x) j

private lemma mkL2Env_set :
    ∀ {m k : ℕ} (a : Fin m → ℬ.str.M) (A : Fin k → ℬ.str.sets) (j : Fin k) (x : ℬ.str.M),
      ((mkL2Env ℬ a A).get (l2SetVar j)).1 x = 1 ↔ x ∈ (A j).1
  | 0, _, _, A, j, x => mkL2SetEnv_get ℬ A j x
  | _ + 1, _, a, A, j, x => mkL2Env_set (fun l => a l.succ) A j x

private lemma embedL2Term_eval {m k : ℕ} (a : Fin m → ℬ.str.M) (A : Fin k → ℬ.str.sets)
    (t : L2Term m) : hoEval ℬ (mkL2Env ℬ a A) (embedL2Term t) = l2Eval ℬ.str a t := by
  induction t with
  | var i => exact mkL2Env_nat ℬ a A i
  | zero => rfl
  | one => rfl
  | add _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | mul _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2

open scoped Classical in
private lemma pushSetVar_get :
    ∀ {m k : ℕ} (a : Fin m → ℬ.str.M) (A : Fin k → ℬ.str.sets) (f : PCar ℬ ty1)
      (S : Set ℬ.str.M) (hS : S ∈ ℬ.str.sets)
      (_heq : f = ofInM1 ℬ (fun x => @ite _ (x ∈ S) (Classical.propDecidable _) 1 0) (@inM1_char ℬ S (Classical.decPred _) hS))
      {σ : Ty} (v : HOVar (l2Ctx m (k + 1)) σ),
      ((f, mkL2Env ℬ a A) : HOEnv ℬ _).get (pushSetVar v) =
        (mkL2Env ℬ a (Fin.cases ⟨S, hS⟩ A)).get v
  | 0, _, _, _, _, _, _, heq, _, v => by
      cases v with
      | vz => exact heq
      | vs _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, .vz => rfl
  | m + 1, k, a, A, f, S, hS, heq, _, .vs v => by
      have ih := pushSetVar_get (fun i => a i.succ) A f S hS heq v
      have hv : ∀ {τ} (u : HOVar (l2Ctx m (k + 1)) τ),
          pushSetVar (m := m + 1) (k := k) (.vs u) =
            match pushSetVar u with | .vz => .vz | .vs w => .vs (.vs w) := fun _ => rfl
      rw [hv v]; revert ih; cases pushSetVar v <;> (intro ih; exact ih)

private lemma embedL2Formula_sat :
    ∀ {m k : ℕ} (φ : L2Formula m k) (a : Fin m → ℬ.str.M) (A : Fin k → ℬ.str.sets),
      hoSat ℬ (mkL2Env ℬ a A) (embedL2Formula φ) ↔ l2Sat ℬ.str a A φ
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .eq s t, a, A => by simp [embedL2Formula, hoSat, l2Sat, embedL2Term_eval]
  | _, _, .lt s t, a, A => by simp only [embedL2Formula, hoSat, l2Sat, embedL2Term_eval]; rfl
  | _, _, .mem t X, a, A => by
      simp only [embedL2Formula, hoSat, l2Sat, hoEval, embedL2Term_eval]
      exact mkL2Env_set ℬ a A X _
  | _, _, .imp φ ψ, a, A => by
      simp [embedL2Formula, hoSat, l2Sat, embedL2Formula_sat φ a A, embedL2Formula_sat ψ a A]
  | _, _, .allNat φ, a, A => by
      refine forall_congr' fun x => ?_
      exact embedL2Formula_sat φ (Fin.cases x a) A
  | _, _, .allSet φ, a, A => by
      constructor
      · intro h ⟨S, hS⟩
        classical
        let f : PCar ℬ ty1 := ofInM1 ℬ (fun x => if x ∈ S then 1 else 0) (inM1_char ℬ hS)
        have hchar : hoSat ℬ (hcons ℬ f (mkL2Env ℬ a A)) (hoIsCharFn (.var .vz)) := fun x => by
          rw [hoSat_or]; change f.1 x = 0 ∨ f.1 x = 1
          by_cases hm : x ∈ S <;> simp [f, ofInM1, hm]
        have hsat := h f hchar
        have hS' : {x | f.1 x = 1} = S := by
          ext x; by_cases hm : x ∈ S <;> simp [f, ofInM1, hm, (ne_of_gt (b_zero_lt_one ℬ)).symm]
        have _ := hS'
        have hren := hoSat_rename ℬ pushSetVar
          (mkL2Env ℬ a (Fin.cases ⟨S, hS⟩ A)) (hcons ℬ f (mkL2Env ℬ a A))
          (fun v => pushSetVar_get ℬ a A f S hS
            (Subtype.ext (funext fun x => by by_cases hm : x ∈ S <;> simp [f, ofInM1, hm])) v)
          (embedL2Formula φ)
        exact (embedL2Formula_sat φ a _).mp (hren.mp hsat)
      · intro h f hchar
        classical
        have h01 : ∀ x, f.1 x = 0 ∨ f.1 x = 1 := fun x => (hoSat_or ℬ _ _ _).mp (hchar x)
        have hS : {x | f.1 x = 1} ∈ ℬ.str.sets := sets_of_inM1 ℬ (pcar_ty1_inM1 ℬ f) 1
        let S₀ : Set ℬ.str.M := {x | f.1 x = 1}
        have heq : f = ofInM1 ℬ (fun x => @ite _ (x ∈ S₀) (Classical.propDecidable _) 1 0)
            (@inM1_char ℬ S₀ (Classical.decPred _) hS) :=
          Subtype.ext (funext fun x => by
            change f.1 x = @ite _ (f.1 x = 1) (Classical.propDecidable _) 1 0
            rcases h01 x with h0 | h1
            · have hne : f.1 x ≠ 1 := by rw [h0]; exact ne_of_lt (b_zero_lt_one ℬ)
              rw [if_neg hne, h0]
            · rw [if_pos h1, h1])
        exact (hoSat_rename ℬ pushSetVar (mkL2Env ℬ a (Fin.cases ⟨_, hS⟩ A))
          (hcons ℬ f (mkL2Env ℬ a A))
          (fun v => pushSetVar_get ℬ a A f S₀ hS heq v) (embedL2Formula φ)).mpr
          ((embedL2Formula_sat φ a _).mpr (h ⟨_, hS⟩))

end PlotModel

/-- Forward (conservativity) direction of MathOverflow Question 513280: every `L_2`-sentence
provable in `ACA_0^ω + ¬NIN` is already provable in `ACA_0`! -/
private theorem aca0Omega_notNin_conservative (φ : L2Sentence)
    (hprov : HOProvable (ACA0Omega ∪ {notNinAx}) (embedL2 φ)) :
    L2Provable {ψ | ACA0 ψ} φ := by
  by_contra hunprov
  obtain ⟨𝔄, hcntM, hcntS, hACA, hnotφ⟩ := l2_countable_completeness φ hunprov
  let ℬ : ACABundle := ⟨𝔄, hACA, hcntM, hcntS⟩
  have hT : ∀ ψ ∈ ACA0Omega ∪ {notNinAx}, hoSat ℬ PUnit.unit ψ := by
    rintro ψ ((hrca | rfl) | rfl)
    · exact plot_models_rca0 ℬ ψ hrca
    · exact plot_models_exists2 ℬ
    · exact plot_models_notNin ℬ
  have hsat : hoSat ℬ PUnit.unit (embedL2 φ) :=
    plot_sound ℬ hT hprov PUnit.unit (fun _ h => nomatch h)
  exact hnotφ ((embedL2Formula_sat ℬ φ Fin.elim0 Fin.elim0).mp hsat)

/-! ### Part 4: Extension direction (`ACA_0` embeds into `ACA_0^ω`, hence `ACA_0^ω + ¬NIN`) -/

section ExtensionDir

private abbrev TFull : Set (HOFormula []) := ACA0Omega ∪ {notNinAx}

private lemma ho_rca {Γ : List Ty} {Δ : List (HOFormula Γ)} {ψ : HOFormula []}
    (h : RCA0Omega ψ) : HODerives TFull Δ (ψ.rename (fun v => nomatch v.elim0)) :=
  .ax (Or.inl (Or.inl h))

private lemma ho_ex2 {Γ : List Ty} {Δ : List (HOFormula Γ)} :
    HODerives TFull Δ (exists2Ax.rename (fun v => nomatch v.elim0)) :=
  .ax (Or.inl (Or.inr rfl))

/-! #### Basic renaming, substitution, and natural-deduction combinators for `HODerives` -/

private lemma hoTerm_rename_id {Γ : List Ty} {σ : Ty} (t : HOTerm Γ σ) :
    t.rename (fun v => v) = t := by
  induction t <;> simp [HOTerm.rename, *]

private lemma hoTerm_rename_comp {Γ₁ Γ₂ Γ₃ : List Ty}
    (g : ∀ {σ}, HOVar Γ₂ σ → HOVar Γ₃ σ) (f : ∀ {σ}, HOVar Γ₁ σ → HOVar Γ₂ σ)
    {σ : Ty} (t : HOTerm Γ₁ σ) : (t.rename f).rename g = t.rename (fun v => g (f v)) := by
  induction t <;> simp [HOTerm.rename, *]

private lemma hoTerm_rename_subst {Γ₁ Γ₂ Γ₃ : List Ty}
    (θ : ∀ {σ}, HOVar Γ₁ σ → HOTerm Γ₂ σ) (g : ∀ {σ}, HOVar Γ₂ σ → HOVar Γ₃ σ)
    {σ : Ty} (t : HOTerm Γ₁ σ) :
    (t.subst θ).rename g = t.subst (fun v => (θ v).rename g) := by
  induction t <;> simp [HOTerm.subst, HOTerm.rename, *]

private lemma hoTerm_subst_rename {Γ₁ Γ₂ Γ₃ : List Ty}
    (f : ∀ {σ}, HOVar Γ₁ σ → HOVar Γ₂ σ) (θ : ∀ {σ}, HOVar Γ₂ σ → HOTerm Γ₃ σ)
    {σ : Ty} (t : HOTerm Γ₁ σ) :
    (t.rename f).subst θ = t.subst (fun v => θ (f v)) := by
  induction t <;> simp [HOTerm.subst, HOTerm.rename, *]

private lemma hoTerm_subst_var {Γ : List Ty} {σ : Ty} (t : HOTerm Γ σ) :
    t.subst (fun v => .var v) = t := by
  induction t <;> simp [HOTerm.subst, *]

private lemma hoTerm_inst_wk {Γ : List Ty} {τ σ : Ty} (t : HOTerm Γ σ) (u : HOTerm Γ τ) :
    t.wk.subst (singleSub u) = t := by
  rw [HOTerm.wk, hoTerm_subst_rename]; exact hoTerm_subst_var t

private lemma hoTerm_subst_vs {Γ : List Ty} {τ σ : Ty} (t : HOTerm Γ σ) :
    t.subst (fun v => (.var v.vs : HOTerm (τ :: Γ) _)) = t.wk := by
  induction t <;> simp [HOTerm.subst, HOTerm.wk, HOTerm.rename, *]

private lemma liftRen_id {Γ : List Ty} {τ σ : Ty} (v : HOVar (τ :: Γ) σ) :
    liftRen (fun w => w) v = v := by cases v <;> rfl

private lemma hoFormula_rename_ext {Γ Δ : List Ty}
    {f g : ∀ {σ}, HOVar Γ σ → HOVar Δ σ} (h : ∀ {σ} (v : HOVar Γ σ), f v = g v)
    (φ : HOFormula Γ) : φ.rename f = φ.rename g := by
  induction φ generalizing Δ with
  | falsum => rfl
  | eq0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), u.rename f = u.rename g := fun u => by
        induction u with
        | var v => exact congrArg _ (h v)
        | const _ => rfl
        | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
      exact congrArg₂ HOFormula.eq0 (ht s) (ht t)
  | lt0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), u.rename f = u.rename g := fun u => by
        induction u with
        | var v => exact congrArg _ (h v)
        | const _ => rfl
        | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
      exact congrArg₂ HOFormula.lt0 (ht s) (ht t)
  | imp _ _ i1 i2 => exact congrArg₂ HOFormula.imp (i1 h) (i2 h)
  | all σ _ ih => exact congrArg (HOFormula.all σ) (ih fun v => by cases v with | vz => rfl | vs w => simp [liftRen, h w])

private lemma hoFormula_subst_ext {Γ Δ : List Ty}
    {f g : ∀ {σ}, HOVar Γ σ → HOTerm Δ σ} (h : ∀ {σ} (v : HOVar Γ σ), f v = g v)
    (φ : HOFormula Γ) : φ.subst f = φ.subst g := by
  induction φ generalizing Δ with
  | falsum => rfl
  | eq0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), u.subst f = u.subst g := fun u => by
        induction u with
        | var v => exact h v
        | const _ => rfl
        | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
      exact congrArg₂ HOFormula.eq0 (ht s) (ht t)
  | lt0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), u.subst f = u.subst g := fun u => by
        induction u with
        | var v => exact h v
        | const _ => rfl
        | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
      exact congrArg₂ HOFormula.lt0 (ht s) (ht t)
  | imp _ _ i1 i2 => exact congrArg₂ HOFormula.imp (i1 h) (i2 h)
  | all σ _ ih => exact congrArg (HOFormula.all σ) (ih fun v => by cases v with | vz => rfl | vs w => simp [liftSub, h w])

private lemma hoFormula_rename_id {Γ : List Ty} (φ : HOFormula Γ) :
    φ.rename (fun v => v) = φ := by
  induction φ with
  | falsum => rfl
  | eq0 _ _ => simp [HOFormula.rename, hoTerm_rename_id]
  | lt0 _ _ => simp [HOFormula.rename, hoTerm_rename_id]
  | imp _ _ i1 i2 => simp [HOFormula.rename, i1, i2]
  | all σ φ ih =>
      simp only [HOFormula.rename]
      rw [hoFormula_rename_ext (fun v => liftRen_id v) φ, ih]

private lemma hoFormula_rename_comp {Γ₁ Γ₂ Γ₃ : List Ty}
    (g : ∀ {σ}, HOVar Γ₂ σ → HOVar Γ₃ σ) (f : ∀ {σ}, HOVar Γ₁ σ → HOVar Γ₂ σ)
    (φ : HOFormula Γ₁) : (φ.rename f).rename g = φ.rename (fun v => g (f v)) := by
  induction φ generalizing Γ₂ Γ₃ with
  | falsum => rfl
  | eq0 _ _ => simp [HOFormula.rename, hoTerm_rename_comp]
  | lt0 _ _ => simp [HOFormula.rename, hoTerm_rename_comp]
  | imp _ _ i1 i2 => simp [HOFormula.rename, i1, i2]
  | all σ φ ih =>
      simp only [HOFormula.rename, ih]
      exact congrArg (HOFormula.all _) (hoFormula_rename_ext (fun v => by cases v <;> rfl) φ)

private lemma hoFormula_rename_subst {Γ₁ Γ₂ Γ₃ : List Ty}
    (θ : ∀ {σ}, HOVar Γ₁ σ → HOTerm Γ₂ σ) (g : ∀ {σ}, HOVar Γ₂ σ → HOVar Γ₃ σ)
    (φ : HOFormula Γ₁) : (φ.subst θ).rename g = φ.subst (fun v => (θ v).rename g) := by
  induction φ generalizing Γ₂ Γ₃ with
  | falsum => rfl
  | eq0 _ _ => simp [HOFormula.subst, HOFormula.rename, hoTerm_rename_subst]
  | lt0 _ _ => simp [HOFormula.subst, HOFormula.rename, hoTerm_rename_subst]
  | imp _ _ i1 i2 => simp [HOFormula.subst, HOFormula.rename, i1, i2]
  | all σ φ ih =>
      simp only [HOFormula.subst, HOFormula.rename, ih]
      refine congrArg (HOFormula.all _) (hoFormula_subst_ext (fun v => ?_) φ)
      cases v with
      | vz => rfl
      | vs w => simp [liftSub, HOTerm.wk, hoTerm_rename_comp]; rfl

private lemma hoFormula_subst_rename {Γ₁ Γ₂ Γ₃ : List Ty}
    (f : ∀ {σ}, HOVar Γ₁ σ → HOVar Γ₂ σ) (θ : ∀ {σ}, HOVar Γ₂ σ → HOTerm Γ₃ σ)
    (φ : HOFormula Γ₁) : (φ.rename f).subst θ = φ.subst (fun v => θ (f v)) := by
  induction φ generalizing Γ₂ Γ₃ with
  | falsum => rfl
  | eq0 _ _ => simp [HOFormula.subst, HOFormula.rename, hoTerm_subst_rename]
  | lt0 _ _ => simp [HOFormula.subst, HOFormula.rename, hoTerm_subst_rename]
  | imp _ _ i1 i2 => simp [HOFormula.subst, HOFormula.rename, i1, i2]
  | all σ φ ih =>
      simp only [HOFormula.subst, HOFormula.rename, ih]
      exact congrArg (HOFormula.all _) (hoFormula_subst_ext (fun v => by cases v <;> rfl) φ)

private lemma hoFormula_subst_var {Γ : List Ty} (φ : HOFormula Γ) :
    φ.subst (fun v => .var v) = φ := by
  induction φ with
  | falsum => rfl
  | eq0 _ _ => simp [HOFormula.subst, hoTerm_subst_var]
  | lt0 _ _ => simp [HOFormula.subst, hoTerm_subst_var]
  | imp _ _ i1 i2 => simp [HOFormula.subst, i1, i2]
  | all σ φ ih =>
      simp only [HOFormula.subst]
      rw [hoFormula_subst_ext (g := fun v => .var v) (fun v => by cases v <;> rfl) φ, ih]

private lemma hoFormula_inst_wk {Γ : List Ty} {τ : Ty} (φ : HOFormula Γ) (u : HOTerm Γ τ) :
    φ.wk.inst u = φ := by
  rw [HOFormula.wk, HOFormula.inst, hoFormula_subst_rename]; exact hoFormula_subst_var φ

private lemma hoFormula_rename_inst {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ)
    {τ : Ty} (φ : HOFormula (τ :: Γ)) (u : HOTerm Γ τ) :
    (φ.inst u).rename ξ = (φ.rename (liftRen ξ)).inst (u.rename ξ) := by
  rw [HOFormula.inst, hoFormula_rename_subst, HOFormula.inst, hoFormula_subst_rename]
  exact hoFormula_subst_ext (fun v => by cases v <;> rfl) φ

private lemma hoDerives_rename_aux {T : Set (HOFormula [])} {Γ : List Ty}
    {Δ : List (HOFormula Γ)} {φ : HOFormula Γ} (h : HODerives T Δ φ) :
    ∀ {Γ' : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Γ' σ),
      HODerives T (Δ.map (HOFormula.rename ξ)) (φ.rename ξ) := by
  induction h with
  | hyp hm => intro _ _; exact .hyp (List.mem_map_of_mem hm)
  | ax ha =>
      intro _ _; rw [hoFormula_rename_comp]
      convert HODerives.ax (T := T) ha using 2
      funext σ v; exact nomatch v.elim0
  | impI _ ih => intro _ ξ; exact .impI (ih ξ)
  | impE _ _ i1 i2 => intro _ ξ; exact .impE (i1 ξ) (i2 ξ)
  | dne _ ih => intro _ ξ; exact .dne (ih ξ)
  | @allI _ Δ' τ _ _ ih =>
      intro _ ξ; refine .allI ?_
      have h0 := ih (liftRen ξ)
      have em : List.map (HOFormula.rename (liftRen ξ)) (List.map (HOFormula.wk (τ := τ)) Δ') =
          List.map (HOFormula.wk (τ := τ)) (List.map (HOFormula.rename ξ) Δ') := by
        simp only [List.map_map]; refine List.map_congr_left fun α _ => ?_
        simp only [Function.comp_def, HOFormula.wk, hoFormula_rename_comp]; rfl
      rwa [em] at h0
  | allE u _ ih =>
      intro _ ξ; rw [hoFormula_rename_inst]; exact .allE (u.rename ξ) (ih ξ)
  | eqRefl t => intro _ ξ; exact .eqRefl (t.rename ξ)
  | eqSubst β _ _ i1 i2 =>
      intro _ ξ; have ei2 := i2 ξ; rw [hoFormula_rename_inst] at ei2 ⊢
      exact .eqSubst (β.rename (liftRen ξ)) (i1 ξ) ei2

private lemma hoDerives_rename {T : Set (HOFormula [])} {Γ Γ' : List Ty}
    {ξ : ∀ {σ}, HOVar Γ σ → HOVar Γ' σ} {Δ : List (HOFormula Γ)} {φ : HOFormula Γ}
    (h : HODerives T Δ φ) : HODerives T (Δ.map (HOFormula.rename ξ)) (φ.rename ξ) :=
  hoDerives_rename_aux h ξ

private lemma hoDerives_wk {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ : HOFormula Γ} {τ : Ty} (h : HODerives T Δ φ) :
    HODerives T (Δ.map HOFormula.wk) (φ.wk (τ := τ)) :=
  hoDerives_rename (ξ := HOVar.vs) h

private lemma hoDerives_weaken {T : Set (HOFormula [])} {Γ : List Ty}
    {Δ Δ' : List (HOFormula Γ)} {φ : HOFormula Γ}
    (h : HODerives T Δ φ) (hsub : ∀ θ ∈ Δ, θ ∈ Δ') : HODerives T Δ' φ := by
  induction h with
  | hyp hm => exact .hyp (hsub _ hm)
  | ax ha => exact .ax ha
  | impI _ ih =>
      exact .impI (ih fun _ hm => (List.mem_cons.mp hm).elim
        (fun e => e ▸ List.mem_cons_self) (fun hm' => List.mem_cons_of_mem _ (hsub _ hm')))
  | impE _ _ i1 i2 => exact .impE (i1 hsub) (i2 hsub)
  | dne _ ih => exact .dne (ih hsub)
  | allI _ ih =>
      exact .allI (ih fun _ hm => by
        rcases List.mem_map.mp hm with ⟨θ, hθ, rfl⟩; exact List.mem_map_of_mem (hsub θ hθ))
  | allE u _ ih => exact .allE u (ih hsub)
  | eqRefl t => exact .eqRefl t
  | eqSubst ψ _ _ i1 i2 => exact .eqSubst ψ (i1 hsub) (i2 hsub)

private lemma ho_wk1 {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h : HODerives T Δ φ) : HODerives T (ψ :: Δ) φ :=
  hoDerives_weaken h fun _ hm => List.mem_cons_of_mem _ hm

private lemma ho_exfalso {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ : HOFormula Γ} (h : HODerives T Δ .falsum) : HODerives T Δ φ :=
  .dne (.impI (ho_wk1 h))

private lemma ho_andI {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h1 : HODerives T Δ φ) (h2 : HODerives T Δ ψ) :
    HODerives T Δ (hoAnd φ ψ) :=
  .impI (.impE (.impE (.hyp List.mem_cons_self) (ho_wk1 h1)) (ho_wk1 h2))

private lemma ho_andEL {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h : HODerives T Δ (hoAnd φ ψ)) : HODerives T Δ φ :=
  .dne (.impI (.impE (ho_wk1 h) (.impI (ho_exfalso
    (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))))))

private lemma ho_andER {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h : HODerives T Δ (hoAnd φ ψ)) : HODerives T Δ ψ :=
  .dne (.impI (.impE (ho_wk1 h) (.impI (ho_wk1 (.hyp List.mem_cons_self)))))

private lemma ho_orIL {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h : HODerives T Δ φ) : HODerives T Δ (hoOr φ ψ) :=
  .impI (ho_exfalso (.impE (.hyp List.mem_cons_self) (ho_wk1 h)))

private lemma ho_orIR {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ : HOFormula Γ} (h : HODerives T Δ ψ) : HODerives T Δ (hoOr φ ψ) :=
  .impI (ho_wk1 h)

private lemma ho_orE {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ ψ χ : HOFormula Γ} (ho : HODerives T Δ (hoOr φ ψ))
    (h1 : HODerives T (φ :: Δ) χ) (h2 : HODerives T (ψ :: Δ) χ) : HODerives T Δ χ := by
  refine .dne (.impI ?_)
  have hnφ : HODerives T (hoNot χ :: Δ) (hoNot φ) :=
    .impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (hoDerives_weaken h1 fun _ hm => (List.mem_cons.mp hm).elim
        (fun e => e ▸ List.mem_cons_self)
        (fun hm' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))))
  have hψ : HODerives T (hoNot χ :: Δ) ψ := .impE (ho_wk1 ho) hnφ
  exact .impE (.hyp List.mem_cons_self)
    (.impE (ho_wk1 (.impI h2)) hψ)

private lemma ho_byCases {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {φ χ : HOFormula Γ} (h1 : HODerives T (φ :: Δ) χ) (h2 : HODerives T (hoNot φ :: Δ) χ) :
    HODerives T Δ χ :=
  ho_orE (.impI (.hyp List.mem_cons_self)) h1 h2

private lemma ho_exI {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {σ : Ty} {φ : HOFormula (σ :: Γ)} (u : HOTerm Γ σ) (h : HODerives T Δ (φ.inst u)) :
    HODerives T Δ (hoEx σ φ) :=
  .impI (.impE (.allE u (.hyp List.mem_cons_self)) (ho_wk1 h))

private lemma ho_exE {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {σ : Ty} {φ : HOFormula (σ :: Γ)} {χ : HOFormula Γ}
    (hex : HODerives T Δ (hoEx σ φ))
    (hbody : HODerives T (φ :: Δ.map HOFormula.wk) χ.wk) : HODerives T Δ χ := by
  refine .dne (.impI (.impE (ho_wk1 hex) (.allI ?_)))
  refine .impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)
  exact hoDerives_weaken hbody fun _ hm => (List.mem_cons.mp hm).elim
    (fun e => e ▸ List.mem_cons_self)
    (fun hm' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))

private lemma ho_eqSymm {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {s t : HOTerm Γ .zero} (h : HODerives T Δ (.eq0 s t)) : HODerives T Δ (.eq0 t s) := by
  have h0 := HODerives.eqSubst (.eq0 (.var .vz) s.wk) h
    (by simp [HOFormula.inst, HOFormula.subst, hoTerm_inst_wk]; exact .eqRefl s)
  simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoTerm_inst_wk] using h0

private lemma ho_eqTrans {T : Set (HOFormula [])} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {s t u : HOTerm Γ .zero} (h1 : HODerives T Δ (.eq0 s t)) (h2 : HODerives T Δ (.eq0 t u)) :
    HODerives T Δ (.eq0 s u) := by
  have h0 := HODerives.eqSubst (.eq0 s.wk (.var .vz)) h2
    (by simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoTerm_inst_wk] using h1)
  simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoTerm_inst_wk] using h0

private lemma ho_eqTyRefl : ∀ {σ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)} (t : HOTerm Γ σ),
    HODerives TFull Δ (hoEqTy σ t t)
  | .zero, _, _, t => .eqRefl t
  | .arrow _ τ, _, _, _ => .allI (ho_eqTyRefl (σ := τ) _)

private lemma hoEqTy_rename {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ) :
    ∀ (σ : Ty) (s t : HOTerm Γ σ),
      (hoEqTy σ s t).rename ξ = hoEqTy σ (s.rename ξ) (t.rename ξ)
  | .zero, _, _ => rfl
  | .arrow ρ τ, s, t => by
      simp only [hoEqTy, HOFormula.rename, hoEqTy_rename (liftRen ξ) τ]
      congr 2 <;> simp [HOTerm.rename, HOTerm.wk, hoTerm_rename_comp, liftRen]

private lemma hoEqTy_subst {Γ Δ : List Ty} (θ : ∀ {σ}, HOVar Γ σ → HOTerm Δ σ) :
    ∀ (σ : Ty) (s t : HOTerm Γ σ),
      (hoEqTy σ s t).subst θ = hoEqTy σ (s.subst θ) (t.subst θ)
  | .zero, _, _ => rfl
  | .arrow ρ τ, s, t => by
      simp only [hoEqTy, HOFormula.subst, hoEqTy_subst (liftSub θ) τ]
      congr 2 <;> simp [HOTerm.subst, HOTerm.wk, hoTerm_subst_rename, hoTerm_rename_subst, liftSub]

private lemma ho_eqTyApp {ρ τ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {f g : HOTerm Γ (.arrow ρ τ)} (h : HODerives TFull Δ (hoEqTy (.arrow ρ τ) f g))
    (a : HOTerm Γ ρ) : HODerives TFull Δ (hoEqTy τ (.app f a) (.app g a)) := by
  have h0 := HODerives.allE a h
  simpa only [HOFormula.inst, hoEqTy_subst, HOTerm.subst, singleSub, hoTerm_inst_wk] using h0

private lemma ho_eqTySymm : ∀ {σ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {s t : HOTerm Γ σ}, HODerives TFull Δ (hoEqTy σ s t) → HODerives TFull Δ (hoEqTy σ t s)
  | .zero, _, _, _, _, h => ho_eqSymm h
  | .arrow ρ τ, Γ, Δ, s, t, h => .allI (by
      have hw := hoDerives_wk (τ := ρ) h
      rw [HOFormula.wk, hoEqTy_rename] at hw
      exact ho_eqTySymm (σ := τ) (ho_eqTyApp hw (.var .vz)))

private lemma ho_eqTyTrans : ∀ {σ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {s t u : HOTerm Γ σ},
    HODerives TFull Δ (hoEqTy σ s t) → HODerives TFull Δ (hoEqTy σ t u) →
    HODerives TFull Δ (hoEqTy σ s u)
  | .zero, _, _, _, _, _, h1, h2 => ho_eqTrans h1 h2
  | .arrow ρ τ, Γ, Δ, s, t, u, h1, h2 => .allI (by
      have hw1 := hoDerives_wk (τ := ρ) h1; rw [HOFormula.wk, hoEqTy_rename] at hw1
      have hw2 := hoDerives_wk (τ := ρ) h2; rw [HOFormula.wk, hoEqTy_rename] at hw2
      exact ho_eqTyTrans (σ := τ) (ho_eqTyApp hw1 (.var .vz)) (ho_eqTyApp hw2 (.var .vz)))

private lemma hoFormula_subst_comp {Γ₁ Γ₂ Γ₃ : List Ty}
    (θ₁ : ∀ {σ}, HOVar Γ₁ σ → HOTerm Γ₂ σ) (θ₂ : ∀ {σ}, HOVar Γ₂ σ → HOTerm Γ₃ σ)
    (α : HOFormula Γ₁) :
    (α.subst θ₁).subst θ₂ = α.subst (fun v => (θ₁ v).subst θ₂) := by
  induction α generalizing Γ₂ Γ₃ with
  | falsum => rfl
  | eq0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), (u.subst θ₁).subst θ₂ = u.subst (fun v => (θ₁ v).subst θ₂) :=
        fun u => by induction u <;> simp [HOTerm.subst, *]
      simp [HOFormula.subst, ht]
  | lt0 s t =>
      have ht : ∀ {σ} (u : HOTerm _ σ), (u.subst θ₁).subst θ₂ = u.subst (fun v => (θ₁ v).subst θ₂) :=
        fun u => by induction u <;> simp [HOTerm.subst, *]
      simp [HOFormula.subst, ht]
  | imp _ _ i1 i2 => simp [HOFormula.subst, i1, i2]
  | all τ β ih =>
      simp only [HOFormula.subst, ih]
      exact congrArg (HOFormula.all τ) (hoFormula_subst_ext (fun v => by
        cases v with
        | vz => rfl
        | vs w => simp [liftSub, HOTerm.wk, hoTerm_subst_rename, hoTerm_rename_subst]) β)

private def sub1 {Γ : List Ty} {σ₁ : Ty} (a : HOTerm Γ σ₁) :
    ∀ {σ}, HOVar [σ₁] σ → HOTerm Γ σ
  | _, .vz => a
  | _, .vs w => nomatch w.elim0

private def sub2 {Γ : List Ty} {σ₁ σ₂ : Ty} (a : HOTerm Γ σ₁) (b : HOTerm Γ σ₂) :
    ∀ {σ}, HOVar [σ₂, σ₁] σ → HOTerm Γ σ
  | _, .vz => b
  | _, .vs .vz => a
  | _, .vs (.vs w) => nomatch w.elim0

private def sub3 {Γ : List Ty} {σ₁ σ₂ σ₃ : Ty}
    (a : HOTerm Γ σ₁) (b : HOTerm Γ σ₂) (c : HOTerm Γ σ₃) :
    ∀ {σ}, HOVar [σ₃, σ₂, σ₁] σ → HOTerm Γ σ
  | _, .vz => c
  | _, .vs .vz => b
  | _, .vs (.vs .vz) => a
  | _, .vs (.vs (.vs w)) => nomatch w.elim0

private lemma ho_open1 {Γ : List Ty} {Δ : List (HOFormula Γ)} {σ₁ : Ty}
    {φ : HOFormula [σ₁]} (h : RCA0Omega (.all σ₁ φ)) (a : HOTerm Γ σ₁) :
    HODerives TFull Δ (φ.subst (sub1 a)) := by
  have h0 := ho_rca (Γ := Γ) (Δ := Δ) h
  change HODerives TFull Δ (.all σ₁ (φ.rename (liftRen _))) at h0
  have h1 := HODerives.allE a h0
  unfold HOFormula.inst at h1
  rw [hoFormula_subst_rename] at h1
  rwa [hoFormula_subst_ext (g := sub1 a) (fun v => by
    cases v with | vz => rfl | vs w => exact nomatch w.elim0) φ] at h1

private lemma ho_open2 {Γ : List Ty} {Δ : List (HOFormula Γ)} {σ₁ σ₂ : Ty}
    {φ : HOFormula [σ₂, σ₁]} (h : RCA0Omega (.all σ₁ (.all σ₂ φ)))
    (a : HOTerm Γ σ₁) (b : HOTerm Γ σ₂) :
    HODerives TFull Δ (φ.subst (sub2 a b)) := by
  have h0 := ho_open1 (Γ := Γ) (Δ := Δ) h a
  change HODerives TFull Δ (.all σ₂ (φ.subst (liftSub (sub1 a)))) at h0
  have h1 := HODerives.allE b h0
  unfold HOFormula.inst at h1
  rw [hoFormula_subst_comp] at h1
  rwa [hoFormula_subst_ext (g := sub2 a b) (fun v => by
    cases v with
    | vz => rfl
    | vs v' => cases v' with
      | vz => exact hoTerm_inst_wk a b
      | vs w => exact nomatch w.elim0) φ] at h1

private lemma ho_open3 {Γ : List Ty} {Δ : List (HOFormula Γ)} {σ₁ σ₂ σ₃ : Ty}
    {φ : HOFormula [σ₃, σ₂, σ₁]} (h : RCA0Omega (.all σ₁ (.all σ₂ (.all σ₃ φ))))
    (a : HOTerm Γ σ₁) (b : HOTerm Γ σ₂) (c : HOTerm Γ σ₃) :
    HODerives TFull Δ (φ.subst (sub3 a b c)) := by
  have h0 := ho_open2 (Γ := Γ) (Δ := Δ) h a b
  change HODerives TFull Δ (.all σ₃ (φ.subst (liftSub (sub2 a b)))) at h0
  have h1 := HODerives.allE c h0
  unfold HOFormula.inst at h1
  rw [hoFormula_subst_comp] at h1
  rwa [hoFormula_subst_ext (g := sub3 a b c) (fun v => by
    cases v with
    | vz => rfl
    | vs v' => cases v' with
      | vz => exact hoTerm_inst_wk b c
      | vs v'' => cases v'' with
        | vz => exact hoTerm_inst_wk a c
        | vs w => exact nomatch w.elim0) φ] at h1

private lemma ho_extApp {ρ τ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (f : HOTerm Γ (.arrow ρ τ)) {a b : HOTerm Γ ρ}
    (hab : HODerives TFull Δ (hoEqTy ρ a b)) :
    HODerives TFull Δ (hoEqTy τ (.app f a) (.app f b)) := by
  have h := ho_open3 (Δ := Δ) (RCA0Omega.ext ρ τ) f a b
  simp only [HOFormula.subst, hoEqTy_subst, HOTerm.subst] at h
  exact .impE h hab

private lemma ho_appCong {ρ τ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    {f g : HOTerm Γ (.arrow ρ τ)} {a b : HOTerm Γ ρ}
    (hfg : HODerives TFull Δ (hoEqTy (.arrow ρ τ) f g)) (hab : HODerives TFull Δ (hoEqTy ρ a b)) :
    HODerives TFull Δ (hoEqTy τ (.app f a) (.app g b)) :=
  ho_eqTyTrans (ho_eqTyApp hfg a) (ho_extApp g hab)

private lemma ho_kBeta {ρ τ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (a : HOTerm Γ ρ) (b : HOTerm Γ τ) :
    HODerives TFull Δ (hoEqTy ρ (.app (.app (.const (.kComb ρ τ)) a) b) a) := by
  simpa only [hoEqTy_subst, HOTerm.subst, sub2] using ho_open2 (Δ := Δ) (RCA0Omega.kAx ρ τ) a b

private lemma ho_sBeta {δ ρ τ : Ty} {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (f : HOTerm Γ (.arrow δ (.arrow ρ τ))) (g : HOTerm Γ (.arrow δ ρ)) (a : HOTerm Γ δ) :
    HODerives TFull Δ
      (hoEqTy τ (.app (.app (.app (.const (.sComb δ ρ τ)) f) g) a)
                (.app (.app f a) (.app g a))) := by
  simpa only [hoEqTy_subst, HOTerm.subst, sub3] using ho_open3 (Δ := Δ) (RCA0Omega.sAx δ ρ τ) f g a

private def hoLam {Γ : List Ty} {ρ : Ty} : {τ : Ty} → HOTerm (ρ :: Γ) τ → HOTerm Γ (.arrow ρ τ)
  | _, .var .vz =>
      .app (.app (.const (.sComb ρ (.arrow ρ ρ) ρ)) (.const (.kComb ρ (.arrow ρ ρ))))
           (.const (.kComb ρ ρ))
  | _, .var (.vs v) => .app (.const (.kComb _ ρ)) (.var v)
  | _, .const c => .app (.const (.kComb _ ρ)) (.const c)
  | _, .app f a => .app (.app (.const (.sComb ρ _ _)) (hoLam f)) (hoLam a)

private lemma ho_lamBeta {Γ : List Ty} {Δ : List (HOFormula Γ)} {ρ τ : Ty}
    (t : HOTerm (ρ :: Γ) τ) (u : HOTerm Γ ρ) :
    HODerives TFull Δ (hoEqTy τ (.app (hoLam t) u) (t.subst (singleSub u))) := by
  induction t with
  | var v => cases v with
    | vz => exact ho_eqTyTrans (ho_sBeta _ _ u) (ho_kBeta u _)
    | vs w => exact ho_kBeta (.var w) u
  | const c => exact ho_kBeta (.const c) u
  | app f a ihf iha => exact ho_eqTyTrans (ho_sBeta (hoLam f) (hoLam a) u) (ho_appCong ihf iha)

private lemma ho_recZero {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (f : HOTerm Γ (.arrow .zero ty1)) (m : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (.app (.app (.app (.const .rec0) f) m) hoZero) m) :=
  ho_open2 RCA0Omega.recZero f m

private lemma ho_recSucc {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (f : HOTerm Γ (.arrow .zero ty1)) (m n : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (.app (.app (.app (.const .rec0) f) m) (hoSucc n))
                            (.app (.app f n) (.app (.app (.app (.const .rec0) f) m) n))) :=
  ho_open3 RCA0Omega.recSucc f m n

private lemma ho_openCloseAll :
    ∀ {Γ : List Ty} (ψ : HOFormula Γ) {Γ' : List Ty} {Δ : List (HOFormula Γ')}
      (θ : ∀ {σ}, HOVar Γ σ → HOTerm Γ' σ),
      HODerives TFull Δ ((closeAll ψ).rename (fun v => nomatch v.elim0)) →
      HODerives TFull Δ (ψ.subst θ)
  | [], ψ, Γ', _, θ, hd => by
      have e1 : ψ.subst θ = ψ.subst (fun v => (.var (nomatch v.elim0) : HOTerm Γ' _)) :=
        hoFormula_subst_ext (fun v => nomatch v.elim0) ψ
      have e2 : ψ.rename (fun v => (nomatch v.elim0 : HOVar Γ' _)) =
          ψ.subst (fun v => (.var (nomatch v.elim0) : HOTerm Γ' _)) := by
        have := hoFormula_subst_rename (fun v => (nomatch v.elim0 : HOVar Γ' _))
          (fun v => .var v) ψ
        rwa [hoFormula_subst_var] at this
      rwa [e1, ← e2]
  | σ :: _, ψ, _, _, θ, hd => by
      have ih := ho_openCloseAll (.all σ ψ) (fun v => θ (.vs v)) hd
      have h0 := HODerives.allE (θ .vz) ih
      change HODerives TFull _ ((ψ.subst (liftSub fun v => θ (.vs v))).subst (singleSub (θ .vz))) at h0
      rw [hoFormula_subst_comp] at h0
      rwa [hoFormula_subst_ext (fun v => by
        cases v with | vz => rfl | vs w => exact hoTerm_inst_wk (θ (.vs w)) (θ .vz)) ψ] at h0

private lemma ho_qfInd {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (φ : HOFormula (.zero :: Γ)) (hqf : φ.IsQF)
    (h0 : HODerives TFull Δ (φ.inst hoZero))
    (hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub))
    (u : HOTerm Γ .zero) : HODerives TFull Δ (φ.inst u) := by
  have hax := ho_openCloseAll _ (fun v => .var v) (ho_rca (Γ := Γ) (Δ := Δ) (RCA0Omega.qfInd φ hqf))
  rw [hoFormula_subst_var] at hax
  exact .allE u (.impE (.impE hax h0) (.allI (.impI hs)))

/-- Branching term `hoIfZero c a b`: returns `a` if `c = 0` and `b` if `c = n + 1`. -/
private def hoIfZero {Γ : List Ty} (c a b : HOTerm Γ .zero) : HOTerm Γ .zero :=
  let step : HOTerm Γ (.arrow .zero ty1) :=
    .app (.const (.kComb ty1 .zero)) (.app (.const (.kComb .zero .zero)) b)
  .app (.app (.app (.const .rec0) step) a) c

private lemma ho_ifZero_zero {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoIfZero hoZero a b) a) :=
  ho_recZero _ a

private lemma ho_ifZero_succ {Γ : List Ty} {Δ : List (HOFormula Γ)} (n a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoIfZero (hoSucc n) a b) b) := by
  refine ho_eqTrans (ho_recSucc _ a n) ?_
  refine ho_eqTrans (ho_eqTyApp (ho_kBeta (.app (.const (.kComb .zero .zero)) b) n) _) (ho_kBeta b _)

private lemma ho_oneNeZero {Γ : List Ty} {Δ : List (HOFormula Γ)} :
    HODerives TFull Δ (hoNot (.eq0 hoOne hoZero)) := by
  -- `0 + 1 ≠ 0` by `succNeZero`, and `0 + 1 = 1`? Wait: `0 + 0 = 0`, `0 + (0 + 1) = (0 + 0) + 1 = 0 + 1`;
  -- prove `∀ x, 0 + x = x`? Even simpler: `x = 0 + 1` has `1 = 0 → 0 + 1 = 0 + 0 = 0`, contradiction!
  refine .impI ?_
  have h10 : HODerives TFull (.eq0 hoOne hoZero :: Δ) (.eq0 hoOne hoZero) :=
    .hyp List.mem_cons_self
  have hadd0 : HODerives TFull (.eq0 hoOne hoZero :: Δ) (.eq0 (hoAdd hoZero hoZero) hoZero) :=
    ho_open1 RCA0Omega.addZero hoZero
  have h01 : HODerives TFull (.eq0 hoOne hoZero :: Δ) (.eq0 (hoSucc hoZero) (hoAdd hoZero hoZero)) := by
    have := HODerives.eqSubst (.eq0 (hoSucc hoZero) (hoAdd hoZero (.var .vz))) h10 (.eqRefl _)
    simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoSucc, hoAdd, hoZero, hoOne]
      using this
  have hsnz : HODerives TFull (.eq0 hoOne hoZero :: Δ) (hoNot (.eq0 (hoSucc hoZero) hoZero)) :=
    ho_open1 RCA0Omega.succNeZero hoZero
  exact .impE hsnz (ho_eqTrans h01 hadd0)

/-- Zero-or-nonzero dichotomy for `hoIfZero`: `hoIfZero c a b` equals `a` (if `c = 0`) and `b`
(if `c ≠ 0`), derived directly by `ho_qfInd` on `c`! -/
private lemma ho_ifZero_of_eq {Γ : List Ty} {Δ : List (HOFormula Γ)} {c a b : HOTerm Γ .zero}
    (hc : HODerives TFull Δ (.eq0 c hoZero)) :
    HODerives TFull Δ (.eq0 (hoIfZero c a b) a) := by
  have h0 := HODerives.eqSubst (.eq0 (hoIfZero (.var .vz) a.wk b.wk) a.wk) (ho_eqSymm hc)
    (by simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoIfZero, hoZero,
      hoTerm_inst_wk] using ho_ifZero_zero a b)
  simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoIfZero, hoTerm_inst_wk] using h0

private lemma ho_ifZero_of_ne {Γ : List Ty} {Δ : List (HOFormula Γ)} {c a b : HOTerm Γ .zero}
    (hc : HODerives TFull Δ (hoNot (.eq0 c hoZero))) :
    HODerives TFull Δ (.eq0 (hoIfZero c a b) b) := by
  let φ : HOFormula (.zero :: Γ) :=
    .imp (hoNot (.eq0 (.var .vz) hoZero)) (.eq0 (hoIfZero (.var .vz) a.wk b.wk) b.wk)
  have hqf : φ.IsQF := ⟨⟨True.intro, True.intro⟩, True.intro⟩
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    change HODerives TFull Δ (.imp (hoNot (.eq0 hoZero hoZero)) _)
    exact .impI (ho_exfalso (.impE (.hyp List.mem_cons_self) (.eqRefl hoZero)))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    have hsucc : HODerives TFull (φ :: Δ.map HOFormula.wk)
        (.eq0 (hoIfZero (hoSucc (.var .vz)) a.wk b.wk) b.wk) := ho_ifZero_succ _ _ _
    have e : φ.subst succTopSub = .imp (hoNot (.eq0 (hoSucc (.var .vz)) hoZero))
        (.eq0 (hoIfZero (hoSucc (.var .vz)) a.wk b.wk) b.wk) := by
      simp [φ, HOFormula.subst, hoNot, HOTerm.subst, succTopSub, hoIfZero, hoZero,
        HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
    rw [e]; exact .impI (ho_wk1 hsucc)
  have hu := ho_qfInd φ hqf h0 hs c
  have eu : φ.inst c = .imp (hoNot (.eq0 c hoZero)) (.eq0 (hoIfZero c a b) b) := by
    simp [φ, HOFormula.inst, HOFormula.subst, hoNot, HOTerm.subst, singleSub, hoIfZero, hoZero,
      hoTerm_inst_wk]
  rw [eu] at hu; exact .impE hu hc

private lemma ho_ifZero_dichot {Γ : List Ty} {Δ : List (HOFormula Γ)} (c : HOTerm Γ .zero) :
    HODerives TFull Δ (hoOr (.eq0 (hoIfZero c hoZero hoOne) hoZero)
                            (.eq0 (hoIfZero c hoZero hoOne) hoOne)) :=
  ho_byCases (φ := .eq0 c hoZero)
    (ho_orIL (ho_ifZero_of_eq (.hyp List.mem_cons_self)))
    (ho_orIR (ho_ifZero_of_ne (.hyp List.mem_cons_self)))

/-- Using Kleene's functional `E : ty2` satisfying `∀ f^1, E f = 0 ↔ ∃ n^0, f n = 0`, we decide
`s =_0 t` and `s <_0 t` AND universal quantification `∀ n^0` WITHOUT even defining `sub`!!
Wait: `hoNotT c := hoIfZero c hoOne hoZero` (`= 0 ↔ c ≠ 0`),
`hoImpT c₁ c₂ := hoIfZero c₁ c₂ hoZero` (`= 0 ↔ (c₁ = 0 → c₂ = 0)`),
`hoAllT E c := hoNotT (E (hoLam (hoNotT c)))` (`= 0 ↔ ∀ n, c[n] = 0`),
`s <_0 t` decided by `R_0` truncated subtraction `hoSub (hoSucc s) t = 0`! -/
private def hoPred {Γ : List Ty} (n : HOTerm Γ .zero) : HOTerm Γ .zero :=
  .app (.app (.app (.const .rec0) (.const (.kComb .zero .zero))) hoZero) n

private def hoSub {Γ : List Ty} (a b : HOTerm Γ .zero) : HOTerm Γ .zero :=
  let step : HOTerm Γ (.arrow .zero ty1) :=
    .app (.const (.kComb ty1 .zero)) (hoLam (hoPred (.var .vz)))
  .app (.app (.app (.const .rec0) step) a) b

private lemma hoSub_subst {Γ Δ : List Ty} (θ : ∀ {σ}, HOVar Γ σ → HOTerm Δ σ)
    (a b : HOTerm Γ .zero) : (hoSub a b).subst θ = hoSub (a.subst θ) (b.subst θ) := rfl

private lemma ho_pred_zero {Γ : List Ty} {Δ : List (HOFormula Γ)} :
    HODerives TFull Δ (.eq0 (hoPred hoZero) hoZero) := ho_recZero _ hoZero

private lemma ho_pred_succ {Γ : List Ty} {Δ : List (HOFormula Γ)} (n : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoPred (hoSucc n)) n) :=
  ho_eqTrans (ho_recSucc _ hoZero n) (ho_kBeta n _)

private lemma ho_sub_zero {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoSub a hoZero) a) := ho_recZero _ a

private lemma ho_sub_succ {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoSub a (hoSucc b)) (hoPred (hoSub a b))) := by
  refine ho_eqTrans (ho_recSucc _ a b) ?_
  refine ho_eqTrans (ho_eqTyApp (ho_kBeta (hoLam (hoPred (.var .vz))) b) _) ?_
  exact ho_lamBeta (hoPred (.var .vz)) (hoSub a b)

private lemma ho_ltSucc_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.lt0 a (hoSucc b)) (hoLe0 a b)) :=
  ho_open2 RCA0Omega.ltSucc a b

private lemma ho_notLtZero {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (hoNot (.lt0 a hoZero)) :=
  ho_open1 RCA0Omega.notLtZero a

private lemma ho_succNeZero {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (hoNot (.eq0 (hoSucc a) hoZero)) :=
  ho_open1 RCA0Omega.succNeZero a

private lemma ho_pred_eq_zero_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (x : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoPred x) hoZero) (hoOr (.eq0 x hoZero) (.eq0 x (hoSucc hoZero)))) := by
  let φ : HOFormula (.zero :: Γ) :=
    hoIff (.eq0 (hoPred (.var .vz)) hoZero)
          (hoOr (.eq0 (.var .vz) hoZero) (.eq0 (.var .vz) (hoSucc hoZero)))
  have hqf : φ.IsQF := (by simp only [φ, hoIff, hoAnd, hoOr, hoNot, HOFormula.IsQF, and_self])
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    change HODerives TFull Δ (hoIff (.eq0 (hoPred hoZero) hoZero)
      (hoOr (.eq0 hoZero hoZero) (.eq0 hoZero (hoSucc hoZero))))
    exact ho_andI (.impI (ho_orIL (.eqRefl hoZero))) (.impI (ho_wk1 ho_pred_zero))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    change HODerives TFull _ (hoIff (.eq0 (hoPred (hoSucc (.var .vz))) hoZero)
      (hoOr (.eq0 (hoSucc (.var .vz)) hoZero) (.eq0 (hoSucc (.var .vz)) (hoSucc hoZero))))
    refine ho_andI (.impI ?_) (.impI ?_)
    · have hz := ho_eqTrans (ho_eqSymm (ho_pred_succ (.var .vz)))
        (HODerives.hyp List.mem_cons_self :
          HODerives TFull (.eq0 (hoPred (hoSucc (.var .vz))) hoZero :: φ :: Δ.map HOFormula.wk) _)
      have hsz : HODerives TFull (.eq0 (hoPred (hoSucc (.var .vz))) hoZero :: φ :: Δ.map HOFormula.wk) (.eq0 (hoSucc (.var .vz)) (hoSucc hoZero)) := by
        have := HODerives.eqSubst (.eq0 (hoSucc (.var (.vs .vz))) (hoSucc (.var .vz))) hz
          (.eqRefl (hoSucc (.var .vz)))
        simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoSucc, hoAdd, hoOne]
          using this
      exact ho_orIR hsz
    · refine ho_orE (.hyp List.mem_cons_self)
        (ho_exfalso (.impE (ho_succNeZero _) (.hyp List.mem_cons_self))) ?_
      exact ho_eqTrans (ho_pred_succ (.var .vz))
        (.impE (ho_open2 RCA0Omega.succInj (.var .vz) hoZero) (.hyp List.mem_cons_self))
  exact ho_qfInd φ hqf h0 hs x

private lemma ho_eqCong1 {Γ : List Ty} {Δ : List (HOFormula Γ)}
    (F : HOTerm (.zero :: Γ) .zero) {a b : HOTerm Γ .zero}
    (hab : HODerives TFull Δ (.eq0 a b)) :
    HODerives TFull Δ (.eq0 (F.subst (singleSub a)) (F.subst (singleSub b))) := by
  have hr : HODerives TFull Δ
      ((HOFormula.eq0 (F.subst (singleSub a)).wk F).inst a) := by
    simp only [HOFormula.inst, HOFormula.subst, hoTerm_inst_wk]
    exact .eqRefl _
  have hs := HODerives.eqSubst (.eq0 (F.subst (singleSub a)).wk F) hab hr
  simpa only [HOFormula.inst, HOFormula.subst, hoTerm_inst_wk] using hs

private lemma ho_succCong {Γ : List Ty} {Δ : List (HOFormula Γ)} {a b : HOTerm Γ .zero}
    (h : HODerives TFull Δ (.eq0 a b)) : HODerives TFull Δ (.eq0 (hoSucc a) (hoSucc b)) :=
  ho_eqCong1 (hoSucc (.var .vz)) h

private lemma ho_predCong {Γ : List Ty} {Δ : List (HOFormula Γ)} {a b : HOTerm Γ .zero}
    (h : HODerives TFull Δ (.eq0 a b)) : HODerives TFull Δ (.eq0 (hoPred a) (hoPred b)) :=
  ho_eqCong1 (hoPred (.var .vz)) h

private lemma ho_addCongR {Γ : List Ty} {Δ : List (HOFormula Γ)} (c : HOTerm Γ .zero)
    {a b : HOTerm Γ .zero} (h : HODerives TFull Δ (.eq0 a b)) :
    HODerives TFull Δ (.eq0 (hoAdd c a) (hoAdd c b)) := by
  simpa only [hoAdd, HOTerm.subst, singleSub, hoTerm_inst_wk] using
    ho_eqCong1 (hoAdd c.wk (.var .vz)) h

private lemma ho_subCongL {Γ : List Ty} {Δ : List (HOFormula Γ)} {a b : HOTerm Γ .zero}
    (c : HOTerm Γ .zero) (h : HODerives TFull Δ (.eq0 a b)) :
    HODerives TFull Δ (.eq0 (hoSub a c) (hoSub b c)) := by
  simpa only [hoSub, hoLam, hoPred, hoZero, HOTerm.subst, singleSub, hoTerm_inst_wk] using
    ho_eqCong1 (hoSub (.var .vz) c.wk) h

private lemma ho_succInj {Γ : List Ty} {Δ : List (HOFormula Γ)} {a b : HOTerm Γ .zero}
    (h : HODerives TFull Δ (.eq0 (hoSucc a) (hoSucc b))) : HODerives TFull Δ (.eq0 a b) :=
  .impE (ho_open2 RCA0Omega.succInj a b) h

private lemma ho_addZero {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoAdd a hoZero) a) :=
  ho_open1 RCA0Omega.addZero a

private lemma ho_addSucc {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoAdd a (hoSucc b)) (hoSucc (hoAdd a b))) :=
  ho_open2 RCA0Omega.addSucc a b

private lemma ho_zeroAdd {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoAdd hoZero a) a) :=
  ho_qfInd (.eq0 (hoAdd hoZero (.var .vz)) (.var .vz) : HOFormula (.zero :: Γ)) trivial (ho_addZero hoZero)
    (ho_eqTrans (ho_addSucc hoZero (.var .vz)) (ho_succCong (.hyp List.mem_cons_self))) a

private lemma ho_succAdd {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoAdd (hoSucc a) b) (hoSucc (hoAdd a b))) := by
  let φ : HOFormula (.zero :: Γ) := .eq0 (hoAdd (hoSucc a.wk) (.var .vz)) (hoSucc (hoAdd a.wk (.var .vz)))
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    simp only [φ, HOFormula.inst, HOFormula.subst, hoAdd, hoSucc, hoZero, hoOne, HOTerm.subst,
      singleSub, hoTerm_inst_wk]
    exact ho_eqTrans (ho_addZero (hoSucc a)) (ho_eqSymm (ho_succCong (ho_addZero a)))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    have e : φ.subst succTopSub =
        .eq0 (hoAdd (hoSucc a.wk) (hoSucc (.var .vz))) (hoSucc (hoAdd a.wk (hoSucc (.var .vz)))) := by
      simp [φ, HOFormula.subst, hoAdd, hoSucc, hoOne, HOTerm.subst, succTopSub, HOTerm.wk,
        hoTerm_subst_rename, hoTerm_subst_vs]
    rw [e]
    exact ho_eqTrans (ho_addSucc (hoSucc a.wk) (.var .vz))
      (ho_succCong (ho_eqTrans (.hyp List.mem_cons_self) (ho_eqSymm (ho_addSucc a.wk (.var .vz)))))
  have hu := ho_qfInd φ trivial h0 hs b
  simpa [φ, HOFormula.inst, HOFormula.subst, hoAdd, hoSucc, hoOne, HOTerm.subst, singleSub,
    hoTerm_inst_wk] using hu

private lemma ho_succPred {Γ : List Ty} {Δ : List (HOFormula Γ)} {d : HOTerm Γ .zero}
    (hd : HODerives TFull Δ (hoNot (.eq0 d hoZero))) :
    HODerives TFull Δ (.eq0 d (hoSucc (hoPred d))) := by
  let φ : HOFormula (.zero :: Γ) :=
    .imp (hoNot (.eq0 (.var .vz) hoZero)) (.eq0 (.var .vz) (hoSucc (hoPred (.var .vz))))
  have h0 : HODerives TFull Δ (φ.inst hoZero) :=
    .impI (ho_exfalso (.impE (.hyp List.mem_cons_self) (.eqRefl hoZero)))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    change HODerives TFull _ (.imp (hoNot (.eq0 (hoSucc (.var .vz)) hoZero))
      (.eq0 (hoSucc (.var .vz)) (hoSucc (hoPred (hoSucc (.var .vz))))))
    exact .impI (ho_eqSymm (ho_succCong (ho_pred_succ (.var .vz))))
  exact .impE (ho_qfInd φ (⟨⟨True.intro, True.intro⟩, True.intro⟩) h0 hs d) hd

private lemma ho_sub_succ_succ {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoSub (hoSucc a) (hoSucc b)) (hoSub a b)) := by
  let φ : HOFormula (.zero :: Γ) :=
    .eq0 (hoSub (hoSucc a.wk) (hoSucc (.var .vz))) (hoSub a.wk (.var .vz))
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    simp only [φ, HOFormula.inst, HOFormula.subst, hoSub_subst, hoSucc, hoAdd, hoOne, hoZero,
      HOTerm.subst, singleSub, hoTerm_inst_wk]
    exact ho_eqTrans (ho_sub_succ (hoSucc a) hoZero)
      (ho_eqTrans (ho_predCong (ho_sub_zero (hoSucc a)))
        (ho_eqTrans (ho_pred_succ a) (ho_eqSymm (ho_sub_zero a))))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    have e : φ.subst succTopSub =
        .eq0 (hoSub (hoSucc a.wk) (hoSucc (hoSucc (.var .vz)))) (hoSub a.wk (hoSucc (.var .vz))) := by
      simp [φ, HOFormula.subst, hoSub_subst, hoSucc, hoAdd, hoOne, HOTerm.subst, succTopSub,
        HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
    rw [e]
    exact ho_eqTrans (ho_sub_succ (hoSucc a.wk) (hoSucc (.var .vz)))
      (ho_eqTrans (ho_predCong (.hyp List.mem_cons_self))
        (ho_eqSymm (ho_sub_succ a.wk (.var .vz))))
  have hu := ho_qfInd φ trivial h0 hs b
  simpa [φ, HOFormula.inst, HOFormula.subst, hoSub_subst, hoSucc, hoAdd, hoOne, HOTerm.subst,
    singleSub, hoTerm_inst_wk] using hu

private lemma ho_sub_self {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoSub a a) hoZero) :=
  ho_qfInd (.eq0 (hoSub (.var .vz) (.var .vz)) hoZero : HOFormula (.zero :: Γ)) trivial (ho_sub_zero hoZero)
    (ho_eqTrans (ho_sub_succ_succ (.var .vz) (.var .vz)) (.hyp List.mem_cons_self)) a

private lemma ho_sub_succ_self {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (.eq0 (hoSub (hoSucc a) a) (hoSucc hoZero)) :=
  ho_qfInd (.eq0 (hoSub (hoSucc (.var .vz)) (.var .vz)) (hoSucc hoZero) : HOFormula (.zero :: Γ)) trivial
    (ho_sub_zero (hoSucc hoZero))
    (ho_eqTrans (ho_sub_succ_succ (hoSucc (.var .vz)) (.var .vz)) (.hyp List.mem_cons_self)) a

private lemma ho_add_sub {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoOr (.eq0 (hoSub a b) hoZero) (.eq0 a (hoAdd b (hoSub a b)))) := by
  let φ : HOFormula (.zero :: Γ) :=
    hoOr (.eq0 (hoSub a.wk (.var .vz)) hoZero) (.eq0 a.wk (hoAdd (.var .vz) (hoSub a.wk (.var .vz))))
  have hqf : φ.IsQF := ⟨⟨True.intro, True.intro⟩, True.intro⟩
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    simp only [φ, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoAdd, hoZero,
      HOTerm.subst, singleSub, hoTerm_inst_wk]
    exact ho_orIR (ho_eqSymm (ho_eqTrans (ho_addCongR hoZero (ho_sub_zero a)) (ho_zeroAdd a)))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    have e : φ.subst succTopSub =
        hoOr (.eq0 (hoSub a.wk (hoSucc (.var .vz))) hoZero)
             (.eq0 a.wk (hoAdd (hoSucc (.var .vz)) (hoSub a.wk (hoSucc (.var .vz))))) := by
      simp [φ, hoOr, hoNot, HOFormula.subst, hoSub_subst, hoAdd, hoSucc, hoOne, hoZero,
        HOTerm.subst, succTopSub, HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
    rw [e]
    let d : HOTerm (.zero :: Γ) .zero := hoSub a.wk (.var .vz)
    let sb : HOTerm (.zero :: Γ) .zero := hoSub a.wk (hoSucc (.var .vz))
    refine ho_orE (.hyp List.mem_cons_self)
      (ho_orIL (ho_eqTrans (ho_sub_succ a.wk (.var .vz))
        (ho_eqTrans (ho_predCong (.hyp List.mem_cons_self)) ho_pred_zero))) ?_
    refine ho_byCases (φ := .eq0 d hoZero)
      (ho_orIL (ho_eqTrans (ho_sub_succ a.wk (.var .vz))
        (ho_eqTrans (ho_predCong (.hyp List.mem_cons_self)) ho_pred_zero))) ?_
    let Δ₂ : List (HOFormula (.zero :: Γ)) :=
      hoNot (.eq0 d hoZero) :: .eq0 a.wk (hoAdd (.var .vz) d) :: φ :: Δ.map HOFormula.wk
    have heqa : HODerives TFull Δ₂ (.eq0 a.wk (hoAdd (.var .vz) d)) :=
      .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hdp : HODerives TFull Δ₂ (.eq0 d (hoSucc (hoPred d))) :=
      ho_succPred (.hyp List.mem_cons_self)
    have e1 := ho_eqTrans heqa (ho_addCongR (.var .vz) hdp)
    have e2 := ho_eqTrans e1 (ho_addSucc (.var .vz) (hoPred d))
    have e3 := ho_eqTrans e2 (ho_eqSymm (ho_succAdd (.var .vz) (hoPred d)))
    have e4 := ho_eqTrans e3
      (ho_addCongR (hoSucc (.var .vz)) (ho_eqSymm (ho_sub_succ a.wk (.var .vz))))
    exact ho_orIR e4
  have hu := ho_qfInd φ hqf h0 hs b
  simpa [φ, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoAdd, hoZero,
    HOTerm.subst, singleSub, hoTerm_inst_wk] using hu

private lemma ho_sub_eq_zero_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoSub a b) hoZero) (hoLe0 a b)) := by
  refine ho_andI ?_ ?_
  · let φ : HOFormula (.zero :: Γ) := .imp (.eq0 (hoSub a.wk (.var .vz)) hoZero) (hoLe0 a.wk (.var .vz))
    have h0 : HODerives TFull Δ (φ.inst hoZero) := by
      simp only [φ, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoZero,
        HOTerm.subst, singleSub, hoTerm_inst_wk]
      exact .impI (ho_orIR (ho_eqTrans (ho_eqSymm (ho_sub_zero a)) (.hyp List.mem_cons_self)))
    have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
      have e : φ.subst succTopSub =
          .imp (.eq0 (hoSub a.wk (hoSucc (.var .vz))) hoZero) (hoLe0 a.wk (hoSucc (.var .vz))) := by
        simp [φ, hoLe0, hoOr, hoNot, HOFormula.subst, hoSub_subst, hoSucc, hoAdd, hoOne, hoZero,
          HOTerm.subst, succTopSub, HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
      rw [e]; refine .impI ?_
      let Δ₁ : List (HOFormula (.zero :: Γ)) :=
        .eq0 (hoSub a.wk (hoSucc (.var .vz))) hoZero :: φ :: Δ.map HOFormula.wk
      have hp0 : HODerives TFull Δ₁ (.eq0 (hoPred (hoSub a.wk (.var .vz))) hoZero) :=
        ho_eqTrans (ho_eqSymm (ho_sub_succ a.wk (.var .vz))) (.hyp List.mem_cons_self)
      have hor := HODerives.impE (ho_andEL (ho_pred_eq_zero_iff (hoSub a.wk (.var .vz)))) hp0
      refine ho_orE hor ?_ ?_
      · have hle : HODerives TFull (.eq0 (hoSub a.wk (.var .vz)) hoZero :: Δ₁) (hoLe0 a.wk (.var .vz)) :=
          .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (.hyp List.mem_cons_self)
        exact ho_orIL (.impE (ho_andER (ho_ltSucc_iff a.wk (.var .vz))) hle)
      · have hd1 : HODerives TFull (.eq0 (hoSub a.wk (.var .vz)) (hoSucc hoZero) :: Δ₁)
            (.eq0 (hoSub a.wk (.var .vz)) (hoSucc hoZero)) := .hyp List.mem_cons_self
        refine ho_orE (ho_add_sub a.wk (.var .vz))
          (ho_exfalso (.impE (ho_succNeZero hoZero)
            (ho_eqTrans (ho_eqSymm (ho_wk1 hd1)) (.hyp List.mem_cons_self)))) ?_
        have e1 := ho_eqTrans (s := a.wk) (.hyp List.mem_cons_self) (ho_addCongR (.var .vz) (ho_wk1 hd1))
        have e2 := ho_eqTrans e1 (ho_eqTrans (ho_addSucc (.var .vz) hoZero)
          (ho_succCong (ho_addZero (.var .vz))))
        exact ho_orIR e2
    have hu := ho_qfInd φ ((by simp only [φ, hoLe0, hoOr, hoNot, HOFormula.IsQF, and_self])) h0 hs b
    simpa [φ, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoZero,
      HOTerm.subst, singleSub, hoTerm_inst_wk] using hu
  · let φ : HOFormula (.zero :: Γ) := .imp (hoLe0 a.wk (.var .vz)) (.eq0 (hoSub a.wk (.var .vz)) hoZero)
    have h0 : HODerives TFull Δ (φ.inst hoZero) := by
      simp only [φ, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoZero,
        HOTerm.subst, singleSub, hoTerm_inst_wk]
      exact .impI (ho_orE (.hyp List.mem_cons_self)
        (ho_exfalso (.impE (ho_notLtZero a) (.hyp List.mem_cons_self)))
        (ho_eqTrans (ho_sub_zero a) (.hyp List.mem_cons_self)))
    have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
      have e : φ.subst succTopSub =
          .imp (hoLe0 a.wk (hoSucc (.var .vz))) (.eq0 (hoSub a.wk (hoSucc (.var .vz))) hoZero) := by
        simp [φ, hoLe0, hoOr, hoNot, HOFormula.subst, hoSub_subst, hoSucc, hoAdd, hoOne, hoZero,
          HOTerm.subst, succTopSub, HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
      rw [e]; refine .impI (ho_orE (.hyp List.mem_cons_self) ?_ ?_)
      · have hle := HODerives.impE (ho_andEL (ho_ltSucc_iff a.wk (.var .vz)))
          (HODerives.hyp List.mem_cons_self :
            HODerives TFull (.lt0 a.wk (hoSucc (.var .vz)) :: hoLe0 a.wk (hoSucc (.var .vz)) :: φ :: Δ.map HOFormula.wk) _)
        have hsz := HODerives.impE
          (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hle
        exact ho_eqTrans (ho_sub_succ a.wk (.var .vz))
          (ho_eqTrans (ho_predCong hsz) ho_pred_zero)
      · exact ho_eqTrans (ho_subCongL (a := a.wk) (b := hoSucc (.var .vz)) (hoSucc (.var .vz)) (.hyp List.mem_cons_self))
          (ho_sub_self (hoSucc (.var .vz)))
    have hu := ho_qfInd φ ((by simp only [φ, hoLe0, hoOr, hoNot, HOFormula.IsQF, and_self])) h0 hs b
    simpa [φ, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSub_subst, hoZero,
      HOTerm.subst, singleSub, hoTerm_inst_wk] using hu

private lemma ho_lt_iff_succ_le {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.lt0 a b) (hoLe0 (hoSucc a) b)) := by
  let φ : HOFormula (.zero :: Γ) := hoIff (.lt0 a.wk (.var .vz)) (hoLe0 (hoSucc a.wk) (.var .vz))
  have hqf : φ.IsQF := (by simp only [φ, hoIff, hoAnd, hoLe0, hoOr, hoNot, HOFormula.IsQF, and_self])
  have h0 : HODerives TFull Δ (φ.inst hoZero) := by
    simp only [φ, hoIff, hoAnd, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSucc,
      hoAdd, hoOne, hoZero, HOTerm.subst, singleSub, hoTerm_inst_wk]
    exact ho_andI (.impI (ho_exfalso (.impE (ho_notLtZero a) (.hyp List.mem_cons_self))))
      (.impI (ho_orE (.hyp List.mem_cons_self)
        (ho_exfalso (.impE (ho_notLtZero (hoSucc a)) (.hyp List.mem_cons_self)))
        (ho_exfalso (.impE (ho_succNeZero a) (.hyp List.mem_cons_self)))))
  have hs : HODerives TFull (φ :: Δ.map HOFormula.wk) (φ.subst succTopSub) := by
    have e : φ.subst succTopSub =
        hoIff (.lt0 a.wk (hoSucc (.var .vz))) (hoLe0 (hoSucc a.wk) (hoSucc (.var .vz))) := by
      simp [φ, hoIff, hoAnd, hoLe0, hoOr, hoNot, HOFormula.subst, hoSucc, hoAdd, hoOne,
        HOTerm.subst, succTopSub, HOTerm.wk, hoTerm_subst_rename, hoTerm_subst_vs]
    rw [e]; refine ho_andI (.impI ?_) (.impI ?_)
    · let Δ₁ : List (HOFormula (.zero :: Γ)) :=
        .lt0 a.wk (hoSucc (.var .vz)) :: φ :: Δ.map HOFormula.wk
      have hle : HODerives TFull Δ₁ (hoLe0 a.wk (.var .vz)) :=
        .impE (ho_andEL (ho_ltSucc_iff a.wk (.var .vz))) (.hyp List.mem_cons_self)
      refine ho_orE hle ?_ (ho_orIR (ho_succCong (.hyp List.mem_cons_self)))
      have hih : HODerives TFull (.lt0 a.wk (.var .vz) :: Δ₁) φ :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hsle := HODerives.impE (ho_andEL hih) (.hyp List.mem_cons_self)
      exact ho_orIL (.impE (ho_andER (ho_ltSucc_iff (hoSucc a.wk) (.var .vz))) hsle)
    · refine ho_orE (.hyp List.mem_cons_self) ?_
        (.impE (ho_andER (ho_ltSucc_iff a.wk (.var .vz)))
          (ho_orIR (ho_succInj (.hyp List.mem_cons_self))))
      let Δ₂ : List (HOFormula (.zero :: Γ)) :=
        .lt0 (hoSucc a.wk) (hoSucc (.var .vz)) :: hoLe0 (hoSucc a.wk) (hoSucc (.var .vz)) :: φ :: Δ.map HOFormula.wk
      have hsle : HODerives TFull Δ₂ (hoLe0 (hoSucc a.wk) (.var .vz)) :=
        .impE (ho_andEL (ho_ltSucc_iff (hoSucc a.wk) (.var .vz))) (.hyp List.mem_cons_self)
      have hih : HODerives TFull Δ₂ φ :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hlt := HODerives.impE (ho_andER hih) hsle
      exact .impE (ho_andER (ho_ltSucc_iff a.wk (.var .vz))) (ho_orIL hlt)
  have hu := ho_qfInd φ hqf h0 hs b
  simpa [φ, hoIff, hoAnd, hoLe0, hoOr, hoNot, HOFormula.inst, HOFormula.subst, hoSucc, hoAdd,
    hoOne, HOTerm.subst, singleSub, hoTerm_inst_wk] using hu

private lemma ho_lt_irrefl {Γ : List Ty} {Δ : List (HOFormula Γ)} (a : HOTerm Γ .zero) :
    HODerives TFull Δ (hoNot (.lt0 a a)) := by
  refine .impI ?_
  have h1 := HODerives.impE (ho_andEL (ho_lt_iff_succ_le a a)) (HODerives.hyp List.mem_cons_self : HODerives TFull (.lt0 a a :: Δ) _)
  have h2 := HODerives.impE (ho_andER (ho_sub_eq_zero_iff (hoSucc a) a)) h1
  exact .impE (ho_succNeZero hoZero) (ho_eqTrans (ho_eqSymm (ho_sub_succ_self a)) h2)

/-! #### Boolean + quantifier term combinators for arithmetical comprehension via `(∃^2)` -/

private def isEx2 {Γ : List Ty} (E : HOTerm Γ ty2) : HOFormula Γ :=
  .all ty1 (hoIff (.eq0 (.app E.wk (.var .vz)) hoZero)
                  (hoEx .zero (.eq0 (.app (.var (.vs .vz)) (.var .vz)) hoZero)))

private def hoNotT {Γ : List Ty} (c : HOTerm Γ .zero) : HOTerm Γ .zero :=
  hoIfZero c hoOne hoZero

private def hoImpT {Γ : List Ty} (c₁ c₂ : HOTerm Γ .zero) : HOTerm Γ .zero :=
  hoIfZero c₁ c₂ hoZero

private def hoAndT {Γ : List Ty} (c₁ c₂ : HOTerm Γ .zero) : HOTerm Γ .zero :=
  hoNotT (hoImpT c₁ (hoNotT c₂))

private def hoLtT {Γ : List Ty} (a b : HOTerm Γ .zero) : HOTerm Γ .zero :=
  hoSub (hoSucc a) b

private def hoEqT {Γ : List Ty} (a b : HOTerm Γ .zero) : HOTerm Γ .zero :=
  hoAndT (hoSub a b) (hoNotT (hoLtT a b))

private def hoAllT {Γ : List Ty} (E : HOTerm Γ ty2) (body : HOTerm (.zero :: Γ) .zero) :
    HOTerm Γ .zero :=
  hoNotT (.app E (hoLam (hoNotT body)))

private lemma ho_notT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (c : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoNotT c) hoZero) (hoNot (.eq0 c hoZero))) :=
  ho_andI
    (.impI (.impI (.impE ho_oneNeZero
      (ho_eqTrans (ho_eqSymm (ho_ifZero_of_eq (.hyp List.mem_cons_self)))
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (.impI (ho_ifZero_of_ne (.hyp List.mem_cons_self)))

private lemma ho_impT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (c₁ c₂ : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoImpT c₁ c₂) hoZero)
                             (.imp (.eq0 c₁ hoZero) (.eq0 c₂ hoZero))) :=
  ho_andI
    (.impI (.impI (ho_eqTrans (ho_eqSymm (ho_ifZero_of_eq (.hyp List.mem_cons_self)))
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (.impI (ho_byCases (φ := .eq0 c₁ hoZero)
      (ho_eqTrans (ho_ifZero_of_eq (.hyp List.mem_cons_self))
        (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self)))
      (ho_ifZero_of_ne (.hyp List.mem_cons_self))))

private lemma ho_iff_trans {Γ : List Ty} {Δ : List (HOFormula Γ)} {α β γ : HOFormula Γ}
    (h1 : HODerives TFull Δ (hoIff α β)) (h2 : HODerives TFull Δ (hoIff β γ)) :
    HODerives TFull Δ (hoIff α γ) :=
  ho_andI (.impI (.impE (ho_wk1 (ho_andEL h2)) (.impE (ho_wk1 (ho_andEL h1)) (.hyp List.mem_cons_self))))
          (.impI (.impE (ho_wk1 (ho_andER h1)) (.impE (ho_wk1 (ho_andER h2)) (.hyp List.mem_cons_self))))

private lemma ho_iff_imp {Γ : List Ty} {Δ : List (HOFormula Γ)} {α₁ β₁ α₂ β₂ : HOFormula Γ}
    (h1 : HODerives TFull Δ (hoIff α₁ β₁)) (h2 : HODerives TFull Δ (hoIff α₂ β₂)) :
    HODerives TFull Δ (hoIff (.imp α₁ α₂) (.imp β₁ β₂)) :=
  ho_andI
    (.impI (.impI (.impE (ho_wk1 (ho_wk1 (ho_andEL h2)))
      (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.impE (ho_wk1 (ho_wk1 (ho_andER h1))) (.hyp List.mem_cons_self))))))
    (.impI (.impI (.impE (ho_wk1 (ho_wk1 (ho_andER h2)))
      (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.impE (ho_wk1 (ho_wk1 (ho_andEL h1))) (.hyp List.mem_cons_self))))))

private lemma ho_ltT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoLtT a b) hoZero) (.lt0 a b)) :=
  ho_iff_trans (ho_sub_eq_zero_iff (hoSucc a) b)
    (ho_andI (ho_andER (ho_lt_iff_succ_le a b)) (ho_andEL (ho_lt_iff_succ_le a b)))

private lemma ho_andT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (c₁ c₂ : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoAndT c₁ c₂) hoZero)
                             (hoAnd (.eq0 c₁ hoZero) (.eq0 c₂ hoZero))) := by
  have h1 := ho_notT_iff (Δ := Δ) (hoImpT c₁ (hoNotT c₂))
  have h2 := ho_iff_trans (ho_impT_iff (Δ := Δ) c₁ (hoNotT c₂))
    (ho_iff_imp (ho_andI (.impI (.hyp List.mem_cons_self)) (.impI (.hyp List.mem_cons_self)))
      (ho_notT_iff c₂))
  exact ho_iff_trans h1 (ho_iff_imp h2 (ho_andI (.impI (.hyp List.mem_cons_self))
    (.impI (.hyp List.mem_cons_self))))

private lemma ho_eqT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} (a b : HOTerm Γ .zero) :
    HODerives TFull Δ (hoIff (.eq0 (hoEqT a b) hoZero) (.eq0 a b)) := by
  refine ho_iff_trans (ho_andT_iff (hoSub a b) (hoNotT (hoLtT a b))) (ho_andI (.impI ?_) (.impI ?_))
  · have htop : HODerives TFull (hoAnd (.eq0 (hoSub a b) hoZero) (.eq0 (hoNotT (hoLtT a b)) hoZero) :: Δ)
        (hoAnd (.eq0 (hoSub a b) hoZero) (.eq0 (hoNotT (hoLtT a b)) hoZero)) := .hyp List.mem_cons_self
    have hle := HODerives.impE (ho_andEL (ho_sub_eq_zero_iff a b)) (ho_andEL htop)
    have hnlt0 := HODerives.impE (ho_andEL (ho_notT_iff (hoLtT a b))) (ho_andER htop)
    refine ho_orE hle ?_ (.hyp List.mem_cons_self)
    exact ho_exfalso (.impE (ho_wk1 hnlt0)
      (.impE (ho_andER (ho_ltT_iff a b)) (.hyp List.mem_cons_self)))
  · have heq : HODerives TFull (.eq0 a b :: Δ) (.eq0 a b) := .hyp List.mem_cons_self
    have hsb := HODerives.impE (ho_andER (ho_sub_eq_zero_iff a b)) (ho_orIR heq)
    have hnlt : HODerives TFull (.eq0 a b :: Δ) (hoNot (.eq0 (hoLtT a b) hoZero)) := by
      refine .impI ?_
      have hlt := HODerives.impE (ho_andEL (ho_ltT_iff a b))
        (HODerives.hyp List.mem_cons_self : HODerives TFull (.eq0 (hoLtT a b) hoZero :: .eq0 a b :: Δ) _)
      have hbb : HODerives TFull (.eq0 (hoLtT a b) hoZero :: .eq0 a b :: Δ) (.lt0 b b) := by
        have := HODerives.eqSubst (.lt0 (.var .vz) b.wk) (ho_wk1 heq)
          (by simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoTerm_inst_wk]
            using hlt)
        simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoTerm_inst_wk] using this
      exact .impE (ho_lt_irrefl b) hbb
    exact ho_andI hsb (.impE (ho_andER (ho_notT_iff (hoLtT a b))) hnlt)

private lemma ho_ex2_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} {E : HOTerm Γ ty2}
    (hE : HODerives TFull Δ (isEx2 E)) (f : HOTerm Γ ty1) :
    HODerives TFull Δ (hoIff (.eq0 (.app E f) hoZero)
                             (hoEx .zero (.eq0 (.app f.wk (.var .vz)) hoZero))) := by
  have h1 := HODerives.allE f hE
  have ef : (HOTerm.var (.vs .vz) : HOTerm (.zero :: ty1 :: Γ) ty1).subst (liftSub (singleSub f)) = f.wk := rfl
  have eE : E.wk.subst (singleSub f) = E := hoTerm_inst_wk E f
  simpa only [isEx2, HOFormula.inst, hoIff, hoAnd, hoEx, hoNot, HOFormula.subst, HOTerm.subst,
    liftSub, singleSub, hoZero, eE, ef] using h1

private lemma ho_allT_iff {Γ : List Ty} {Δ : List (HOFormula Γ)} {E : HOTerm Γ ty2}
    (hE : HODerives TFull Δ (isEx2 E)) (body : HOTerm (.zero :: Γ) .zero)
    {φ : HOFormula (.zero :: Γ)}
    (hbody : HODerives TFull (Δ.map HOFormula.wk) (hoIff (.eq0 body hoZero) φ)) :
    HODerives TFull Δ (hoIff (.eq0 (hoAllT E body) hoZero) (.all .zero φ)) := by
  let f : HOTerm Γ ty1 := hoLam (hoNotT body)
  have hf := ho_ex2_iff hE f
  have hbeta : ∀ {Δ' : List (HOFormula (.zero :: Γ))},
      HODerives TFull Δ' (.eq0 (.app f.wk (.var .vz)) (hoNotT body)) := by
    intro Δ'
    have hb := ho_lamBeta (Δ := Δ') ((hoNotT body).rename (liftRen HOVar.vs)) (.var .vz)
    have elam : (f.wk : HOTerm (.zero :: Γ) ty1) = hoLam ((hoNotT body).rename (liftRen HOVar.vs)) := by
      change (hoLam (hoNotT body)).rename HOVar.vs = _
      exact hoLam_rename HOVar.vs (hoNotT body)
    have esub : ((hoNotT body).rename (liftRen HOVar.vs)).subst (singleSub (.var .vz)) =
        hoNotT body := by
      rw [hoTerm_subst_rename]
      have : ∀ {σ} (t : HOTerm (.zero :: Γ) σ),
          t.subst (fun v => singleSub (.var .vz) (liftRen HOVar.vs v)) = t := fun t => by
        refine (?_ : t.subst _ = t.subst (fun v => .var v)).trans (hoTerm_subst_var t)
        induction t with
        | var v => cases v <;> rfl
        | const _ => rfl
        | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
      exact this (hoNotT body)
    change HODerives TFull Δ' (.eq0 (.app (hoLam _) (.var .vz)) _) at hb
    rwa [← elam, esub] at hb
  refine ho_iff_trans (ho_notT_iff (.app E f)) (ho_andI (.impI (.allI ?_)) (.impI (.impI ?_)))
  · let Δb : List (HOFormula (.zero :: Γ)) := (hoNot (.eq0 (.app E f) hoZero) :: Δ).map HOFormula.wk
    have hne : HODerives TFull Δb (hoNot (.eq0 (.app E.wk f.wk) hoZero)) := by
      exact (HODerives.hyp List.mem_cons_self :
        HODerives TFull ((hoNot (.eq0 (.app E f) hoZero) :: Δ).map HOFormula.wk)
          (hoNot (.eq0 (.app E f) hoZero)).wk)
    have hf_wk : HODerives TFull Δb
        (hoIff (.eq0 (.app E.wk f.wk) hoZero)
               (hoEx .zero (.eq0 (.app f.wk.wk (.var .vz)) hoZero))) := by
      have h0 := hoDerives_wk (τ := .zero) (ho_wk1 (ψ := hoNot (.eq0 (.app E f) hoZero)) hf)
      have efw : (f.wk : HOTerm (.zero :: Γ) ty1).rename (liftRen (τ := .zero) HOVar.vs) =
          (f.wk.wk : HOTerm (.zero :: .zero :: Γ) ty1) := by
        simp only [HOTerm.wk, hoTerm_rename_comp]; rfl
      have eEw : (E.rename (HOVar.vs (τ := .zero))) = E.wk := rfl
      have efw0 : (f.rename (HOVar.vs (τ := .zero))) = f.wk := rfl
      have eiff : (hoIff (.eq0 (.app E f) hoZero)
            (hoEx .zero (.eq0 (.app f.wk (.var .vz)) hoZero))).wk (τ := .zero) =
          hoIff (.eq0 (.app E.wk f.wk) hoZero)
            (hoEx .zero (.eq0 (.app f.wk.wk (.var .vz)) hoZero)) := by
        simp only [HOFormula.wk, hoIff, hoAnd, hoEx, hoNot, HOFormula.rename, HOTerm.rename,
          liftRen, hoZero, eEw, efw0, efw]
      rwa [eiff] at h0
    refine .dne (.impI ?_)
    have hnb : HODerives TFull (hoNot φ :: Δb) (hoNot (.eq0 body hoZero)) :=
      .impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.impE (ho_wk1 (ho_wk1 (hoDerives_weaken (ho_andEL hbody) (fun _ hm => by
          rcases List.mem_map.mp hm with ⟨α, hα, rfl⟩
          exact List.mem_map_of_mem (List.mem_cons_of_mem _ hα)))))
          (.hyp List.mem_cons_self)))
    have hnb0 : HODerives TFull (hoNot φ :: Δb) (.eq0 (hoNotT body) hoZero) :=
      .impE (ho_andER (ho_notT_iff body)) hnb
    have hfv : HODerives TFull (hoNot φ :: Δb) (.eq0 (.app f.wk (.var .vz)) hoZero) :=
      ho_eqTrans hbeta hnb0
    have hex : HODerives TFull (hoNot φ :: Δb) (hoEx .zero (.eq0 (.app f.wk.wk (.var .vz)) hoZero)) := by
      refine ho_exI (φ := HOFormula.eq0 (.app f.wk.wk (.var .vz)) hoZero) (.var .vz) ?_
      simpa [HOFormula.inst, HOFormula.subst, HOTerm.subst, singleSub, hoZero, hoTerm_inst_wk]
        using hfv
    exact .impE (ho_wk1 hne) (.impE (ho_andER (ho_wk1 hf_wk)) hex)
  · let Δa : List (HOFormula Γ) := .eq0 (.app E f) hoZero :: .all .zero φ :: Δ
    have hex : HODerives TFull Δa (hoEx .zero (.eq0 (.app f.wk (.var .vz)) hoZero)) :=
      .impE (ho_wk1 (ho_wk1 (ho_andEL hf))) (.hyp List.mem_cons_self)
    refine ho_exE hex ?_
    have hfz : HODerives TFull (.eq0 (.app f.wk (.var .vz)) hoZero :: Δa.map HOFormula.wk) (.eq0 (.app f.wk (.var .vz)) hoZero) := .hyp List.mem_cons_self
    have hnt0 : HODerives TFull (.eq0 (.app f.wk (.var .vz)) hoZero :: Δa.map HOFormula.wk) (.eq0 (hoNotT body) hoZero) :=
      ho_eqTrans (ho_eqSymm hbeta) hfz
    have hnb := HODerives.impE (ho_andEL (ho_notT_iff body)) hnt0
    have hall : HODerives TFull (.eq0 (.app f.wk (.var .vz)) hoZero :: Δa.map HOFormula.wk) (.all .zero (φ.rename (liftRen HOVar.vs))) := by
      have : ((HOFormula.all .zero φ).wk) ∈
          (.eq0 (.app f.wk (.var .vz)) hoZero) ::
            ((.eq0 (.app E f) hoZero :: (.all .zero φ) :: Δ).map HOFormula.wk) :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      exact .hyp this
    have hφ : HODerives TFull (.eq0 (.app f.wk (.var .vz)) hoZero :: Δa.map HOFormula.wk) φ := by
      have h0 := HODerives.allE (.var .vz) hall
      have e : (φ.rename (liftRen HOVar.vs)).inst (.var .vz) = φ := by
        unfold HOFormula.inst
        rw [hoFormula_subst_rename]
        refine (hoFormula_subst_ext (fun v => ?_) φ).trans (hoFormula_subst_var φ)
        cases v <;> rfl
      rwa [e] at h0
    have hb0 := HODerives.impE (ho_andER (ho_wk1 (hoDerives_weaken hbody (fun _ hm => by
      rcases List.mem_map.mp hm with ⟨α, hα, rfl⟩
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hα)))))) hφ
    exact .impE hnb hb0
  where
    hoLam_rename {Γ' Δ' : List Ty} (ξ : ∀ {σ}, HOVar Γ' σ → HOVar Δ' σ)
        {ρ τ : Ty} (t : HOTerm (ρ :: Γ') τ) :
        (hoLam t).rename ξ = hoLam (t.rename (liftRen ξ)) := by
      induction t with
      | var v => cases v <;> rfl
      | const _ => rfl
      | app _ _ i1 i2 => simp [hoLam, HOTerm.rename, i1, i2]

/-! #### Arithmetical characteristic term and proof of `ACA_0` axioms in `ACA_0^ω` -/

private def extSetCtx : ℕ → List Ty
  | 0 => [ty2]
  | k + 1 => ty1 :: extSetCtx k

private def extCtx : ℕ → ℕ → List Ty
  | 0, k => extSetCtx k
  | m + 1, k => .zero :: extCtx m k

private def inclSetE : {k : ℕ} → ∀ {σ}, HOVar (l2SetCtx k) σ → HOVar (extSetCtx k) σ
  | 0, _, v => nomatch v.elim0
  | _ + 1, _, .vz => .vz
  | _ + 1, _, .vs v => .vs (inclSetE v)

private def inclE : {m k : ℕ} → ∀ {σ}, HOVar (l2Ctx m k) σ → HOVar (extCtx m k) σ
  | 0, _, _, v => inclSetE v
  | _ + 1, _, _, .vz => .vz
  | _ + 1, _, _, .vs v => .vs (inclE v)

private def eVarSet : {k : ℕ} → HOVar (extSetCtx k) ty2
  | 0 => .vz
  | _ + 1 => .vs eVarSet

private def eVar : {m k : ℕ} → HOVar (extCtx m k) ty2
  | 0, _ => eVarSet
  | _ + 1, _ => .vs eVar

private def arithChar : {m k : ℕ} → (φ : L2Formula m k) → φ.IsArith → HOTerm (extCtx m k) .zero
  | _, _, .falsum, _ => hoOne
  | _, _, .eq s t, _ => hoEqT ((embedL2Term s).rename inclE) ((embedL2Term t).rename inclE)
  | _, _, .lt s t, _ => hoLtT ((embedL2Term s).rename inclE) ((embedL2Term t).rename inclE)
  | _, _, .mem t X, _ =>
      hoEqT (.app (.var (inclE (l2SetVar X))) ((embedL2Term t).rename inclE)) hoOne
  | _, _, .imp φ ψ, h => hoImpT (arithChar φ h.1) (arithChar ψ h.2)
  | _, _, .allNat φ, hφ => hoAllT (.var eVar) (arithChar φ hφ)
  | _, _, .allSet _, h => nomatch h

private lemma arithChar_spec :
    ∀ {m k : ℕ} (φ : L2Formula m k) (hφ : φ.IsArith),
      HODerives TFull [isEx2 (.var (eVar (m := m) (k := k)))]
        (hoIff (.eq0 (arithChar φ hφ) hoZero) ((embedL2Formula φ).rename inclE))
  | _, _, .falsum, _ =>
      ho_andI (.impI (.impE ho_oneNeZero (.hyp List.mem_cons_self)))
              (.impI (ho_exfalso (.hyp List.mem_cons_self)))
  | _, _, .eq s t, _ => ho_eqT_iff _ _
  | _, _, .lt s t, _ => ho_ltT_iff _ _
  | _, _, .mem t X, _ => ho_eqT_iff _ _
  | _, _, .imp φ ψ, h =>
      ho_iff_trans (ho_impT_iff _ _) (ho_iff_imp (arithChar_spec φ h.1) (arithChar_spec ψ h.2))
  | m, k, .allNat φ, hφ => by
      have ih := arithChar_spec φ hφ
      have heq : (isEx2 (.var (eVar (m := m) (k := k)))).wk (τ := .zero) =
          isEx2 (.var (eVar (m := m + 1) (k := k))) := by
        simp only [isEx2, HOFormula.wk, HOFormula.rename, hoIff, hoAnd, hoEx, hoNot, HOTerm.wk,
          HOTerm.rename, hoZero, eVar, liftRen]; rfl
      have ih' : HODerives TFull ([isEx2 (.var eVar)].map HOFormula.wk)
          (hoIff (.eq0 (arithChar φ hφ) hoZero) ((embedL2Formula φ).rename (liftRen inclE))) := by
        rw [List.map, List.map, heq]
        have elift : (embedL2Formula φ).rename (liftRen inclE) = (embedL2Formula φ).rename inclE :=
          hoFormula_rename_ext (fun v => by cases v <;> rfl) (embedL2Formula φ)
        rwa [elift]
      exact ho_allT_iff (.hyp List.mem_cons_self) (arithChar φ hφ) ih'
  | _, _, .allSet _, h => nomatch h

/-! #### Structural translation of `L2Formula` operations and `L2Derives` -/

private def charSetCtx : (k : ℕ) → List (HOFormula (l2SetCtx k))
  | 0 => []
  | k + 1 => hoIsCharFn (.var .vz) :: (charSetCtx k).map HOFormula.wk

private def charCtx : (m k : ℕ) → List (HOFormula (l2Ctx m k))
  | 0, k => charSetCtx k
  | m + 1, k => (charCtx m k).map HOFormula.wk

private lemma charSetCtx_mem :
    ∀ {k : ℕ} (X : Fin k), hoIsCharFn (.var (l2SetVar0 X)) ∈ charSetCtx k
  | 0, X => X.elim0
  | k + 1, X => Fin.cases List.mem_cons_self (fun Y => by
      have heq : (hoIsCharFn (.var (l2SetVar0 Y))).wk = hoIsCharFn (.var (.vs (l2SetVar0 Y)) : HOTerm (ty1 :: l2SetCtx k) ty1) := by
        simp [hoIsCharFn, HOFormula.wk, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename,
          hoZero, hoOne, liftRen]
      have hm : (hoIsCharFn (.var (l2SetVar0 Y))).wk (τ := ty1) ∈ charSetCtx (k + 1) :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (charSetCtx_mem Y))
      rw [heq] at hm; exact hm) X

private lemma charCtx_mem :
    ∀ {m k : ℕ} (X : Fin k), hoIsCharFn (.var (l2SetVar (m := m) X)) ∈ charCtx m k
  | 0, _, X => charSetCtx_mem X
  | m + 1, k, X => by
      have heq : (hoIsCharFn (.var (l2SetVar (m := m) X))).wk = hoIsCharFn (.var (.vs (l2SetVar X)) : HOTerm (.zero :: l2Ctx m k) ty1) := by
        simp [hoIsCharFn, HOFormula.wk, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename,
          hoZero, hoOne, liftRen]
      have hm : (hoIsCharFn (.var (l2SetVar (m := m) X))).wk (τ := .zero) ∈ charCtx (m + 1) k :=
        List.mem_map_of_mem (charCtx_mem X)
      rwa [heq] at hm

private def mapL2RenSet :
    {m' k k' : ℕ} → (Fin k → Fin k') → ∀ {σ}, HOVar (l2SetCtx k) σ → HOVar (l2Ctx m' k') σ
  | _, 0, _, _, _, v => nomatch v.elim0
  | _, _ + 1, _, ζ, _, .vz => l2SetVar (ζ 0)
  | _, _ + 1, _, ζ, _, .vs v => mapL2RenSet (fun j => ζ j.succ) v

private def mapL2Ren :
    {m m' k k' : ℕ} → (Fin m → Fin m') → (Fin k → Fin k') →
      ∀ {σ}, HOVar (l2Ctx m k) σ → HOVar (l2Ctx m' k') σ
  | 0, _, _, _, _, ζ, _, v => mapL2RenSet ζ v
  | _ + 1, _, _, _, ξ, _, _, .vz => l2NatVar (ξ 0)
  | _ + 1, _, _, _, ξ, ζ, _, .vs v => mapL2Ren (fun i => ξ i.succ) ζ v

private lemma mapL2RenSet_succSet0 :
    ∀ {k k' : ℕ} (ζ : Fin k → Fin k') {σ : Ty} (v : HOVar (l2SetCtx k) σ),
      mapL2RenSet (m' := 0) (fun j => (ζ j).succ) v = .vs (mapL2RenSet (m' := 0) ζ v)
  | 0, _, _, _, v => nomatch v.elim0
  | _ + 1, _, _, _, .vz => rfl
  | _ + 1, _, ζ, _, .vs v => mapL2RenSet_succSet0 (fun j => ζ j.succ) v

private lemma mapL2Ren_succSet0_any {k k' : ℕ} (ξ : Fin 0 → Fin 0) (ζ : Fin k → Fin k')
    {σ : Ty} (v : HOVar (l2SetCtx k) σ) :
    mapL2Ren (m := 0) (m' := 0) ξ (fun j => (ζ j).succ) v =
      .vs (mapL2Ren (m := 0) (m' := 0) ξ ζ v) :=
  mapL2RenSet_succSet0 ζ v

private lemma mapL2RenSet_succNat :
    ∀ {m' k k' : ℕ} (ζ : Fin k → Fin k') {σ : Ty} (v : HOVar (l2SetCtx k) σ),
      mapL2RenSet (m' := m' + 1) ζ v = .vs (mapL2RenSet (m' := m') ζ v)
  | _, 0, _, _, _, v => nomatch v.elim0
  | _, _ + 1, _, _, _, .vz => rfl
  | _, _ + 1, _, ζ, _, .vs v => mapL2RenSet_succNat (fun j => ζ j.succ) v

private lemma mapL2Ren_succNat :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') {σ : Ty}
      (v : HOVar (l2Ctx m k) σ),
      mapL2Ren (m' := m' + 1) (fun i => (ξ i).succ) ζ v = .vs (mapL2Ren (m' := m') ξ ζ v)
  | 0, _, _, _, _, ζ, _, v => mapL2RenSet_succNat ζ v
  | _ + 1, _, _, _, _, _, _, .vz => rfl
  | _ + 1, _, _, _, ξ, ζ, _, .vs v => mapL2Ren_succNat (fun i => ξ i.succ) ζ v

private lemma mapL2RenSet_id :
    ∀ {k : ℕ} (ζ : Fin k → Fin k), (∀ j, ζ j = j) →
      ∀ {σ : Ty} (v : HOVar (l2SetCtx k) σ), mapL2RenSet (m' := 0) ζ v = v
  | 0, _, _, _, v => nomatch v.elim0
  | _ + 1, ζ, hζ, _, .vz => by change l2SetVar0 (ζ 0) = .vz; rw [hζ 0]; rfl
  | k + 1, ζ, hζ, _, .vs v => by
      have e : (fun j : Fin k => ζ j.succ) = (fun j : Fin k => (id j).succ) :=
        funext fun j => hζ j.succ
      change mapL2RenSet (m' := 0) (fun j => ζ j.succ) v = .vs v
      rw [e, mapL2RenSet_succSet0 id v]
      exact congrArg HOVar.vs (mapL2RenSet_id id (fun _ => rfl) v)

private lemma mapL2Ren_id :
    ∀ {m k : ℕ} (ξ : Fin m → Fin m) (ζ : Fin k → Fin k),
      (∀ i, ξ i = i) → (∀ j, ζ j = j) →
      ∀ {σ : Ty} (v : HOVar (l2Ctx m k) σ), mapL2Ren ξ ζ v = v
  | 0, _, _, ζ, _, hζ, _, v => mapL2RenSet_id ζ hζ v
  | _ + 1, _, ξ, _, hξ, _, _, .vz => by change l2NatVar (ξ 0) = .vz; rw [hξ 0]; rfl
  | m + 1, _, ξ, ζ, hξ, hζ, _, .vs v => by
      have e : (fun i : Fin m => ξ i.succ) = (fun i : Fin m => (id i).succ) :=
        funext fun i => hξ i.succ
      change mapL2Ren (fun i => ξ i.succ) ζ v = .vs v
      rw [e, mapL2Ren_succNat id ζ v]
      exact congrArg HOVar.vs (mapL2Ren_id id ζ (fun _ => rfl) hζ v)

private lemma mapL2Ren_nat :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') (i : Fin m),
      mapL2Ren ξ ζ (l2NatVar (k := k) i) = l2NatVar (k := k') (ξ i)
  | 0, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, _, ξ, ζ, i => Fin.cases rfl (fun j => mapL2Ren_nat (fun l => ξ l.succ) ζ j) i

private lemma mapL2Ren_set0 :
    ∀ {m' k k' : ℕ} (ξ : Fin 0 → Fin m') (ζ : Fin k → Fin k') (X : Fin k),
      mapL2Ren (m := 0) ξ ζ (l2SetVar0 X) = l2SetVar (m := m') (ζ X)
  | _, 0, _, _, _, X => X.elim0
  | _, _ + 1, _, ξ, ζ, X => Fin.cases rfl (fun Y => mapL2Ren_set0 ξ (fun l => ζ l.succ) Y) X

private lemma mapL2Ren_set :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') (X : Fin k),
      mapL2Ren ξ ζ (l2SetVar (m := m) X) = l2SetVar (m := m') (ζ X)
  | 0, _, _, _, ξ, ζ, X => mapL2Ren_set0 ξ ζ X
  | _ + 1, _, _, _, ξ, ζ, X => mapL2Ren_set (fun l => ξ l.succ) ζ X

private lemma embedL2Term_rename {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k')
    (t : L2Term m) :
    embedL2Term (k := k') (t.rename ξ) = (embedL2Term (k := k) t).rename (mapL2Ren ξ ζ) := by
  induction t with
  | var i => exact congrArg HOTerm.var (mapL2Ren_nat ξ ζ i).symm
  | zero => rfl
  | one => rfl
  | add _ _ i1 i2 => simp [L2Term.rename, embedL2Term, hoAdd, HOTerm.rename, i1, i2]
  | mul _ _ i1 i2 => simp [L2Term.rename, embedL2Term, hoMul, HOTerm.rename, i1, i2]

private lemma pushSetVar_vs {m k : ℕ} {σ : Ty} (v : HOVar (l2Ctx m (k + 1)) σ) :
    pushSetVar (m := m + 1) (k := k) (.vs v) =
      match pushSetVar v with | .vz => .vz | .vs w => .vs (.vs w) := rfl

private lemma pushSetVar_nat :
    ∀ {m k : ℕ} (i : Fin m),
      pushSetVar (l2NatVar (m := m) (k := k + 1) i) = .vs (l2NatVar (m := m) (k := k) i)
  | 0, _, i => i.elim0
  | m + 1, k, i => Fin.cases rfl (fun j => by
      change pushSetVar (m := m + 1) (k := k) (.vs (l2NatVar j)) = .vs (.vs (l2NatVar j))
      rw [pushSetVar_vs, pushSetVar_nat j]; rfl) i

private lemma pushSetVar_set :
    ∀ {m k : ℕ} (X : Fin (k + 1)),
      pushSetVar (l2SetVar (m := m) (k := k + 1) X) =
        Fin.cases .vz (fun Y => .vs (l2SetVar (m := m) (k := k) Y)) X
  | 0, _, X => Fin.cases rfl (fun _ => rfl) X
  | m + 1, k, X => by
      change pushSetVar (m := m + 1) (k := k) (.vs (l2SetVar X)) = _
      rw [pushSetVar_vs, pushSetVar_set X]
      exact Fin.cases (by rfl) (fun _ => by rfl) X

private lemma mapL2Ren_pushSet0 :
    ∀ {m' k k' : ℕ} (ξ : Fin 0 → Fin m') (ζ : Fin k → Fin k') {σ : Ty}
      (v : HOVar (l2SetCtx k) σ),
      HOVar.vs (mapL2Ren (m := 0) ξ ζ v) =
        pushSetVar (mapL2Ren (m := 0) (k' := k' + 1) ξ (fun j => (ζ j).succ) v)
  | _, 0, _, _, _, _, v => nomatch v.elim0
  | m', _ + 1, _, _, ζ, _, .vz => (pushSetVar_set (m := m') (ζ 0).succ).symm
  | _, _ + 1, _, ξ, ζ, _, .vs v => mapL2Ren_pushSet0 ξ (fun j => ζ j.succ) v

private lemma mapL2Ren_pushSet :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') {σ : Ty}
      (v : HOVar (l2Ctx m (k + 1)) σ),
      liftRen (mapL2Ren ξ ζ) (pushSetVar v) = pushSetVar (mapL2Ren ξ (finLift ζ) v)
  | 0, m', _, k', _, _, _, .vz => (pushSetVar_set (m := m') (k := k') 0).symm
  | 0, _, _, _, ξ, ζ, _, .vs v => mapL2Ren_pushSet0 ξ ζ v
  | _ + 1, _, _, _, ξ, _, _, .vz => (pushSetVar_nat (ξ 0)).symm
  | m + 1, _, k, _, ξ, ζ, _, .vs v => by
      have ih := mapL2Ren_pushSet (fun i => ξ i.succ) ζ v
      change liftRen (mapL2Ren ξ ζ) (pushSetVar (m := m + 1) (k := k) (.vs v)) =
        pushSetVar (mapL2Ren (fun i => ξ i.succ) (finLift ζ) v)
      rw [pushSetVar_vs, ← ih]
      cases pushSetVar v <;> rfl

private lemma embedL2Formula_rename :
    ∀ {m m' k k' : ℕ} (ξ : Fin m → Fin m') (ζ : Fin k → Fin k') (φ : L2Formula m k),
      embedL2Formula (φ.rename ξ ζ) = (embedL2Formula φ).rename (mapL2Ren ξ ζ)
  | _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, ξ, ζ, .eq s t => by
      simp [L2Formula.rename, embedL2Formula, HOFormula.rename, embedL2Term_rename ξ ζ]
  | _, _, _, _, ξ, ζ, .lt s t => by
      simp [L2Formula.rename, embedL2Formula, HOFormula.rename, embedL2Term_rename ξ ζ]
  | _, _, _, _, ξ, ζ, .mem t X => by
      simp [L2Formula.rename, embedL2Formula, HOFormula.rename, HOTerm.rename, hoOne,
        embedL2Term_rename ξ ζ, mapL2Ren_set ξ ζ X]
  | _, _, _, _, ξ, ζ, .imp φ ψ => by
      simp [L2Formula.rename, embedL2Formula, HOFormula.rename,
        embedL2Formula_rename ξ ζ φ, embedL2Formula_rename ξ ζ ψ]
  | _, _, _, _, ξ, ζ, .allNat φ => by
      simp only [L2Formula.rename, embedL2Formula, HOFormula.rename,
        embedL2Formula_rename (finLift ξ) ζ φ]
      refine congrArg (HOFormula.all .zero) (hoFormula_rename_ext (fun v => ?_) _)
      cases v with
      | vz => rfl
      | vs w => exact mapL2Ren_succNat ξ ζ w
  | _, _, _, _, ξ, ζ, .allSet φ => by
      simp only [L2Formula.rename, embedL2Formula, HOFormula.rename,
        embedL2Formula_rename ξ (finLift ζ) φ, hoFormula_rename_comp]
      have hch : (hoIsCharFn (.var .vz : HOTerm (ty1 :: l2Ctx _ _) ty1)).rename
          (liftRen (mapL2Ren ξ ζ)) = hoIsCharFn (.var .vz) := by
        simp [hoIsCharFn, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename, hoZero, hoOne,
          liftRen]
      rw [hch]
      exact congrArg (HOFormula.all ty1) (congrArg (HOFormula.imp _)
        (hoFormula_rename_ext (fun v => (mapL2Ren_pushSet ξ ζ v).symm) _))

private lemma embedL2Formula_wkNat {m k : ℕ} (φ : L2Formula m k) :
    embedL2Formula φ.wkNat = (embedL2Formula φ).wk := by
  rw [L2Formula.wkNat, embedL2Formula_rename, HOFormula.wk]
  exact hoFormula_rename_ext (fun v =>
    (mapL2Ren_succNat id id v).trans (congrArg HOVar.vs
      (mapL2Ren_id id id (fun _ => rfl) (fun _ => rfl) v))) _

private lemma mapL2Ren_wkSet :
    ∀ {m k : ℕ} {σ : Ty} (v : HOVar (l2Ctx m k) σ),
      pushSetVar (mapL2Ren (k' := k + 1) id Fin.succ v) = .vs v
  | 0, _, _, v => by
      change mapL2Ren (m := 0) (m' := 0) id (fun j => (id j).succ) v = .vs v
      rw [mapL2Ren_succSet0_any id id v]
      exact congrArg HOVar.vs (mapL2Ren_id id id (fun _ => rfl) (fun _ => rfl) v)
  | _ + 1, _, _, .vz => rfl
  | m + 1, k, _, .vs v => by
      change pushSetVar (mapL2Ren (m := m) (m' := m + 1) (k' := k + 1)
        (fun i => (id i).succ) Fin.succ v) = .vs (.vs v)
      rw [mapL2Ren_succNat id Fin.succ v, pushSetVar_vs, mapL2Ren_wkSet v]; rfl

private def mapL2Sub :
    {m m' k : ℕ} → (Fin m → L2Term m') →
      ∀ {σ}, HOVar (l2Ctx m k) σ → HOTerm (l2Ctx m' k) σ
  | 0, _, _, _, _, v => .var (mapL2Ren Fin.elim0 id v)
  | _ + 1, _, _, θ, _, .vz => embedL2Term (θ 0)
  | _ + 1, _, _, θ, _, .vs v => mapL2Sub (fun i => θ i.succ) v

private lemma mapL2Sub_nat :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') (i : Fin m),
      mapL2Sub (k := k) θ (l2NatVar i) = embedL2Term (θ i)
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, θ, i => Fin.cases rfl (fun j => mapL2Sub_nat (fun l => θ l.succ) j) i

private lemma mapL2Sub_set :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') (X : Fin k),
      mapL2Sub (k := k) θ (l2SetVar X) = .var (l2SetVar X)
  | 0, _, _, _, X => congrArg HOTerm.var (mapL2Ren_set0 Fin.elim0 id X)
  | _ + 1, _, _, θ, X => mapL2Sub_set (fun l => θ l.succ) X

private lemma embedL2Term_subst {m m' k : ℕ} (θ : Fin m → L2Term m') (t : L2Term m) :
    embedL2Term (k := k) (t.subst θ) = (embedL2Term (k := k) t).subst (mapL2Sub θ) := by
  induction t with
  | var i => exact (mapL2Sub_nat θ i).symm
  | zero => rfl
  | one => rfl
  | add _ _ i1 i2 => simp [L2Term.subst, embedL2Term, hoAdd, HOTerm.subst, i1, i2]
  | mul _ _ i1 i2 => simp [L2Term.subst, embedL2Term, hoMul, HOTerm.subst, i1, i2]

private lemma embedL2Term_wkNat {m k : ℕ} (t : L2Term m) :
    embedL2Term (k := k) (t.rename Fin.succ) = (embedL2Term (k := k) t).wk := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add _ _ i1 i2 => simp only [L2Term.rename, embedL2Term, hoAdd, i1, i2]; rfl
  | mul _ _ i1 i2 => simp only [L2Term.rename, embedL2Term, hoMul, i1, i2]; rfl

private lemma mapL2Sub_wk :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') {σ : Ty} (v : HOVar (l2Ctx m k) σ),
      mapL2Sub (k := k) (fun i => (θ i).rename Fin.succ) v = (mapL2Sub (k := k) θ v).wk
  | 0, _, _, _, _, v => congrArg HOTerm.var (mapL2RenSet_succNat id v)
  | _ + 1, _, _, θ, _, .vz => embedL2Term_wkNat (θ 0)
  | _ + 1, _, _, θ, _, .vs v => mapL2Sub_wk (fun i => θ i.succ) v

private lemma embedL2Term_pushSet {m k : ℕ} (t : L2Term m) :
    (embedL2Term (k := k + 1) t).rename pushSetVar = (embedL2Term (k := k) t).wk := by
  induction t with
  | var i => exact congrArg HOTerm.var (pushSetVar_nat i)
  | zero => rfl
  | one => rfl
  | add _ _ i1 i2 => simp [embedL2Term, hoAdd, HOTerm.wk, HOTerm.rename, i1, i2]
  | mul _ _ i1 i2 => simp [embedL2Term, hoMul, HOTerm.wk, HOTerm.rename, i1, i2]

private lemma mapL2Sub_pushSet :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') {σ : Ty} (v : HOVar (l2Ctx m (k + 1)) σ),
      liftSub (mapL2Sub (k := k) θ) (pushSetVar v) =
        (mapL2Sub (k := k + 1) θ v).rename pushSetVar
  | 0, m', k, _, _, .vz => congrArg HOTerm.var (pushSetVar_set (m := m') (k := k) 0).symm
  | 0, _, _, _, _, .vs v => congrArg HOTerm.var (mapL2Ren_pushSet0 Fin.elim0 id v)
  | _ + 1, _, _, θ, _, .vz => (embedL2Term_pushSet (θ 0)).symm
  | _ + 1, _, _, θ, _, .vs v => by
      have ih := mapL2Sub_pushSet (fun i => θ i.succ) v
      change liftSub (mapL2Sub θ) (pushSetVar (.vs v)) =
        (mapL2Sub (fun i => θ i.succ) v).rename pushSetVar
      rw [pushSetVar_vs, ← ih]
      cases pushSetVar v <;> rfl

private lemma embedL2Formula_substNat :
    ∀ {m m' k : ℕ} (θ : Fin m → L2Term m') (φ : L2Formula m k),
      embedL2Formula (φ.substNat θ) = (embedL2Formula φ).subst (mapL2Sub θ)
  | _, _, _, _, .falsum => rfl
  | _, _, _, θ, .eq s t => by
      simp [L2Formula.substNat, embedL2Formula, HOFormula.subst, embedL2Term_subst θ]
  | _, _, _, θ, .lt s t => by
      simp [L2Formula.substNat, embedL2Formula, HOFormula.subst, embedL2Term_subst θ]
  | _, _, _, θ, .mem t X => by
      simp [L2Formula.substNat, embedL2Formula, HOFormula.subst, HOTerm.subst, hoOne,
        embedL2Term_subst θ, mapL2Sub_set θ X]
  | _, _, _, θ, .imp φ ψ => by
      simp [L2Formula.substNat, embedL2Formula, HOFormula.subst,
        embedL2Formula_substNat θ φ, embedL2Formula_substNat θ ψ]
  | _, _, _, θ, .allNat φ => by
      simp only [L2Formula.substNat, embedL2Formula, HOFormula.subst,
        embedL2Formula_substNat (l2LiftSub θ) φ]
      exact congrArg (HOFormula.all .zero) (hoFormula_subst_ext (fun v => by
        cases v with | vz => rfl | vs w => exact mapL2Sub_wk θ w) _)
  | m, _, k, θ, .allSet φ => by
      simp only [L2Formula.substNat, embedL2Formula, HOFormula.subst,
        embedL2Formula_substNat θ φ, hoFormula_rename_subst, hoFormula_subst_rename]
      have hch : (hoIsCharFn (.var .vz : HOTerm (ty1 :: l2Ctx m k) ty1)).subst
          (liftSub (mapL2Sub θ)) = hoIsCharFn (.var .vz) := by
        simp [hoIsCharFn, HOFormula.subst, hoOr, hoNot, HOTerm.wk, HOTerm.rename, HOTerm.subst,
          hoZero, hoOne, liftSub]
      rw [hch]
      exact congrArg (HOFormula.all ty1) (congrArg (HOFormula.imp _)
        (hoFormula_subst_ext (fun v => (mapL2Sub_pushSet θ v).symm) _))

private lemma mapL2Sub_var :
    ∀ {m k : ℕ} {σ : Ty} (v : HOVar (l2Ctx m k) σ),
      mapL2Sub (k := k) L2Term.var v = .var v
  | 0, _, _, v => congrArg HOTerm.var
      (mapL2Ren_id Fin.elim0 id (fun i => i.elim0) (fun _ => rfl) v)
  | _ + 1, _, _, .vz => rfl
  | _ + 1, _, _, .vs v => by
      change mapL2Sub (fun i => (L2Term.var i).rename Fin.succ) v = .var (.vs v)
      rw [mapL2Sub_wk L2Term.var v, mapL2Sub_var v]; rfl

private lemma embedL2Formula_instNat {m k : ℕ} (φ : L2Formula (m + 1) k) (u : L2Term m) :
    embedL2Formula (φ.instNat u) = (embedL2Formula φ).inst (embedL2Term u) := by
  unfold L2Formula.instNat HOFormula.inst; rw [embedL2Formula_substNat]
  exact hoFormula_subst_ext (fun v => by
    cases v with | vz => rfl | vs w => exact mapL2Sub_var w) _

private lemma instSet_aux :
    ∀ {m k : ℕ} (X : Fin k) {σ : Ty} (v : HOVar (l2Ctx m (k + 1)) σ),
      singleSub (.var (l2SetVar (m := m) X)) (pushSetVar v) =
        .var (mapL2Ren id (Fin.cases X id) v)
  | 0, _, _, _, .vz => rfl
  | 0, _, _, _, .vs v =>
      congrArg HOTerm.var (mapL2RenSet_id id (fun _ => rfl) v).symm
  | _ + 1, _, _, _, .vz => rfl
  | m + 1, k, X, _, .vs v => by
      have ih := instSet_aux X v
      change singleSub (.var (.vs (l2SetVar X))) (pushSetVar (m := m + 1) (k := k) (.vs v)) =
        .var (mapL2Ren (fun i => (id i).succ) (Fin.cases X id) v)
      rw [pushSetVar_vs, mapL2Ren_succNat id (Fin.cases X id) v]
      revert ih; cases pushSetVar v with
      | vz => intro ih; exact congrArg (HOTerm.wk (τ := .zero)) ih
      | vs q => intro ih; exact congrArg (HOTerm.wk (τ := .zero)) ih

private lemma embedL2Formula_instSet {m k : ℕ} (φ : L2Formula m (k + 1)) (X : Fin k) :
    embedL2Formula (φ.instSet X) =
      ((embedL2Formula φ).rename pushSetVar).inst (.var (l2SetVar X)) := by
  have ren_sub : ∀ {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ) (ψ : HOFormula Γ),
      ψ.rename ξ = ψ.subst (fun v => .var (ξ v)) := by
    intro Γ Δ ξ ψ
    induction ψ generalizing Δ with
    | falsum => rfl
    | eq0 _ _ =>
        have ht : ∀ {σ} (u : HOTerm _ σ), u.rename ξ = u.subst (fun v => .var (ξ v)) :=
          fun u => by induction u <;> simp [HOTerm.rename, HOTerm.subst, *]
        simp [HOFormula.rename, HOFormula.subst, ht]
    | lt0 _ _ =>
        have ht : ∀ {σ} (u : HOTerm _ σ), u.rename ξ = u.subst (fun v => .var (ξ v)) :=
          fun u => by induction u <;> simp [HOTerm.rename, HOTerm.subst, *]
        simp [HOFormula.rename, HOFormula.subst, ht]
    | imp _ _ i1 i2 => simp [HOFormula.rename, HOFormula.subst, i1, i2]
    | all τ β ih =>
        simp only [HOFormula.rename, HOFormula.subst, ih]
        exact congrArg (HOFormula.all τ) (hoFormula_subst_ext (fun v => by cases v <;> rfl) β)
  rw [L2Formula.instSet, embedL2Formula_rename, HOFormula.inst, hoFormula_subst_rename, ren_sub]
  exact (hoFormula_subst_ext (fun v => instSet_aux X v) _).symm

private def liftPull {Γ : List Ty} {ρ : Ty} :
    ∀ {σ}, HOVar (ty2 :: Γ) σ → HOVar (ty2 :: ρ :: Γ) σ
  | _, .vz => .vz
  | _, .vs w => .vs (.vs w)

private def pullESet : {k : ℕ} → ∀ {σ}, HOVar (extSetCtx k) σ → HOVar (ty2 :: l2SetCtx k) σ
  | 0, _, v => v
  | _ + 1, _, .vz => .vs .vz
  | _ + 1, _, .vs v => liftPull (pullESet v)

private def pullE : {m k : ℕ} → ∀ {σ}, HOVar (extCtx m k) σ → HOVar (ty2 :: l2Ctx m k) σ
  | 0, _, _, v => pullESet v
  | _ + 1, _, _, .vz => .vs .vz
  | _ + 1, _, _, .vs v => liftPull (pullE v)

private lemma pullESet_eVar : ∀ {k : ℕ}, pullESet (eVarSet (k := k)) = HOVar.vz
  | 0 => rfl
  | _ + 1 => congrArg liftPull pullESet_eVar

private lemma pullE_eVar : ∀ {m k : ℕ}, pullE (eVar (m := m) (k := k)) = HOVar.vz
  | 0, _ => pullESet_eVar
  | _ + 1, _ => congrArg liftPull pullE_eVar

private lemma pullESet_incl :
    ∀ {k : ℕ} {σ : Ty} (v : HOVar (l2SetCtx k) σ), pullESet (inclSetE v) = .vs v
  | 0, _, v => nomatch v.elim0
  | _ + 1, _, .vz => rfl
  | _ + 1, _, .vs v => congrArg liftPull (pullESet_incl v)

private lemma pullE_incl :
    ∀ {m k : ℕ} {σ : Ty} (v : HOVar (l2Ctx m k) σ), pullE (inclE v) = .vs v
  | 0, _, _, v => pullESet_incl v
  | _ + 1, _, _, .vz => rfl
  | _ + 1, _, _, .vs v => congrArg liftPull (pullE_incl v)

private lemma ho_closeNat :
    ∀ {m k : ℕ} {φ : L2Formula m k},
      HODerives TFull (charCtx m k) (embedL2Formula φ) →
      HODerives TFull (charCtx 0 k) (embedL2Formula (l2CloseNat φ))
  | 0, _, _, h => h
  | _ + 1, _, φ, h => ho_closeNat (φ := .allNat φ) (.allI h)

private lemma ho_closeSet :
    ∀ {k : ℕ} {φ : L2Formula 0 k},
      HODerives TFull (charSetCtx k) (embedL2Formula φ) →
      HODerives TFull [] (embedL2Formula (l2CloseSet φ))
  | 0, _, h => h
  | k + 1, φ, h => ho_closeSet (φ := .allSet φ) (.allI (.impI (by
      have e : (embedL2Formula φ).rename (pushSetVar (m := 0) (k := k)) = embedL2Formula φ :=
        (hoFormula_rename_ext (g := fun v => v) (fun _ => rfl) _).trans (hoFormula_rename_id _)
      exact e.symm ▸ h)))

/-- Every axiom of `ACA_0` translates to a theorem of `ACA_0^ω` (hence of `ACA_0^ω + ¬NIN`). -/
private lemma ho_proves_aca0 {ψ : L2Sentence} (hψ : ACA0 ψ) :
    HODerives TFull [] (embedL2 ψ) := by
  have fromRca : ∀ {α : HOFormula []}, RCA0Omega α → α = embedL2 ψ →
      HODerives TFull [] (embedL2 ψ) := fun h e => by
    have h0 := ho_rca (Γ := []) (Δ := []) h
    rw [hoFormula_rename_ext (g := fun v => v) (fun v => nomatch v.elim0),
        hoFormula_rename_id, e] at h0
    exact h0
  cases hψ with
  | succNeZero => exact fromRca RCA0Omega.succNeZero rfl
  | succInj => exact fromRca RCA0Omega.succInj rfl
  | addZero => exact fromRca RCA0Omega.addZero rfl
  | addSucc => exact fromRca RCA0Omega.addSucc rfl
  | mulZero => exact fromRca RCA0Omega.mulZero rfl
  | mulSucc => exact fromRca RCA0Omega.mulSucc rfl
  | notLtZero => exact fromRca RCA0Omega.notLtZero rfl
  | ltSucc => exact fromRca RCA0Omega.ltSucc rfl
  | setInd =>
      refine .allI (.impI (.impI (.impI ?_)))
      let θ : HOFormula (.zero :: [ty1]) := .eq0 (.app (.var (.vs .vz)) (.var .vz)) hoOne
      let Δ₀ : List (HOFormula [ty1]) :=
        [.all .zero (.imp θ (θ.subst succTopSub)),
         θ.inst hoZero,
         hoIsCharFn (.var .vz)]
      have hax := ho_openCloseAll _ (fun v => .var v)
        (ho_rca (Γ := [ty1]) (Δ := Δ₀) (RCA0Omega.qfInd θ trivial))
      rw [hoFormula_subst_var] at hax
      exact .impE (.impE hax (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.hyp List.mem_cons_self)
  | @arithComp m k φ hφ =>
      refine ho_closeSet (ho_closeNat ?_)
      -- Eliminate `exists2Ax : ∃ E^2, isEx2 E`!
      have hex2 : HODerives TFull (charCtx m k) (hoEx ty2 (isEx2 (.var .vz))) := by
        have h0 := ho_ex2 (Γ := l2Ctx m k) (Δ := charCtx m k)
        exact h0
      refine ho_exE hex2 ?_
      -- Move into `extCtx m k` (which has `E : ty2` at the bottom), build `X := λ n. ifZero c 1 0`!
      let c : HOTerm (.zero :: extCtx m k) .zero := arithChar φ hφ
      let X : HOTerm (extCtx m k) ty1 := hoLam (hoIfZero c hoOne hoZero)
      -- Map `extCtx m k → ty2 :: l2Ctx m k` pulling `eVar` to `.vz` and `inclE v` to `.vs v`.
      -- Prove the comprehension witness directly in `extCtx m k` from `[isEx2 (.var eVar)]`!
      have hcharX : HODerives TFull [isEx2 (.var (eVar (m := m) (k := k)))] (hoIsCharFn X) := by
        refine .allI ?_
        have hb : HODerives TFull ([isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk) (.eq0 (.app X.wk (.var .vz)) (hoIfZero c hoOne hoZero)) := by
          have h0 := ho_lamBeta
            (Δ := [isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk)
            ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)) (.var .vz)
          have elam : (X.wk : HOTerm (.zero :: extCtx m k) ty1) = hoLam ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)) := by
            exact ho_allT_iff.hoLam_rename HOVar.vs (hoIfZero c hoOne hoZero)
          have esub : ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)).subst
              (singleSub (.var .vz)) = hoIfZero c hoOne hoZero := by
            rw [hoTerm_subst_rename]
            have : ∀ {σ} (t : HOTerm (.zero :: extCtx m k) σ),
                t.subst (fun v => singleSub (.var .vz) (liftRen HOVar.vs v)) = t := fun t => by
              refine (?_ : t.subst _ = t.subst (fun v => .var v)).trans (hoTerm_subst_var t)
              induction t with
              | var v => cases v <;> rfl
              | const _ => rfl
              | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
            exact this _
          change HODerives TFull _ (.eq0 (.app (hoLam _) (.var .vz)) _) at h0
          rwa [← elam, esub] at h0
        exact ho_byCases (φ := .eq0 c hoZero)
          (ho_orIR (ho_eqTrans (ho_wk1 hb) (ho_ifZero_of_eq (.hyp List.mem_cons_self))))
          (ho_orIL (ho_eqTrans (ho_wk1 hb) (ho_ifZero_of_ne (.hyp List.mem_cons_self))))
      have hiffX : HODerives TFull [isEx2 (.var (eVar (m := m) (k := k)))]
          (.all .zero (hoIff (.eq0 (.app X.wk (.var .vz)) hoOne)
                             ((embedL2Formula φ).rename inclE))) := by
        refine .allI ?_
        have hb : HODerives TFull ([isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk) (.eq0 (.app X.wk (.var .vz)) (hoIfZero c hoOne hoZero)) := by
          have h0 := ho_lamBeta
            (Δ := [isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk)
            ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)) (.var .vz)
          have elam : (X.wk : HOTerm (.zero :: extCtx m k) ty1) = hoLam ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)) :=
            ho_allT_iff.hoLam_rename HOVar.vs (hoIfZero c hoOne hoZero)
          have esub : ((hoIfZero c hoOne hoZero).rename (liftRen HOVar.vs)).subst
              (singleSub (.var .vz)) = hoIfZero c hoOne hoZero := by
            rw [hoTerm_subst_rename]
            have : ∀ {σ} (t : HOTerm (.zero :: extCtx m k) σ),
                t.subst (fun v => singleSub (.var .vz) (liftRen HOVar.vs v)) = t := fun t => by
              refine (?_ : t.subst _ = t.subst (fun v => .var v)).trans (hoTerm_subst_var t)
              induction t with
              | var v => cases v <;> rfl
              | const _ => rfl
              | app _ _ i1 i2 => exact congrArg₂ _ i1 i2
            exact this _
          change HODerives TFull _ (.eq0 (.app (hoLam _) (.var .vz)) _) at h0
          rwa [← elam, esub] at h0
        have hspec : HODerives TFull ([isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk)
            (hoIff (.eq0 c hoZero) ((embedL2Formula φ).rename inclE)) := by
          have heq : (isEx2 (.var (eVar (m := m) (k := k)))).wk (τ := .zero) =
              isEx2 (.var (eVar (m := m + 1) (k := k))) := by
            simp only [isEx2, HOFormula.wk, HOFormula.rename, hoIff, hoAnd, hoEx, hoNot, HOTerm.wk,
              HOTerm.rename, hoZero, eVar, liftRen]; rfl
          rw [List.map, List.map, heq]; exact arithChar_spec φ hφ
        have h1 : HODerives TFull ([isEx2 (.var (eVar (m := m) (k := k)))].map HOFormula.wk)
            (hoIff (.eq0 (.app X.wk (.var .vz)) hoOne) (.eq0 c hoZero)) :=
          ho_andI
            (.impI (.dne (.impI (.impE ho_oneNeZero
              (ho_eqTrans (ho_eqSymm (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
                (ho_eqTrans (ho_wk1 (ho_wk1 hb)) (ho_ifZero_of_ne (.hyp List.mem_cons_self))))))))
            (.impI (ho_eqTrans (ho_wk1 hb) (ho_ifZero_of_eq (.hyp List.mem_cons_self))))
        exact ho_iff_trans h1 hspec
      -- Transport `hcharX` and `hiffX` along `pullE` into `ty2 :: l2Ctx m k` and package `l2ExSet`!
      let X' : HOTerm (ty2 :: l2Ctx m k) ty1 := X.rename pullE
      have heEx : (isEx2 (.var (eVar (m := m) (k := k)))).rename pullE = isEx2 (.var .vz) := by
        simp [isEx2, HOFormula.rename, hoIff, hoAnd, hoEx, hoNot, HOTerm.wk, HOTerm.rename,
          hoZero, liftRen, pullE_eVar]
      have hch' : HODerives TFull (isEx2 (.var .vz) :: (charCtx m k).map HOFormula.wk)
          (hoIsCharFn X') := by
        have h0 := hoDerives_rename (ξ := pullE) hcharX
        change HODerives TFull [(isEx2 (.var eVar)).rename pullE] _ at h0
        rw [heEx] at h0
        have ech : (hoIsCharFn X).rename pullE = hoIsCharFn X' := by
          simp [hoIsCharFn, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename, hoZero, hoOne,
            liftRen, X', hoTerm_rename_comp]
        rw [ech] at h0
        exact hoDerives_weaken h0 (fun _ hm => by simp only [List.mem_singleton] at hm; exact hm ▸ List.mem_cons_self)
      have hif' : HODerives TFull (isEx2 (.var .vz) :: (charCtx m k).map HOFormula.wk)
          (.all .zero (hoIff (.eq0 (.app X'.wk (.var .vz)) hoOne)
                             ((embedL2Formula φ).rename (liftRen HOVar.vs)))) := by
        have h0 := hoDerives_rename (ξ := pullE) hiffX
        change HODerives TFull [(isEx2 (.var eVar)).rename pullE] _ at h0
        rw [heEx] at h0
        have eφ : ((embedL2Formula φ).rename (inclE (m := m + 1) (k := k))).rename
              (liftRen (τ := .zero) (pullE (m := m) (k := k))) =
            (embedL2Formula φ).rename (liftRen HOVar.vs) := by
          refine (hoFormula_rename_comp (Γ₁ := l2Ctx (m + 1) k) (Γ₂ := .zero :: extCtx m k)
            (liftRen (τ := .zero) (pullE (m := m) (k := k)))
            (inclE (m := m + 1) (k := k)) (embedL2Formula φ)).trans ?_
          exact hoFormula_rename_ext (fun v => by
            cases v with | vz => rfl | vs w => exact congrArg HOVar.vs (pullE_incl w)) _
        have eall : (HOFormula.all .zero (hoIff (.eq0 (.app X.wk (.var .vz)) hoOne)
            ((embedL2Formula φ).rename inclE))).rename pullE =
            .all .zero (hoIff (.eq0 (.app X'.wk (.var .vz)) hoOne)
              ((embedL2Formula φ).rename (liftRen HOVar.vs))) := by
          have eX : (X.wk (τ := .zero)).rename (liftRen (τ := .zero) pullE) = X'.wk := by
            simp only [HOTerm.wk, X', hoTerm_rename_comp]; rfl
          have eiff : ∀ {Γ' Γ'' : List Ty} (ξ : ∀ {σ}, HOVar Γ' σ → HOVar Γ'' σ)
              (α β : HOFormula Γ'), (hoIff α β).rename ξ = hoIff (α.rename ξ) (β.rename ξ) :=
            fun _ _ _ => rfl
          simp only [HOFormula.rename, eiff, HOTerm.rename, hoOne, liftRen, eX]
          exact congrArg (HOFormula.all .zero) (congrArg (hoIff _) eφ)
        rw [eall] at h0
        exact hoDerives_weaken h0 (fun _ hm => by
          simp only [List.mem_singleton] at hm; exact hm ▸ List.mem_cons_self)
      have egoal : (embedL2Formula (l2ExSet (.allNat (l2Iff (.mem (.var 0) 0) φ.wkSet)))).wk (τ := ty2) =
          hoNot (.all ty1 (.imp (hoIsCharFn (.var .vz))
            (hoNot (.all .zero (hoIff (.eq0 (.app (.var (.vs .vz)) (.var .vz)) hoOne)
              ((embedL2Formula φ).rename (liftRen (fun v => .vs (.vs v))))))))) := by
        have ech : (hoIsCharFn (.var .vz : HOTerm (ty1 :: l2Ctx m k) ty1)).rename
            (liftRen (τ := ty1) (HOVar.vs (τ := ty2))) = hoIsCharFn (.var .vz) := by
          simp [hoIsCharFn, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename, hoZero, hoOne,
            liftRen]
        have eps : liftRen (τ := .zero) (liftRen (τ := ty1) (HOVar.vs (τ := ty2)))
            (liftRen (τ := .zero) (pushSetVar (m := m) (k := k))
              (l2SetVar (m := m + 1) (k := k + 1) 0)) = .vs .vz := by
          change HOVar.vs (liftRen (HOVar.vs (τ := ty2)) (pushSetVar (l2SetVar (m := m) 0))) = _
          rw [pushSetVar_set (m := m) 0]; rfl
        have ewk : ((embedL2Formula φ.wkSet).rename
              (liftRen (τ := .zero) (pushSetVar (m := m) (k := k)))).rename
            (liftRen (τ := .zero) (liftRen (τ := ty1) (HOVar.vs (τ := ty2)))) =
            (embedL2Formula φ).rename (liftRen (τ := .zero) (fun v => .vs (.vs v))) := by
          rw [L2Formula.wkSet, embedL2Formula_rename]
          refine (hoFormula_rename_comp
            (liftRen (τ := .zero) (liftRen (τ := ty1) (HOVar.vs (τ := ty2))))
            (liftRen (τ := .zero) (pushSetVar (m := m) (k := k))) _).trans ?_
          refine (hoFormula_rename_comp (Γ₂ := .zero :: l2Ctx m (k + 1)) _
            (mapL2Ren (m := m + 1) (m' := m + 1) id Fin.succ) (embedL2Formula φ)).trans ?_
          refine hoFormula_rename_ext (fun v => ?_) _
          cases v with
          | vz => rfl
          | vs w =>
              change liftRen (liftRen (HOVar.vs (τ := ty2)))
                (liftRen (pushSetVar (m := m) (k := k))
                  (mapL2Ren (fun i => (id i).succ) Fin.succ w)) = .vs (.vs (.vs w))
              rw [mapL2Ren_succNat id Fin.succ w]
              change HOVar.vs (liftRen (HOVar.vs (τ := ty2))
                (pushSetVar (mapL2Ren id Fin.succ w))) = .vs (.vs (.vs w))
              rw [mapL2Ren_wkSet w]; rfl
        have emem : HOFormula.eq0
            (((HOTerm.var (l2SetVar (m := m + 1) (k := k + 1) 0)).app
              (embedL2Term (L2Term.var 0))).rename
                (liftRen (τ := .zero) (pushSetVar (m := m) (k := k))) |>.rename
                (liftRen (τ := .zero) (liftRen (τ := ty1) (HOVar.vs (τ := ty2)))))
            ((hoOne.rename (liftRen (τ := .zero) (pushSetVar (m := m) (k := k)))).rename
                (liftRen (τ := .zero) (liftRen (τ := ty1) (HOVar.vs (τ := ty2))))) =
            .eq0 (.app (.var (.vs .vz)) (.var .vz)) hoOne := by
          change HOFormula.eq0 (.app (.var _) (.var .vz)) hoOne = _
          exact eps ▸ rfl
        simp only [l2ExSet, l2Not, l2Iff, l2And, embedL2Formula, HOFormula.wk, hoNot, hoIff,
          hoAnd, HOFormula.rename, ech, ewk]
        exact congrArg (fun α : HOFormula (.zero :: ty1 :: ty2 :: l2Ctx m k) =>
          (HOFormula.all ty1 ((hoIsCharFn (.var .vz)).imp
            ((HOFormula.all .zero
              (((α.imp ((embedL2Formula φ).rename (liftRen (fun v => .vs (.vs v))))).imp
                ((((embedL2Formula φ).rename (liftRen (fun v => .vs (.vs v)))).imp α).imp
                  .falsum)).imp .falsum)).imp .falsum))).imp .falsum) emem
      rw [egoal]; refine .impI ?_
      let goalNeg : HOFormula (ty2 :: l2Ctx m k) := HOFormula.all ty1 (.imp (hoIsCharFn (.var .vz))
        (hoNot (.all .zero (hoIff (.eq0 (.app (.var (.vs .vz)) (.var .vz)) hoOne)
          ((embedL2Formula φ).rename (liftRen (fun v => .vs (.vs v))))))))
      have hhyp : HODerives TFull
          (goalNeg :: isEx2 (.var .vz) :: (charCtx m k).map HOFormula.wk) goalNeg :=
        .hyp List.mem_cons_self
      have hinst0 := HODerives.allE X' hhyp
      have eφ3 : ((embedL2Formula φ).rename
            (liftRen (τ := .zero) (fun {σ} (v : HOVar (l2Ctx m k) σ) =>
              HOVar.vs (τ := ty1) (HOVar.vs (τ := ty2) v)))).subst
          (liftSub (τ := .zero) (singleSub X')) =
          (embedL2Formula φ).rename (liftRen (τ := .zero) (HOVar.vs (τ := ty2))) := by
        refine (hoFormula_subst_rename (Γ₁ := .zero :: l2Ctx m k)
          _ (liftSub (τ := .zero) (singleSub X')) (embedL2Formula φ)).trans ?_
        have ren_sub : ∀ {Γ Δ : List Ty} (ξ : ∀ {σ}, HOVar Γ σ → HOVar Δ σ) (ψ : HOFormula Γ),
            ψ.rename ξ = ψ.subst (fun v => .var (ξ v)) := by
          intro Γ Δ ξ ψ; induction ψ generalizing Δ with
          | falsum => rfl
          | eq0 _ _ =>
              have ht : ∀ {σ} (u : HOTerm _ σ), u.rename ξ = u.subst (fun v => .var (ξ v)) :=
                fun u => by induction u <;> simp [HOTerm.rename, HOTerm.subst, *]
              simp [HOFormula.rename, HOFormula.subst, ht]
          | lt0 _ _ =>
              have ht : ∀ {σ} (u : HOTerm _ σ), u.rename ξ = u.subst (fun v => .var (ξ v)) :=
                fun u => by induction u <;> simp [HOTerm.rename, HOTerm.subst, *]
              simp [HOFormula.rename, HOFormula.subst, ht]
          | imp _ _ i1 i2 => simp [HOFormula.rename, HOFormula.subst, i1, i2]
          | all τ β ih =>
              simp only [HOFormula.rename, HOFormula.subst, ih]
              exact congrArg (HOFormula.all τ)
                (hoFormula_subst_ext (fun v => by cases v <;> rfl) β)
        refine (hoFormula_subst_ext (fun v => by cases v <;> rfl) (embedL2Formula φ)).trans
          (ren_sub _ _).symm
      have ech3 : (hoIsCharFn (.var .vz)).subst (singleSub X') = hoIsCharFn X' := by
        simp [hoIsCharFn, HOFormula.subst, hoOr, hoNot, HOTerm.wk, HOTerm.rename,
          HOTerm.subst, hoZero, hoOne, liftSub, singleSub]
      have hinst : HODerives TFull (goalNeg :: isEx2 (.var .vz) :: (charCtx m k).map HOFormula.wk)
          (.imp (hoIsCharFn X')
            (hoNot (.all .zero (hoIff (.eq0 (.app X'.wk (.var .vz)) hoOne)
              ((embedL2Formula φ).rename (liftRen HOVar.vs)))))) := by
        have eX' : (liftSub (τ := .zero) (singleSub X') (.vs .vz)) = X'.wk := rfl
        have evz : (liftSub (τ := .zero) (singleSub X') (HOVar.vz (σ := .zero))) = .var .vz := rfl
        simpa only [goalNeg, HOFormula.inst, hoNot, hoIff, hoAnd, HOFormula.subst, HOTerm.subst,
          hoOne, eX', evz, eφ3, ech3] using hinst0
      exact .impE (.impE hinst (ho_wk1 hch')) (ho_wk1 hif')

private lemma l2Derives_to_ho {m k : ℕ} {Δ : List (L2Formula m k)} {φ : L2Formula m k}
    (hd : L2Derives {ψ | ACA0 ψ} Δ φ) :
    HODerives TFull (charCtx m k ++ Δ.map embedL2Formula) (embedL2Formula φ) := by
  induction hd with
  | hyp hm => exact .hyp (List.mem_append_right _ (List.mem_map_of_mem hm))
  | @ax m' k' Δ' α hα =>
      have h0 := hoDerives_rename (ξ := mapL2Ren (m' := m') (k' := k') Fin.elim0 Fin.elim0)
        (ho_proves_aca0 hα)
      change HODerives TFull [] ((embedL2Formula α).rename (mapL2Ren Fin.elim0 Fin.elim0)) at h0
      rw [← embedL2Formula_rename] at h0
      exact hoDerives_weaken h0 (fun _ h => nomatch h)
  | impI _ ih =>
      exact .impI (hoDerives_weaken ih (fun _ hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ h3)))
  | impE _ _ i1 i2 => exact .impE i1 i2
  | dne _ ih => exact .dne ih
  | allNatI _ ih =>
      refine .allI (hoDerives_weaken ih (fun _ hm => ?_))
      rw [List.map_append]
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_map.mp h2 with ⟨β, hβ, rfl⟩
        rcases List.mem_map.mp hβ with ⟨γ, hγ, rfl⟩
        rw [embedL2Formula_wkNat]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hγ))
  | allNatE u _ ih =>
      rw [embedL2Formula_instNat]; exact .allE (embedL2Term u) ih
  | @allSetI m' k' Δ' β _ ih =>
      refine .allI (.impI ?_)
      have h1 := hoDerives_rename (ξ := pushSetVar) ih
      refine hoDerives_weaken h1 (fun _ hm => ?_)
      rcases List.mem_map.mp hm with ⟨θ, hθ, rfl⟩
      rcases List.mem_append.mp hθ with hc | hd'
      · -- Show `(charCtx m' (k' + 1)).map (rename pushSetVar) ⊆ hoIsCharFn v0 :: (charCtx m' k').map wk`!
        have hchar : ∀ {m₁ k₁} {α : HOFormula (l2Ctx m₁ (k₁ + 1))},
            α ∈ charCtx m₁ (k₁ + 1) →
            α.rename pushSetVar ∈ hoIsCharFn (.var .vz) :: (charCtx m₁ k₁).map HOFormula.wk := by
          intro m₁ k₁ α hα
          induction m₁ with
          | zero =>
              have e : α.rename (pushSetVar (m := 0) (k := k₁)) = α :=
                (hoFormula_rename_ext (g := fun v => v) (fun _ => rfl) α).trans
                  (hoFormula_rename_id α)
              exact e.symm ▸ hα
          | succ m₁ ih1 =>
              rcases List.mem_map.mp hα with ⟨α₀, hα₀, rfl⟩
              have heq : (α₀.wk (τ := .zero)).rename (pushSetVar (m := m₁ + 1) (k := k₁)) =
                  (α₀.rename (pushSetVar (m := m₁) (k := k₁))).rename
                    (liftRen (τ := ty1) (HOVar.vs (τ := .zero))) := by
                refine (hoFormula_rename_comp (Γ₂ := .zero :: l2Ctx m₁ (k₁ + 1))
                  (pushSetVar (m := m₁ + 1) (k := k₁)) HOVar.vs α₀).trans ?_
                refine Eq.symm ((hoFormula_rename_comp
                  (liftRen (τ := ty1) (HOVar.vs (τ := .zero)))
                  (pushSetVar (m := m₁) (k := k₁)) α₀).trans ?_)
                refine hoFormula_rename_ext (fun w => Eq.symm ?_) α₀
                rw [pushSetVar_vs]; cases pushSetVar w <;> rfl
              rw [heq]
              rcases List.mem_cons.mp (ih1 hα₀) with he0 | hrest
              · rw [he0]
                have : (hoIsCharFn (.var .vz : HOTerm (ty1 :: l2Ctx m₁ k₁) ty1)).rename
                    (liftRen (τ := ty1) (HOVar.vs (τ := .zero))) = hoIsCharFn (.var .vz) := by
                  simp [hoIsCharFn, HOFormula.rename, hoOr, hoNot, HOTerm.wk, HOTerm.rename,
                    hoZero, hoOne, liftRen]
                rw [this]; exact List.mem_cons_self
              · rcases List.mem_map.mp hrest with ⟨δ, hδ, heδ⟩
                rw [← heδ]
                have : (δ.wk (τ := ty1)).rename (liftRen (τ := ty1) (HOVar.vs (τ := .zero))) =
                    (δ.wk (τ := .zero)).wk (τ := ty1) := by
                  unfold HOFormula.wk
                  rw [hoFormula_rename_comp, hoFormula_rename_comp]
                  exact hoFormula_rename_ext (fun _ => rfl) _
                rw [this]
                exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hδ))
        rcases List.mem_cons.mp (hchar hc) with he0 | hrest
        · rw [he0]; exact List.mem_cons_self
        · rw [List.map_append]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hrest)
      · rcases List.mem_map.mp hd' with ⟨γ, hγ, rfl⟩
        rcases List.mem_map.mp hγ with ⟨δ, hδ, rfl⟩
        have heq : (embedL2Formula δ.wkSet).rename pushSetVar = (embedL2Formula δ).wk := by
          rw [L2Formula.wkSet, embedL2Formula_rename, hoFormula_rename_comp, HOFormula.wk]
          exact hoFormula_rename_ext (fun v => mapL2Ren_wkSet v) _
        rw [heq, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_map_of_mem hδ)))
  | @allSetE m' k' Δ' β X _ ih =>
      rw [embedL2Formula_instSet]
      have h1 := HODerives.allE (.var (l2SetVar X)) ih
      have ech : (hoIsCharFn (.var .vz : HOTerm (ty1 :: l2Ctx m' k') ty1)).inst
            (.var (l2SetVar X)) = hoIsCharFn (.var (l2SetVar X)) := by
        simp [hoIsCharFn, HOFormula.inst, HOFormula.subst, hoOr, hoNot, HOTerm.wk, HOTerm.rename,
          HOTerm.subst, hoZero, hoOne, liftSub, singleSub]
      have h1' : HODerives TFull (charCtx m' k' ++ Δ'.map embedL2Formula)
          (.imp (hoIsCharFn (.var (l2SetVar X)))
            (((embedL2Formula β).rename pushSetVar).inst (.var (l2SetVar X)))) := by
        unfold HOFormula.inst at ech
        simpa only [HOFormula.inst, HOFormula.subst, ech] using h1
      exact .impE h1' (.hyp (List.mem_append_left _ (charCtx_mem X)))
  | eqRefl t => exact .eqRefl (embedL2Term t)
  | eqSubst β _ _ i1 i2 =>
      rw [embedL2Formula_instNat] at i2 ⊢
      exact .eqSubst (embedL2Formula β) i1 i2

/-- Every theorem of `ACA_0` is provable in `ACA_0^ω + ¬NIN` under `embedL2`. -/
private theorem aca0_embeds_aca0Omega (φ : L2Sentence)
    (h : L2Provable {ψ | ACA0 ψ} φ) :
    HOProvable (ACA0Omega ∪ {notNinAx}) (embedL2 φ) :=
  l2Derives_to_ho h

end ExtensionDir

/-- Main theorem (affirmative solution to MO 513280): `ACA_0^ω + ¬NIN` is a conservative extension
of `ACA_0` for all sentences of second-order arithmetic. -/
theorem mathoverflow_513280 :
    ∀ φ : L2Sentence,
      HOProvable (ACA0Omega ∪ {notNinAx}) (embedL2 φ) ↔ L2Provable {ψ | ACA0 ψ} φ :=
  fun φ => ⟨aca0Omega_notNin_conservative φ, aca0_embeds_aca0Omega φ⟩

end Mathoverflow513280

theorem OMA.solution : type_of% @OMA.S_mo_513280.main :=
  Mathoverflow513280.mathoverflow_513280
