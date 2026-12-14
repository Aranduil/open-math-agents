import OMAReductions.R_arxiv_2604_04505_R1
import Mathlib

namespace OMA.R_arxiv_2604_04505_R1_H3_R1
open OMA.S_arxiv_2604_04505
open OMA.R_arxiv_2604_04505_R1

/-- Find a common stability weight on idempotent ranks. The new modules
may differ from the input sequence. No endomorphism condition is imposed
on them, and stability only tests single modules. -/
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Finite K] [Ring A] [Algebra K A] [Module.Finite K A],
    4 ≤ Module.finrank K A → (∃ x y : A, x * y ≠ y * x) → ¬ IsLocalRing A →
    (∃ M : ℕ → RightModule K A,
      (∀ i, IsBrick (M i) ∧ 2 ≤ (M i).1 ∧
        ∃ U : Submodule K (Fin (M i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
          ∀ (a : Aᵐᵒᵖ) (v : Fin (M i).1 → K), v ∈ U → (M i).2 a v ∈ U) ∧
      StrictMono (fun i => (M i).1) ∧ ∀ i j, i ≠ j → ¬ Isomorphic (M i) (M j)) →
    ∃ (d : ℕ) (e : Fin d → Aᵐᵒᵖ) (w : Fin d → ℤ) (N : ℕ → RightModule K A),
      (∀ r, e r * e r = e r) ∧ StrictMono (fun i => (N i).1) ∧
      ∀ i, 0 < (N i).1 ∧
        let θ := fun U : Submodule K (Fin (N i).1 → K) =>
          ∑ r, w r * (Module.finrank K (U.map ((N i).2 (e r))) : ℤ)
        θ ⊤ = 0 ∧ ∀ U, U ≠ ⊥ → U ≠ ⊤ →
          (∀ a v, v ∈ U → (N i).2 a v ∈ U) → θ U < 0

/-- Rank additivity on an idempotent summand of an intertwining map.
This only involves two linear operators and works over any field. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ)
    (T : Module.End K (Fin m → K)) (S : Module.End K (Fin n → K))
    (f : (Fin m → K) →ₗ[K] (Fin n → K)),
    T * T = T → S * S = S → (∀ x, f (T x) = S (f x)) →
    Module.finrank K ((⊤ : Submodule K (Fin m → K)).map T) =
      Module.finrank K ((LinearMap.ker f).map T) + Module.finrank K ((LinearMap.range f).map S)

theorem main : H1 → H2 → OMA.R_arxiv_2604_04505_R1.H3 := by
  intro find ranks K A _ _ _ _ _ hdim hnc hloc hseq
  obtain ⟨d, e, w, N, he, inc, stable⟩ := find K A hdim hnc hloc hseq
  let θ := fun (i : ℕ) (U : Submodule K (Fin (N i).1 → K)) =>
    ∑ r, w r * (Module.finrank K (U.map ((N i).2 (e r))) : ℤ)
  have bot (i : ℕ) : θ i ⊥ = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have hb : (⊥ : Submodule K (Fin (N i).1 → K)).map ((N i).2 (e r)) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      change x = 0 at hx
      rw [hx, map_zero]
      exact zero_mem _
    rw [hb]
    simp
  have bound (i : ℕ) (U : Submodule K (Fin (N i).1 → K))
      (inv : ∀ a v, v ∈ U → (N i).2 a v ∈ U) :
      θ i U ≤ 0 ∧ (θ i U = 0 → U = ⊥ ∨ U = ⊤) := by
    by_cases h : U = ⊥
    · subst U
      exact ⟨(bot i).le, fun _ => Or.inl rfl⟩
    by_cases t : U = ⊤
    · subst U
      exact ⟨(stable i).2.1.le, fun _ => Or.inr rfl⟩
    have neg : θ i U < 0 := (stable i).2.2 U h t inv
    exact ⟨neg.le, fun z => (neg.ne z).elim⟩
  have bij (i j : ℕ) (f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K))
      (hf : Intertwines (N i) (N j) f) (hne : f ≠ 0) : Function.Bijective f := by
    have add : θ i ⊤ = θ i (LinearMap.ker f) + θ j (LinearMap.range f) := by
      unfold θ
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hr := ranks K _ _ ((N i).2 (e r)) ((N j).2 (e r)) f
        (by rw [← map_mul, he]) (by rw [← map_mul, he]) (hf (e r))
      rw [hr, Nat.cast_add, mul_add]
    have hker := bound i _ (ker_invariant_of_intertwines hf)
    have him := bound j _ (range_invariant_of_intertwines hf)
    have zero : θ i ⊤ = 0 := (stable i).2.1
    have hk := (hker.2 (by linarith [him.1])).resolve_right
      (fun h => hne (LinearMap.ker_eq_top.mp h))
    have hi := (him.2 (by linarith [hker.1])).resolve_left
      (fun h => hne (LinearMap.range_eq_bot.mp h))
    exact ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hi⟩
  refine ⟨N, fun i => ⟨(stable i).1, bij i i⟩, ?_⟩
  intro i j hij f hf
  by_contra hne
  have iso : Isomorphic (N i) (N j) := ⟨LinearEquiv.ofBijective f (bij i j f hf hne), hf⟩
  exact hij (inc.injective (dim_eq_of_isomorphic iso))

end OMA.R_arxiv_2604_04505_R1_H3_R1
