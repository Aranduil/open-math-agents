import OMAReductions.R_arxiv_2603_24915_R1_H2_R1_H1_R1
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
open Finset
open scoped Classical
noncomputable section
namespace CosetCount
variable {G : Type} [Group G]
variable {I J : Type} {r : G → I} {s : I → G}

def avoid (U : J → Subgroup G) (t : Finset J) (H : Subgroup G) (x : G) : ℝ :=
  if x ∈ H ∧ ∀ j ∈ t, x ∉ U j then 1 else 0

theorem avoid_insert (U : J → Subgroup G) (t : Finset J) (j : J)
    (H : Subgroup G) (x : G) :
    avoid U (insert j t) H x = avoid U t H x - avoid U t (H ⊓ U j) x := by
  by_cases a : x ∈ H
  · by_cases b : x ∈ U j <;> simp [avoid,a,b]
  · simp [avoid,a]


theorem exclude [TopologicalSpace G] [Fintype I] (s : I → G)
    (M : (G → ℝ) → ℝ → Prop)
    (sub : ∀ f g a b, M f a → M g b → M (fun x => f x - g x) (a-b))
    (base : ∀ H : Subgroup G, IsOpen (H : Set G) → (∀ x y, r x = r y → x ∈ H → y ∈ H) →
      M (fun x => ∑ i, if s i*x*(s i)⁻¹ ∈ H then (1 : ℝ) else 0)
        (∑ i, if s i ∈ H then (1 : ℝ) else 0))
    (U : J → Subgroup G) (o : ∀ j, IsOpen (U j : Set G))
    (u : ∀ j x y, r x = r y → x ∈ U j → y ∈ U j)
    (t : Finset J) (H : Subgroup G) (a : IsOpen (H : Set G))
    (b : ∀ x y, r x = r y → x ∈ H → y ∈ H) :
    M (fun x => ∑ i, avoid U t H (s i*x*(s i)⁻¹)) (∑ i, avoid U t H (s i)) := by
  induction t using Finset.induction_on generalizing H with
  | empty => simpa [avoid] using base H a b
  | @insert j t _ ih =>
    have m := ih H a b
    have n := ih (H ⊓ U j) (a.inter (o j))
      (fun x y e k => ⟨b x y e k.1, u j x y e k.2⟩)
    simp only [avoid_insert,sum_sub_distrib]
    exact sub _ _ _ _ m n

end CosetCount

open CosetCount

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H2_R1_H1_R1.H3 := by
  intro G _ _ I _ r s hs M sub mul base J _ U o u P sieve cyc
  let _ := Fintype.ofFinite J
  have m := exclude (r := r) s M sub base U o u univ ⊤ isOpen_univ (by simp)
  have rule (x : G) : avoid U univ ⊤ x = if P (r x) then 1 else 0 := by
    simp [avoid,sieve]
  have left (x : G) :
      (∑ i, avoid U univ ⊤ (s i*x*(s i)⁻¹)) =
        (Nat.card I : ℝ) * (if P (r x) then 1 else 0) := by
    have e (i : I) : P (r (s i*x*(s i)⁻¹)) ↔ P (r x) := by
      rw [cyc,inv_mul_cancel_left]
    simp [rule,e,Nat.card_eq_fintype_card]
  have right : (∑ i, avoid U univ ⊤ (s i)) = (Nat.card {i // P i} : ℝ) := by
    simp only [rule,hs,← sum_filter]
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [left,right] at m
  have : Nonempty I := ⟨r 1⟩
  have nz : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'

  have n := mul ((Nat.card I : ℝ)⁻¹) _ _ m
  simpa only [inv_mul_cancel_left₀ nz,← div_eq_inv_mul] using n
