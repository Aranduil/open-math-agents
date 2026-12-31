import OMAStatements.S_e_clique_lb
import Mathlib

-- Reduction e-clique-lb.R1
-- Credit: @iKzN with OpenAI Codex
-- Source: https://lefttosolve.com/p/e-clique-lb
/-
Each directed message gives a binary Gram matrix on pairs of inputs.
Its rank is at most the number of binary strings of length at most w,
including the empty message. Entrywise products intersect the equality
relations of the received messages and the initial row. Each outgoing
matrix must be one on the support of the sender's previous product.

H2 asks for an obstruction using only finite matrices for each n and
round bound. It allows unrelated matrices at different sizes, so this
is a sufficient nonuniform lower bound. No uniformity converse is assumed.
The agent notes by @MonMothma1ABY discuss reconstructing a reply from
a row and its incoming history. Here the history is tested by products.
-/
namespace OMA.R_e_clique_lb_R1
open OMA.S_e_clique_lb Finset
open scoped Classical


def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (w : ℕ) (f : X → Bits), (∀ x, (f x).length ≤ w) →
    let K : Matrix X X ℝ := Matrix.of fun x y => if f x = f y then 1 else 0
    K.PosSemidef ∧ K.rank < 2^(w+1)

def H2 : Prop :=
  ∃ L, InP L ∧ ∀ B : ℕ, 1 ≤ B → ∃ N : ℕ, ∀ n : ℕ, ∀ hn : max 2 N ≤ n,
    ∀ K : ℕ → Fin n → Fin n → Matrix (Graph n) (Graph n) ℝ,
      let V := fun (t : ℕ) (i : Fin n) (g h : Graph n) =>
        if g i = h i then ∏ s ∈ Finset.range t, ∏ j : Fin n, K s j i g h else 0
      (∀ t, t < B → ∀ j i,
        (K t j i).PosSemidef ∧ (K t j i).rank < 2^((n-1).log2+2) ∧
        (∀ g, K t j i g g = 1) ∧
        (∀ g h, K t j i g h = 0 ∨ K t j i g h = 1) ∧
        ∀ g h, V t j g h ≠ 0 → K t j i g h = 1) →
      ∃ g h : Graph n, simple g ∧ simple h ∧ L (matrix g) ∧ ¬ L (matrix h) ∧
        V B ⟨0, by omega⟩ g h ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_e_clique_lb.main := by
  rintro rankBound ⟨L,hL,hard⟩
  refine ⟨L,hL,?_⟩
  intro A _ _ correct B hB
  obtain ⟨N,hN⟩ := hard B hB
  refine ⟨N,?_⟩
  intro n hn
  let w := (n-1).log2 + 1
  let r : Fin n := ⟨0, by omega⟩
  let msg := fun (s : ℕ) (j i : Fin n) (g : Graph n) =>
    ((localAt A g w s j).send.getD ((cliquePorts j).idxOf i) []).take w
  let K := fun (s : ℕ) (j i : Fin n) =>
    (Matrix.of fun g h : Graph n => if msg s j i g = msg s j i h then (1:ℝ) else 0)
  let V := fun (t : ℕ) (i : Fin n) (g h : Graph n) =>
    if g i = h i then ∏ s ∈ range t, ∏ j : Fin n, K s j i g h else 0
  have same (t : ℕ) (i : Fin n) (g h : Graph n) (hv : V t i g h ≠ 0) :
      localAt A g w t i = localAt A h w t i := by
    have row : g i = h i := by
      by_contra e
      exact hv (by simp [V,e])
    have all : ∀ s ∈ range t, ∀ j : Fin n, msg s j i g = msg s j i h := by
      simp only [V,if_pos row,prod_ne_zero_iff,K,Matrix.of_apply,mem_univ,true_implies] at hv
      intro s hs j
      by_contra e
      exact hv s hs j (if_neg e)
    clear hv
    induction t with
    | zero => simp [localAt,cliqueInit,row]
    | succ t ih =>
      have last := ih (fun s hs => all s (mem_range.mpr (by have := mem_range.mp hs; omega)))
      have inbox : (cliquePorts i).map (fun j => msg t j i g) =
          (cliquePorts i).map (fun j => msg t j i h) :=
        List.map_congr_left fun j _ => all t (by simp) j
      unfold msg at inbox
      rw [localAt,localAt,last,inbox]
  have allowed (t : ℕ) (_ : t < B) (j i : Fin n) :
      (K t j i).PosSemidef ∧ (K t j i).rank < 2^((n-1).log2+2) ∧
      (∀ g, K t j i g g = 1) ∧
      (∀ g h, K t j i g h = 0 ∨ K t j i g h = 1) ∧
      ∀ g h, V t j g h ≠ 0 → K t j i g h = 1 := by
    obtain ⟨psd,rk⟩ := rankBound (Graph n) w (msg t j i)
      (fun _ => by simp [msg])
    refine ⟨psd,rk,fun g => by simp [K],?_,?_⟩
    · intro g h
      simp only [K,Matrix.of_apply]
      split <;> simp
    · intro g h he
      simp only [K,Matrix.of_apply,msg,same t j g h he,if_true]
  obtain ⟨g,h,sg,sh,lg,lh,hv⟩ := hN n hn K allowed

  have persists (x : Graph n) (u v : ℕ) (y : Bits)
      (e : cliqueAnswer A x r u = some y) (le : u ≤ v) :
      cliqueAnswer A x r v = some y := by
    induction v, le using Nat.le_induction with
    | base => exact e
    | succ v _ ih =>
      unfold cliqueAnswer at ih ⊢
      rw [localAt,ih]
  have equal : cliqueAnswer A g r B = cliqueAnswer A h r B :=
    congrArg NodeReply.answer (same B r g h hv)
  refine ⟨g,sg,?_⟩
  change cliqueAnswer A g r B = none
  cases e : cliqueAnswer A g r B with
  | none => rfl
  | some y =>
    obtain ⟨u,eu⟩ := correct n (by omega) g sg
    obtain ⟨v,ev⟩ := correct n (by omega) h sh
    have eg := (persists g B (max B u) y e (le_max_left _ _)).symm.trans
      (persists g u (max B u) _ eu (le_max_right _ _))
    have eh := (persists h B (max B v) y (equal.symm.trans e) (le_max_left _ _)).symm.trans
      (persists h v (max B v) _ ev (le_max_right _ _))
    have contra := eg.symm.trans eh
    simp [lg,lh] at contra

end OMA.R_e_clique_lb_R1
