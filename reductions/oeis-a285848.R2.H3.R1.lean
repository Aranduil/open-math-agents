import OMAReductions.R_oeis_a285848_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a285848_R2_H3_R1
open Finset OMA.S_oeis_a285848
open scoped Classical
noncomputable section

-- Oddness in H1 follows from @koganei's prefix_facts as used in the merged R2.H1 proof.
open Filter

private theorem oddCost (S : Finset ℕ) (b : ℕ) (bound : ∀ x ∈ S, 2*b < x ∧ Odd x) :
    S.card^2 + 2*b*S.card ≤ ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T less ih =>
    have ha := bound a (mem_insert_self _ _)
    have h (x) (hx : x ∈ T) := bound x (mem_insert_of_mem hx)
    have no : a ∉ T := fun e => (less a e).false
    have l : T.card ≤ a/2-b := by
      have inj : Set.InjOn (fun x : ℕ => x/2) T := by
        intro x hx y hy e
        change x/2=y/2 at e
        obtain ⟨u,hu⟩ := (h x hx).2
        obtain ⟨v,hv⟩ := (h y hy).2
        omega
      have s : T.image (fun x => x/2) ⊆ Ico b (a/2) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have lt := less x hx
        obtain ⟨u,hu⟩ := (h x hx).2
        obtain ⟨v,hv⟩ := ha.2
        have := (h x hx).1
        exact mem_Ico.mpr (by omega)
      have m := card_le_card s
      rwa [card_image_of_injOn inj,Nat.card_Ico] at m
    obtain ⟨v,hv⟩ := ha.2
    have z : 2*T.card+2*b+1 ≤ a := by omega
    rw [sum_insert no,card_insert_of_notMem no]
    nlinarith [ih h]

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA285848 a → ∀ i, 0 < i → Odd (a i)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA285848 a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ Icc 1 n, (a i : ℝ)) ≤ (1+ε)*n^2

theorem cost (oddOutputs : H1) :
  ∀ a : ℕ → ℕ, IsA285848 a → ∀ n : ℕ,
    n^2 + 2 * ((Icc 1 n).filter (fun j => 2*n < a j)).card^2 ≤ ∑ i ∈ Icc 1 n, a i := by
  intro a ha n
  have parity (i : ℕ) (hi : 0 < i) : Odd (a i) :=
    oddOutputs a ha i hi
  have part (T : Finset ℕ) (b : ℕ) (t : T ⊆ Icc 1 n) (lo : ∀ i ∈ T, 2*b < a i) :
      T.card^2 + 2*b*T.card ≤ ∑ i ∈ T, a i := by
    have pos (i : ℕ) (hi : i ∈ T) : 0 < i := (mem_Icc.mp (t hi)).1
    have inj : Set.InjOn a T := fun i hi j hj => ha.1.2.1 i j (pos i hi) (pos j hj)
    have z := oddCost (T.image a) b (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨lo i hi,parity i (pos i hi)⟩)
    rwa [card_image_of_injOn inj,sum_image inj] at z
  let P := fun i => 2*n < a i
  let A := Icc 1 n
  let L := (A.filter P).card
  let B := A.filter (fun i => ¬P i)
  have z : L + B.card = n := by
    have c : A.card = n := by simp [A,Nat.card_Icc]
    exact (card_filter_add_card_filter_not P).trans c
  have u := part (A.filter P) n (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have v := part B 0 (filter_subset _ _) (fun i hi =>
    ha.1.1 i (mem_Icc.mp (mem_filter.mp hi).1).1)
  change n^2+2*L^2 ≤ ∑ i ∈ A, a i
  rw [← sum_filter_add_sum_filter_not A P a]
  change L^2 + 2*n*L ≤ _ at u
  change _ ≤ _ + ∑ i ∈ B, a i
  nlinarith [congrArg (fun x : ℕ => x^2) z, congrArg (fun x : ℕ => x*L) z]

theorem main : H1 → H2 → OMA.R_oeis_a285848_R2.H3 := by
  intro h1 h2 a ha
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h2 a ha (ε^2) (by positivity),eventually_gt_atTop (0:ℕ)] with n bound hn
  let L := ((Icc 1 n).filter (fun j => 2*n < a j)).card
  have low := cost h1 a ha n
  have l : (n:ℝ)^2+2*(L:ℝ)^2 ≤ ∑ i ∈ Icc 1 n, (a i:ℝ) := by
    exact_mod_cast low
  change dist ((L:ℝ)/n) 0 < ε
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith [show 0 < ε^2*(n:ℝ)^2 by positivity]

end
end OMA.R_oeis_a285848_R2_H3_R1
