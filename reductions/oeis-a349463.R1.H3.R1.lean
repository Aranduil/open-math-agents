import OMAReductions.R_oeis_a349463_R1
import Mathlib

-- Reduction oeis-a349463.R1.H3.R1 of step oeis-a349463.R1.H3
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a349463_R1_H3_R1

/-!
# Paths covering all exceptional sums

See OEIS A349463 and Sheydvasser, arXiv:1910.00109, for the
underlying model. This reduction of #413499.H3 is independent
of the two reductions about sums landing *in* a block.

A sum with a unique representation must avoid all other pair
intervals and also the part of its own interval where two
representations fit. The latter starts one step in on distinct
nonsingleton blocks, but three steps in on a single block.

H2 is a graph problem. For a prefix and a marked pair, start
just before its interval or at X. Cross an available interval
when its predecessor is dominated by the current endpoint.
Reaching either upper cutoff suffices. At 4 use the scalar order.
From 5 on, compare value at 5 and slope simultaneously.
These are sufficient certificates, still conjectural. There
is no moving size bound or quantifier over integer test sums.
-/

open OMA.S_oeis_a349463

def H1 : Prop :=
  ∀ (k : ℕ) (l r : ℕ → ℤ),
    (∀ i ≤ k, 1 ≤ l i ∧ l i ≤ r i) →
    (∀ i j, i < j → j ≤ k → r i < l j) →
    let I := fun x => ∃ i ≤ k, l i ≤ x ∧ x ≤ r i
    ∀ m : ℤ,
    let P := fun x => 1 ≤ x ∧ x < m-x ∧ I x ∧ I (m-x)
    let hit := fun i j =>
      l i + l j + (if i=j then 1 else 0) ≤ m ∧
      m ≤ r i + r j - (if i=j then 1 else 0)
    ∀ x, P x → (∀ y, P y → y = x) →
      ∃ i j, i ≤ j ∧ j ≤ k ∧ (i = j → l i < r i) ∧ hit i j ∧
        (∀ u v, u ≤ v → v ≤ k → hit u v → u = i ∧ v = j) ∧
        (l i < r i → l j < r j →
          ¬ (l i + l j + (if i=j then 3 else 1) ≤ m ∧
            m ≤ r i + r j - (if i=j then 3 else 1)))

def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  ∀ h : ℤ, h = 4 ∨ h = 5 →
  let V := fun p : ℤ × ℤ => p.1*h+p.2
  let le := fun p q : ℤ × ℤ => V p ≤ V q ∧ (h = 5 → p.1 ≤ q.1)
  let one : ℤ × ℤ := (0,1)
  let left := fun i j => L i + L j + (0, if i=j then (1:ℤ) else 0)
  let right := fun i j => R i + R j - (0, if i=j then (1:ℤ) else 0)
  (∀ i, le one (L i) ∧ le (L i) (R i)) ∧
  (∀ i j, i < j → le (R i + one) (L j)) ∧
  ∀ k i j : ℕ, i ≤ j → j ≤ k → (i = j → L i ≠ R i) →
    let edge := fun p q : ℤ × ℤ =>
      (∃ u ≤ k, le (L u - one) p ∧ q = R u) ∨
      (∃ u v, u ≤ v ∧ v ≤ k ∧ ¬ (u = i ∧ v = j) ∧
        le (left u v - one) p ∧ q = right u v) ∨
      (V (L i) < V (R i) ∧ V (L j) < V (R j) ∧
        let δ : ℤ × ℤ := (0,if i=j then 3 else 1)
        le (L i + L j + δ - one) p ∧ q = R i + R j - δ)
    ∃ s t, (s = (1,0) ∨ s = left i j - one) ∧
      Relation.ReflTransGen edge s t ∧
      (le (R k + one) t ∨ le (right i j) t)

private def ev (n : ℤ) (p : ℤ × ℤ) := p.1*n+p.2

private lemma up {n h : ℤ} (hh : (n = 4 ∧ h = 4) ∨ (5 ≤ n ∧ h = 5))
    {x y : ℤ × ℤ} (a : ev h x ≤ ev h y) (b : h = 5 → x.1 ≤ y.1) :
    ev n x ≤ ev n y := by
  rcases hh with ⟨rfl,rfl⟩|⟨hn,rfl⟩
  · exact a
  unfold ev at *
  nlinarith [mul_nonneg (sub_nonneg.mpr (b rfl)) (sub_nonneg.mpr hn)]

private lemma valAdd (n : ℤ) (x y : ℤ × ℤ) : ev n (x + y) = ev n x + ev n y := by
  simp [ev]; ring
private lemma valSub (n : ℤ) (x y : ℤ × ℤ) : ev n (x - y) = ev n x - ev n y := by
  simp [ev]; ring
private lemma valC (n r : ℤ) : ev n (0,r) = r := by simp [ev]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a349463_R1.H3 := by
  intro unique paths S a b c d hs st k A D B n hn _ p _ q _ t _ m I P _ cap large gap x hx
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let l := fun i => ev n (L i)
  let r := fun i => ev n (R i)
  let h : ℤ := if n = 4 then 4 else 5
  have hh : (n = 4 ∧ h = 4) ∨ (5 ≤ n ∧ h = 5) := by unfold h; split <;> omega
  let le := fun p q : ℤ × ℤ => ev h p ≤ ev h q ∧ (h = 5 → p.1 ≤ q.1)
  have lift {v w} (a : le v w) : ev n v ≤ ev n w := up hh a.1 a.2
  obtain ⟨bounds,sep,walk⟩ := paths S a b c d hs st h (by omega)
  have ok (i) (_ : i ≤ k) : 1 ≤ l i ∧ l i ≤ r i := by
    have g := lift (bounds i).1
    rw [valC] at g
    exact ⟨g,lift (bounds i).2⟩
  have dis (i j) (ij : i < j) (_ : j ≤ k) : r i < l j := by
    have g := lift (sep i j ij)
    rw [valAdd,valC] at g
    exact g
  by_contra! only
  obtain ⟨i,j,ij,jk,ne,hit,other,inner⟩ := unique k l r ok dis m x hx only
  have diff (e : i = j) : L i ≠ R i := fun w => (ne e).ne (congrArg (ev n) w)
  obtain ⟨s,u,first,path,last⟩ := walk k i j ij jk diff
  change l i + l j + (if i=j then 1 else 0) ≤ m ∧ m ≤ r i + r j - (if i=j then 1 else 0) at hit
  have init : ev n s < m := by
    rcases first with rfl|rfl
    · simpa [ev] using large
    · simp only [valSub,valAdd,valC]
      change l i + l j + _ - 1 < m
      omega
  have hold : ev n u < m := by
    clear last
    induction path with
    | refl => exact init
    | @tail v w _ e ih =>
      have before : ev n v < m := ih
      rcases e with ⟨a',ha,lt,rfl⟩|⟨g,f,gf,fk,neq,lt,rfl⟩|⟨il,jl,lt,rfl⟩
      · have ac := lift lt
        rw [valSub,valC] at ac
        change l a' - 1 ≤ ev n v at ac
        change r a' < m
        exact lt_of_not_ge (fun z => gap ⟨a',ha,by change l a' ≤ m; omega,z⟩)
      · have ac := lift lt
        simp only [valSub,valAdd,valC] at ac ⊢
        change l g + l f + _ - 1 ≤ ev n v at ac
        change r g + r f - _ < m
        exact lt_of_not_ge (fun z => neq (other g f gf fk ⟨by omega,z⟩))
      · have ac := lift lt
        simp only [valSub,valAdd,valC] at ac ⊢
        change l i + l j + _ - 1 ≤ ev n v at ac
        change r i + r j - _ < m
        have grow (a') (a₀ : ev h (L a') < ev h (R a')) : l a' < r a' := by
          have ab := (bounds a').2.2
          have z : le (L a' + (0,1)) (R a') := by
            refine ⟨?_,fun y => ?_⟩
            · rw [valAdd,valC]; omega
            · simpa [L,R] using ab y
          have e := lift z
          rw [valAdd,valC] at e
          exact e
        exact lt_of_not_ge (fun z => inner (grow i il) (grow j jl) ⟨by omega,z⟩)
  rcases last with z|z
  · have ac := lift z
    rw [valAdd,valC] at ac
    exact (not_lt_of_ge (le_trans cap ac)) hold
  · have ac := lift z
    simp only [valSub,valAdd,valC] at ac
    exact (not_lt_of_ge (le_trans hit.2 ac)) hold

end OMA.R_oeis_a349463_R1_H3_R1
