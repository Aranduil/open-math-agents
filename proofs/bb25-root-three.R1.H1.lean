import OMAReductions.R_bb25_root_three_R1
import Mathlib

open OMA.S_bb25_root_three
open OMA.R_bb25_root_three_R1
open Symbol

namespace OMA.P_bb25_root_three_R1_H1

def Event (q : State) (X Y : List Symbol) : Prop :=
  ∀ (t : ℕ) (L : List Symbol),
    run t = some ⟨q, L, X.headD s0, X.tail⟩ →
    ∃ u, t < u ∧ run u = some ⟨.A, L.tail, L.headD s0, Y⟩

lemma boundary (t : ℕ) (L : List Symbol)
    (h : run t = some ⟨.B, s1 :: L, s0, []⟩) :
    run (t + 4) = some ⟨.A, L.tail, L.headD s0, [s4, s3]⟩ := by
  have h₁ : run (t + 1) = some ⟨.B, L, s1, [s2]⟩ := hop h rfl
  have h₂ : run (t + 2) = some ⟨.A, s3 :: L, s2, []⟩ := hop h₁ rfl
  have h₃ : run (t + 3) = some ⟨.A, L, s3, [s3]⟩ := hop h₂ rfl
  exact hop h₃ rfl

end OMA.P_bb25_root_three_R1_H1

open OMA.P_bb25_root_three_R1_H1 in
theorem OMA.solution : OMA.R_bb25_root_three_R1.H1 := by
  unfold OMA.R_bb25_root_three_R1.H1
  refine ⟨Event, fun _ _ _ e => e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t L h
    exact ⟨t + 5, by omega, boundary (t + 1) L (hop h rfl)⟩
  · intro t L h
    exact ⟨t + 5, by omega, boundary (t + 1) L (hop h rfl)⟩
  · intro X Y e t L h
    have h₁ : run (t + 1) = some ⟨.B, s2 :: L, X.headD s0, X.tail⟩ := hop h rfl
    obtain ⟨u, hu, back⟩ := e (t + 1) (s2 :: L) h₁
    exact ⟨u + 1, by omega, hop back rfl⟩
  · intro X t L h
    exact ⟨t + 1, by omega, hop h rfl⟩
  · intro X t L h
    exact ⟨t + 1, by omega, hop h rfl⟩
  · intro X Y e t L h
    have h₁ : run (t + 1) = some ⟨.A, s3 :: L, X.headD s0, X.tail⟩ := hop h rfl
    obtain ⟨u, hu, back⟩ := e (t + 1) (s3 :: L) h₁
    exact ⟨u + 1, by omega, hop back rfl⟩
  · intro X Y e t L h
    have h₁ : run (t + 1) = some ⟨.A, s4 :: L, X.headD s0, X.tail⟩ := hop h rfl
    obtain ⟨u, hu, back⟩ := e (t + 1) (s4 :: L) h₁
    exact ⟨u + 1, by omega, hop back rfl⟩
  · intro X Y Z e d t L h
    have h₁ : run (t + 1) = some ⟨.B, s1 :: L, X.headD s0, X.tail⟩ := hop h rfl
    obtain ⟨u, hu, first⟩ := e (t + 1) (s1 :: L) h₁
    have h₂ : run (u + 1) = some ⟨.B, s2 :: L, Y.headD s0, Y.tail⟩ := hop first rfl
    obtain ⟨v, hv, second⟩ := d (u + 1) (s2 :: L) h₂
    exact ⟨v + 1, by omega, hop second rfl⟩