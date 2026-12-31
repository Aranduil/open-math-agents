import OMAReductions.R_oeis_a365215_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a365215_R1_H2_R1
open Finset OMA.S_oeis_a365215
open scoped Classical
noncomputable section

private theorem period {a M u q : ℕ} (hq : 0 < q) (step : a^(u+q) ≡ a^u [MOD M])
    (k : ℕ) (hk : u ≤ k) : ∃ t, u ≤ t ∧ t < u+q ∧ a^k ≡ a^t [MOD M] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k < u+q
    · exact ⟨k,hk,e,Nat.ModEq.refl _⟩
    obtain ⟨v,ev⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    obtain ⟨t,b,g,r⟩ := ih (u+v) (by omega) (by omega)
    refine ⟨t,b,g,Nat.ModEq.trans ?_ r⟩
    rw [ev,pow_add,pow_add a u v]
    exact step.mul_right _

private theorem binary (n : ℕ) :
    ∃ l : List ℕ, l.length = (Nat.digits 2 n).count 1 ∧ (l.map (fun a => 2^a)).sum = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨[],by simp [hn]⟩
    obtain ⟨l,hl,e⟩ := ih (n/2) (by omega)
    let v := l.map Nat.succ
    have shift (s : List ℕ) :
        ((s.map Nat.succ).map (fun a => (2:ℕ)^a)).sum = 2*(s.map (fun a => 2^a)).sum := by
      induction s with
      | nil => simp
      | cons a s h =>
        simp only [List.map_cons,List.sum_cons,pow_succ,h]
        ring
    have d : (v.map (fun a => (2:ℕ)^a)).sum = 2*(n/2) := by unfold v; rw [shift,e]
    have len : v.length = (Nat.digits 2 (n/2)).count 1 := by simpa [v] using hl
    rw [Nat.digits_def' (by decide) (by omega : 0 < n)]
    rcases show n%2=0 ∨ n%2=1 by omega with r|r
    · refine ⟨v,?_,by omega⟩
      simp [r,len]
    · refine ⟨0::v,?_,?_⟩
      · simp [r,len]
      · simp only [List.map_cons,List.sum_cons,pow_zero,d]
        omega

private theorem compress {M u q : ℕ} (hq : 0 < q) (step : 2^(u+q) ≡ 2^u [MOD M])
    (l : List ℕ) :
    ∃ z : List ℕ, z.length = l.length ∧ (∀ a ∈ z, a < u+q) ∧
      (l.map (fun a => 2^a)).sum ≡ (z.map (fun a => 2^a)).sum [MOD M] := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,Nat.ModEq.refl _⟩
  | cons a l ih =>
    obtain ⟨z,hl,hz,e⟩ := ih
    have ex : ∃ b : ℕ, b < u+q ∧ 2^a ≡ 2^b [MOD M] := by
      by_cases h : u ≤ a
      · obtain ⟨b,_,lb,r⟩ := period hq step a h
        exact ⟨b,lb,r⟩
      exact ⟨a,by omega,Nat.ModEq.refl _⟩
    obtain ⟨b,lb,r⟩ := ex
    refine ⟨b::z,by simp [hl],?_,?_⟩
    · simp [lb]
      exact hz
    · simp only [List.map_cons,List.sum_cons]
      exact r.add e

def H1 : Prop :=
  ∀ i : Fin 28, 0 ≤ L.getD i.val 0 →
    ones (L.getD i.val 0).toNat = 23+i.val ∧
    ∀ k : Fin 68, ones k.val = 23+i.val → k.val ≤ (L.getD i.val 0).toNat

def H2 : Prop :=
  ∃ M p u q : ℕ, 1 < M ∧ 0 < p ∧ 0 < q ∧
    3^(68+p) ≡ 3^68 [MOD M] ∧ 2^(u+q) ≡ 2^u [MOD M] ∧
    ∀ t : ℕ, 68 ≤ t → t < 68+p → ∀ l : List ℕ, l.length ≤ 49 →
      (∀ v ∈ l, v < u+q) → ¬ (3^t ≡ (l.map (fun a => 2^a)).sum [MOD M])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table : H1 := by
  unfold H1
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a365215_R1.H2 := by
  intro finite cert i hi pos
  have small := finite ⟨i,hi⟩ pos
  refine ⟨small.1,?_⟩
  intro k hit
  change ones k = 23+i at hit
  by_cases b : k < 68
  · exact small.2 ⟨k,b⟩ hit
  have s : i < 27 := by
    by_contra! late
    have t : i = 27 := by omega
    subst i
    exact (by decide : ¬ 0 ≤ L.getD 27 0) pos
  obtain ⟨M,p,u,q,_,hp,hq,h3,h2,sep⟩ := cert
  obtain ⟨t,tl,tu,et⟩ := period hp h3 k (by omega)
  obtain ⟨l,len,eq⟩ := binary (3^k)
  obtain ⟨z,hz,cap,e⟩ := compress hq h2 l
  change l.length = ones k at len
  rw [eq] at e
  exact False.elim (sep t tl tu z (by omega) cap (et.symm.trans e))

end
end OMA.R_oeis_a365215_R1_H2_R1
