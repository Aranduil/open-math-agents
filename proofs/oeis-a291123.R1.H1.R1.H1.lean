import OMAReductions.R_oeis_a291123_R1_H1_R1

/-
# A291123(i): the ten exceptional indices for distinct odd primes

Credit: @retiredrats
Source: https://oeis.org/A291123
Use a small box on the five singleton fibres. In each other case
one of the two explicit representations uses the even prime.
-/
namespace Small291123
open OMA.S_oeis_a291123 OMA.R_oeis_a291123_R1_H1_R1

theorem unique (n p q r B : ℕ)
    (ok : p.Prime ∧ q ≤ r ∧ (p-1)^2+q^2+r^2=4*n+1 ∧ 4*n+1 < B^2)
    (cert : ∀ l : Fin (B+1), ∀ b c : Fin B, l.val.Prime → b.val ≤ c.val →
        (l.val-1)^2+b.val^2+c.val^2=4*n+1 → (l.val,b.val,c.val)=(p,q,r)) :
    a n=1 := by
  obtain ⟨hp,hq,eq,lt⟩ := ok
  unfold a
  apply Finset.card_eq_one.mpr
  refine ⟨(p,q,r),?_⟩
  ext ⟨l,b,c⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_singleton]
  constructor
  · rintro ⟨_,pl,bc,e⟩
    have small (k : ℕ) (h : k^2 ≤ 4*n+1) : k < B := by
      by_contra! he
      have := Nat.pow_le_pow_left he 2
      omega
    have x := small (l-1) (by omega)
    exact cert ⟨l,by omega⟩ ⟨b,small b (by omega)⟩ ⟨c,small c (by omega)⟩ pl bc e
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (l-1)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) b
    have := Nat.le_self_pow (by decide : 2 ≠ 0) c
    exact ⟨by omega,hp,hq,eq⟩

theorem single (n : ℕ) (h : a n=1) (e : n ∈ ({0,3,6,23,44} : Finset ℕ)) :
    0 < a n ∧ (a n=1 ↔ n ∈ ({0,3,6,23,44} : Finset ℕ)) := by
  simp [h,e]

theorem multi (n q y z u v : ℕ)
    (h : q.Prime ∧ 2 ≠ q ∧ 4*n+1=(2-1:ℕ)^2+y^2+z^2 ∧
         4*n+1=(q-1)^2+u^2+v^2 ∧ n ∉ ({0,3,6,23,44} : Finset ℕ)) :
    0 < a n ∧ (a n=1 ↔ n ∈ ({0,3,6,23,44} : Finset ℕ)) := by
  obtain ⟨hq,d,e,f,ne⟩ := h
  have t : 1 < a n := many Nat.prime_two hq d ⟨y,z,e⟩ ⟨u,v,f⟩
  exact ⟨by omega,iff_of_false (by omega) ne⟩
end Small291123
open Small291123

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a291123_R1_H1_R1.H1 := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single _ (unique 0 2 0 0 2 (by decide) (by decide +kernel)) (by decide)
  · exact multi 1 3 0 2 0 1 (by decide)
  · exact multi 2 3 2 2 1 2 (by decide)
  · exact single _ (unique 3 3 0 3 4 (by decide) (by decide +kernel)) (by decide)
  · exact single _ (unique 6 5 0 3 6 (by decide) (by decide +kernel)) (by decide)
  · exact multi 9 7 0 6 0 1 (by decide)
  · exact multi 18 7 6 6 1 6 (by decide)
  · exact single _ (unique 23 3 5 8 10 (by decide) (by decide +kernel)) (by decide)
  · exact single _ (unique 44 3 2 13 14 (by decide) (by decide +kernel)) (by decide)
  · exact multi 72 13 12 12 1 12 (by decide)
