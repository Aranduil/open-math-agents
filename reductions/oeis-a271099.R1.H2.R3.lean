import OMAReductions.R_oeis_a271099_R1

/-!
# A271099: two different last coordinates

Source: https://oeis.org/A271099
Credit: @retiredrats

No congruence obstruction survives even when the final coordinate z
is prescribed. In the finite interval we can keep both last coordinates
between 0 and 5. H3 is an open local-to-global problem about the parallel
slices. It does not impose the small upper bound on z in the infinite tail.
-/

namespace OMA.R_oeis_a271099_R1_H2_R3

open OMA.S_oeis_a271099

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n z : ℕ, ∃ u v x y : ℕ,
    u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 ≡ n [MOD m]

def H2 : Prop :=
  ∀ n : ℕ, 534 < n → n < 8388608 → ∃ z w : ℕ, z < w ∧ w ≤ 5 ∧
    (∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 = n) ∧
    (∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*w^3 = n)

def H3 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n →
    (∀ z m : ℕ, 0 < m → ∃ u v x y : ℕ,
      u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 ≡ n [MOD m]) →
    ∃ z w : ℕ, z < w ∧
      (∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 = n) ∧
      (∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*w^3 = n)

theorem slices (n z w : ℕ) (h : z < w)
    (hz : ∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 = n)
    (hw : ∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*w^3 = n) :
    2 ≤ a n := by
  let S := {t : ℕ × ℕ × ℕ × ℕ × ℕ | t.1 ≤ t.2.1 ∧ t.2.2.1 ≤ t.2.2.2.1 ∧
    t.1^3 + t.2.1^3 + 2*t.2.2.1^3 + 2*t.2.2.2.1^3 + 3*t.2.2.2.2^3 = n}
  have hs : S.Finite := by
    apply (Set.finite_Iic ((n,n,n,n,n) : ℕ × ℕ × ℕ × ℕ × ℕ)).subset
    rintro ⟨u,v,x,y,t⟩ ⟨_,_,e⟩
    change u^3 + v^3 + 2*x^3 + 2*y^3 + 3*t^3 = n at e
    have le (j : ℕ) : j ≤ j^3 := Nat.le_self_pow (by decide) j
    change u ≤ n ∧ v ≤ n ∧ x ≤ n ∧ y ≤ n ∧ t ≤ n
    exact ⟨(le u).trans (by omega), (le v).trans (by omega), (le x).trans (by omega),
      (le y).trans (by omega), (le t).trans (by omega)⟩
  have pair (a b : ℕ) : (min a b)^3 + (max a b)^3 = a^3 + b^3 := by
    rcases le_total a b with e|e
    · rw [min_eq_left e, max_eq_right e]
    · rw [min_eq_right e, max_eq_left e, add_comm]
  have sort (t : ℕ) (he : ∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*t^3 = n) :
      ∃ r ∈ S, r.2.2.2.2 = t := by
    obtain ⟨u,v,x,y,e⟩ := he
    refine ⟨(min u v, max u v, min x y, max x y, t), ⟨min_le_max, min_le_max, ?_⟩, rfl⟩
    dsimp
    rw [pair]
    linarith only [e, pair x y]
  obtain ⟨s,hs',e⟩ := sort _ hz
  obtain ⟨t,ht,f⟩ := sort _ hw
  exact (Set.one_lt_ncard hs).mpr ⟨s,hs',t,ht,fun g => h.ne (e.symm.trans (g ▸ f))⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271099_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases h : n < 8388608
  · obtain ⟨z,w,hzw,_,hz,hw⟩ := h₂ n (by omega) h
    exact slices n z w hzw hz hw
  · obtain ⟨z,w,hzw,hz,hw⟩ := h₃ n (by omega) (fun z m hm => h₁ m hm n z)
    exact slices n z w hzw hz hw

end OMA.R_oeis_a271099_R1_H2_R3
