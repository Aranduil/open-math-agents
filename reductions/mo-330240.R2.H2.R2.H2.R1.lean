import OMAReductions.R_mo_330240_R2_H2_R2

-- Reduction mo-330240.R2.H2.R2.H2.R1 of step mo-330240.R2.H2.R2.H2
-- Credit: @Qnia28
-- Source: https://mathoverflow.net/questions/330240 (Example 2).
-- @rongou's mo-330240.R2 credits team note 882601 for the leading-degree criterion.
-- The nine residue classes are from @science-prince (mo-330240.R2.H2.R2).

namespace OMA.R_mo_330240_R2_H2_R2_H2_R1

open Polynomial OMA.S_mo_330240

-- When the odd part of d+1 is 1 mod 4, it suffices to test the rows
-- through d+1+2q, where q is the largest power of two dividing d+1.
-- A linear functional killing those rows and the lower powers must kill X^d.
def H1 : Prop :=
  ∀ d : ℕ, d % 512 ∈ ({223,239,255,367,383,447,479,495,511} : Finset ℕ) →
  ∀ e b : ℕ, d+1 = (4*b+1)*2^e →
  ∀ L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2,
    (∀ n ≤ d+1+2*2^e, L (A n) = 0) → (∀ k < d, L (X^k) = 0) → L (X^d) = 0

-- For odd part 3 mod 4 no upper bound on the row indices is imposed.
def H2 : Prop :=
  ∀ d : ℕ, d % 512 ∈ ({223,239,255,367,383,447,479,495,511} : Finset ℕ) →
  ∀ e b : ℕ, d+1 = (4*b+3)*2^e →
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem bounded_pivot (h : H1) (d : ℕ)
    (hd : d % 512 ∈ ({223,239,255,367,383,447,479,495,511} : Finset ℕ))
    (e b : ℕ) (hm : d+1 = (4*b+1)*2^e) :
    ∃ p ∈ Submodule.span (ZMod 2) {v | ∃ n ≤ d+1+2*2^e, A n = v},
      p.Monic ∧ p.natDegree = d := by
  let W := Submodule.span (ZMod 2) {v | ∃ n ≤ d+1+2*2^e, A n = v}
  have hin : (X : (ZMod 2)[X])^d ∈ W ⊔ degreeLT (ZMod 2) d := by
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hf
    apply h d hd e b hm f
    · intro n hN
      exact hker (Submodule.mem_sup_left (Submodule.subset_span ⟨n,hN,rfl⟩))
    · intro k hk
      apply hker
      apply Submodule.mem_sup_right
      rw [mem_degreeLT, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hk
  obtain ⟨p,hp,r,hr,he⟩ := Submodule.mem_sup.mp hin
  have hdeg := mem_degreeLT.mp hr
  have eq : p = X^d - r := eq_sub_of_add_eq he
  refine ⟨p,hp,eq ▸ ?_, ?_⟩
  · exact monic_X_pow_sub hdeg
  · rw [eq]
    apply natDegree_eq_of_degree_eq_some
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem main : H1 → H2 → OMA.R_mo_330240_R2_H2_R2.H2 := by
  intro h1 h2 d hd
  obtain ⟨e,m,⟨a,ha⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd (n := d+1) (by omega)
  rw [mul_comm (2^e) m] at hm
  have oddPart : m = 4*(a/2)+1 ∨ m = 4*(a/2)+3 := by omega
  rcases oddPart with h | h
  · obtain ⟨p,hp,top⟩ := bounded_pivot h1 d hd e (a/2) (by rw [hm,h])
    refine ⟨p,Submodule.span_mono ?_ hp,top⟩
    rintro _ ⟨n,_,rfl⟩
    exact Set.mem_range_self n
  · exact h2 d hd e (a/2) (by rw [hm,h])

end OMA.R_mo_330240_R2_H2_R2_H2_R1
