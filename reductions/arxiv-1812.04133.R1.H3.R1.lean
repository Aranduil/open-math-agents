import OMAReductions.R_arxiv_1812_04133_R1
import Mathlib

/-!
# Nine local tests on the frequent families
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

The remaining modular curves in H2 only have to test images enlarged by
the central sign. H3 justifies removing that sign in torsion coordinates.
The two other primes in the parent table, 17 and 37, can both be discarded
at the cost of finitely many j-values, by H1. For the fixed-prime input
see Sutherland and Zywina, arXiv:1605.03988, Theorems 1.1 and 1.4.
For the small-level calculations see Daniels and González-Jiménez,
arXiv:1812.04133, Sections 4 and 5.
-/
namespace OMA.R_arxiv_1812_04133_R1_H3_R1
open OMA.S_arxiv_1812_04133 WeierstrassCurve Matrix
open scoped Classical MatrixGroups

/-- Only two fixed-prime finiteness assertions are needed in this step. -/
def H1 : Prop :=
  ∀ p ∈ ({17,37} : Finset ℕ), Set.Finite {j : ℚ | j ∉ cmInvariants ∧
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) = j ∧ ¬ ModSurjective E p}

/-- Finite-level modular-curve calculation in the central-sign convention.
For a prime dividing N the checks stop at the specified first failure. -/
def H2 : Prop :=
  ∀ N ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,24,28,40,56,104} : Finset ℕ),
    Set.Infinite {j : ℚ | j ∉ cmInvariants ∧
      ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) = j ∧
        ∀ p k : ℕ, p.Prime → 0 < k → p^k ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) →
          (¬ p ∣ N ∨ k ≤ N.factorization p) →
          ∃ b : (Fin 2 → ZMod (p^k)) →+ GeometricPoint E,
            (Function.Injective b ∧ ∀ P, p^k • P = 0 → P ∈ b.range) ∧
            ((∀ g : GL (Fin 2) (ZMod (p^k)), ∃ σ : Closure ≃ₐ[ℚ] Closure,
              (∀ v, Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) = b (g.val *ᵥ v)) ∨
              (∀ v, Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) = -b (g.val *ᵥ v))) ↔
                ¬ p ∣ N ∨ k < N.factorization p)}

/-- Full image up to a single global sign is equivalent to the precise
permutation formulation for any torsion basis and modulus. -/
def H3 : Prop :=
  ∀ (E : RationalCurve) (m : ℕ) (b : (Fin 2 → ZMod m) →+ GeometricPoint E),
    (Function.Injective b ∧ ∀ P, m • P = 0 → P ∈ b.range) →
    (ModSurjective E m ↔
      ∀ g : GL (Fin 2) (ZMod m), ∃ σ : Closure ≃ₐ[ℚ] Closure,
        (∀ v, Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) = b (g.val *ᵥ v)) ∨
        (∀ v, Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (b v) = -b (g.val *ᵥ v)))

theorem levels {p k N : ℕ} (hp : p.Prime) (hk : 0 < k) (d : p^k ∣ N)
    (t : N ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ)) :
    p^k ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) ∨ k = 1 ∧ p ∈ ({17,37} : Finset ℕ) := by
  have table : ∀ n ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ),
      0 < n ∧ n ≤ 168 ∧ n ∣ 8*9*5*7*11*13*17*37 := by decide +kernel
  obtain ⟨pos,bd,dv⟩ := table N t
  have small := (Nat.le_of_dvd pos d).trans bd
  have pbd := (Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')).trans small
  have kbd : k < 8 := by
    by_contra! l
    have hi := (Nat.pow_le_pow_left hp.two_le k).trans small
    exact (by decide : ¬ 2^8 ≤ (168 : ℕ)) ((Nat.pow_le_pow_right (by decide) l).trans hi)
  have tests : ∀ a ∈ Finset.range 169, Nat.Prime a →
      ∀ b ∈ Finset.Ico 1 8, a^b ∣ 8*9*5*7*11*13*17*37 →
        a^b ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) ∨ b = 1 ∧ a ∈ ({17,37} : Finset ℕ) := by
    decide +kernel
  exact tests p (Finset.mem_range.mpr (by omega)) hp k (Finset.mem_Ico.mpr ⟨hk,kbd⟩) (d.trans dv)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_04133_R1.H3 := by
  intro fixed small sign N hN
  let bad := fun p => {j : ℚ | j ∉ cmInvariants ∧
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) = j ∧ ¬ ModSurjective E p}
  let F := ⋃ p ∈ ({17,37} : Finset ℕ), bad p
  have fin : F.Finite := (Finset.finite_toSet _).biUnion (fun p h => fixed p h)
  have tab : ∀ n ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,24,28,40,56,104} : Finset ℕ),
      n ≠ 0 ∧ n ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ)
      ∧ ¬ 17 ∣ n ∧ ¬ 37 ∣ n := by decide +kernel
  obtain ⟨nz,all,u,v⟩ := tab N hN
  apply ((small N hN).sdiff fin).mono
  rintro j ⟨⟨hj,E,rfl,cert⟩,out⟩
  have check (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
      (test : p^k ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ))
      (valid : ¬ p ∣ N ∨ k ≤ N.factorization p) :
      ModSurjective E (p^k) ↔ ¬ p ∣ N ∨ k < N.factorization p := by
    obtain ⟨b,basis,h⟩ := cert p k hp hk test valid
    exact (sign E (p^k) b basis).trans h
  refine ⟨hj,E,rfl,?_,?_⟩
  · intro p hp hd
    have pos : 0 < N.factorization p := (hp.factorization_pos_of_dvd nz hd)
    have ok (k : ℕ) (a : 0 < k) (b : k ≤ N.factorization p) :
        p^k ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) := by
      rcases levels hp a ((pow_dvd_pow p b).trans (Nat.ordProj_dvd N p)) all with h|⟨_,h⟩
      · exact h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl
        · exact (u hd).elim
        · exact (v hd).elim
    refine ⟨⟨pos,fun h => ?_⟩,?_⟩
    · exact ((check _ _ hp pos (ok _ pos le_rfl) (.inr le_rfl)).mp h).elim
        (fun hn => hn hd) (lt_irrefl _)
    · intro k hk
      by_contra! lt
      exact hk.2 ((check _ _ hp hk.1 (ok _ hk.1 lt.le) (.inr lt.le)).mpr (.inr lt))
  · intro p k hp nd hk lev
    rcases levels hp hk (dvd_mul_left (p^k) N) lev with test | ⟨rfl,high⟩
    · exact (check _ _ hp hk test (.inl nd)).mpr (.inl nd)
    · rw [pow_one]
      by_contra fail
      exact out (Set.mem_iUnion₂.mpr ⟨p,high,hj,E,rfl,fail⟩)
end OMA.R_arxiv_1812_04133_R1_H3_R1
