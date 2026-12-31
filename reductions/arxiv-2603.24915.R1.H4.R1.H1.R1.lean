import OMAReductions.R_arxiv_2603_24915_R1_H4_R1
import Mathlib

/-!
# Two permutation representations for the common divisor sieve
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 is the arithmetic input. At large primes use Frobenius on a pair of
nonzero vectors and Frobenius on Hom(E[l],F[l]). For the second use
a set of representatives for left and right determinant-one actions.
Each orbit contributes the prime ideal main term for a stabilizer
field. The first permutation set has degree at most l^4 and is
transitive. This gives the uniform degree dependent error under
Dedekind GRH. The second estimate needs only a limit at fixed l.
At p=l one can use companion matrices with the same determinant and
point counts. The cost of this prime is absorbed by both errors.

H2 through H4 are independent finite field statements. In particular
the use of *all* intertwiners includes the case of a scalar matrix
and a nontrivial Jordan block with identical characteristic polynomial.
-/

open Filter WeierstrassCurve Matrix OMA.S_arxiv_2603_24915
open scoped Topology Classical
namespace OMA.R_arxiv_2603_24915_R1_H4_R1_H1_R1

/-- First moments on pairs of nonzero vectors and on the matrix space.
The latter uses any cover by determinant-one double orbits. -/
def H1 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar]
      OMA.S_arxiv_2603_24915.FunctionField F) →
    let primes := fun x : ℝ =>
      (Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p) ∧
        (localModel F p).HasGoodReduction (PadicInt p))
    ∃ D : ℝ, 0 < D ∧ ∃ L : ℕ,
      ∃ A B : ∀ ℓ : ℕ, ℕ → Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      (∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime → ∀ p : ℕ, ∀ hp : p.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p) →
        (localModel F p).HasGoodReduction (PadicInt p) →
        (A ℓ p).det = (B ℓ p).det ∧
        (1 - A ℓ p).det = (reductionCard E p : ZMod ℓ) ∧
        (1 - B ℓ p).det = (reductionCard F p : ZMod ℓ)) ∧
      (∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime →
        (∑ p ∈ primes x,
          (Nat.card {v : Fin 2 → ZMod ℓ // v ≠ 0 ∧ A ℓ p *ᵥ v = v} : ℝ) *
          (Nat.card {v : Fin 2 → ZMod ℓ // v ≠ 0 ∧ B ℓ p *ᵥ v = v} : ℝ)) ≤
          D * (x / Real.log x + (ℓ : ℝ)^4 * (Real.sqrt x * Real.log x))) ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime →
        ∀ S : Finset (Matrix (Fin 2) (Fin 2) (ZMod ℓ)),
          (∀ X : Matrix (Fin 2) (Fin 2) (ZMod ℓ), ∃ Y ∈ S,
            ∃ U V : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
              U.det = 1 ∧ V.det = 1 ∧ U * X * V = Y) →
          ∀ᶠ x : ℝ in atTop,
            (∑ p ∈ primes x, (Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) //
              A ℓ p * M = M * B ℓ p} : ℝ)) ≤ D * S.card * (x / Real.log x)

/-- One nonzero fixed vector gives a line of fixed vectors. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ), ℓ.Prime → ∀ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ), (1-A).det = 0 →
    ℓ - 1 ≤ Nat.card {v : Fin 2 → ZMod ℓ // v ≠ 0 ∧ A *ᵥ v = v}

/-- The intertwiner space has dimension at least two, including degeneracies. -/
def H3 : Prop :=
  ∀ (ℓ : ℕ), ℓ.Prime → ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
    A.det = B.det → (1-A).det = (1-B).det →
    ℓ^2 ≤ Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) // A*M = M*B}

/-- At most l+1 orbits on the four-dimensional representation. -/
def H4 : Prop :=
  ∀ (ℓ : ℕ), ℓ.Prime →
    ∃ S : Finset (Matrix (Fin 2) (Fin 2) (ZMod ℓ)), S.card ≤ ℓ + 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) (ZMod ℓ), ∃ Y ∈ S,
        ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
          A.det = 1 ∧ B.det = 1 ∧ A * X * B = Y

theorem weigh {S T : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (d : ℝ) (h : ∀ n ∈ T, n ∈ S ∧ d ≤ f n) :
    (T.card : ℝ) * d ≤ ∑ n ∈ S, f n := by
  calc
    _ = ∑ _n ∈ T, d := by simp
    _ ≤ ∑ n ∈ T, f n := Finset.sum_le_sum fun i hi => (h i hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (h i hi).1) (fun i _ _ => hf i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_24915_R1_H4_R1.H1 := by
  intro hstat hvec hmaps hcover E F _ _ hE hF hn
  obtain ⟨D,hD,L,A,B,hm,hpair,hinter⟩ := hstat E F hE hF hn
  refine ⟨4*D,by positivity,L,?_,?_⟩
  · filter_upwards [hpair] with x hx
    intro ℓ hL hp
    have hp2 : 2 ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : 0 < (ℓ : ℝ) := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < ((ℓ : ℝ)/2)^2 by positivity)
    refine le_trans (weigh (fun p =>
        (Nat.card {v : Fin 2 → ZMod ℓ // v ≠ 0 ∧ A ℓ p *ᵥ v = v} : ℝ) *
        (Nat.card {v : Fin 2 → ZMod ℓ // v ≠ 0 ∧ B ℓ p *ᵥ v = v} : ℝ))
      (fun p => by positivity) _ ?_) ((hx ℓ hL hp).trans ?_)
    · intro p h
      obtain ⟨hx',pr,he,hf,d1,d2⟩ := Finset.mem_filter.mp h
      let : Fact p.Prime := ⟨pr⟩
      obtain ⟨_,ha,hb⟩ := hm ℓ hL hp p pr he hf
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr d1] at ha
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr d2] at hb
      refine ⟨Finset.mem_filter.mpr ⟨hx',pr,he,hf⟩,?_⟩
      rw [sq]
      have half : (ℓ:ℝ)/2 ≤ ((ℓ-1:ℕ) : ℝ) := by
        rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one]
        linarith
      exact mul_le_mul (half.trans (Nat.cast_le.mpr (hvec ℓ hp _ ha)))
        (half.trans (Nat.cast_le.mpr (hvec ℓ hp _ hb))) (by positivity) (by positivity)
    · exact le_of_eq (by field_simp; ring)
  · intro ℓ hL hp
    obtain ⟨S,hs,ho⟩ := hcover ℓ hp
    filter_upwards [hinter ℓ hL hp S ho,eventually_gt_atTop (1:ℝ)] with x hx hx1
    have hp0 : 0 < (ℓ : ℝ) := by exact_mod_cast hp.pos
    have hx0 : 0 ≤ x / Real.log x :=
      div_nonneg (by linarith) (Real.log_nonneg hx1.le)
    apply le_of_mul_le_mul_right _ (show 0 < (ℓ:ℝ)^2 by positivity)
    refine le_trans (weigh (fun p =>
      (Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) // A ℓ p * M = M * B ℓ p} : ℝ))
      (fun p => by positivity) _ ?_) (hx.trans ?_)
    · intro p h
      obtain ⟨hx',pr,he,hf,cong⟩ := Finset.mem_filter.mp h
      let : Fact p.Prime := ⟨pr⟩
      obtain ⟨hd,ha,hb⟩ := hm ℓ hL hp p pr he hf
      refine ⟨Finset.mem_filter.mpr ⟨hx',pr,he,hf⟩,?_⟩
      have e := ha.trans (((ZMod.natCast_eq_natCast_iff _ _ _).mpr cong).trans hb.symm)
      exact_mod_cast hmaps ℓ hp _ _ hd e
    · have hsc : (S.card:ℝ) ≤ 4*(ℓ:ℝ) := by
        have : S.card ≤ 4 * ℓ := by have := hp.two_le; omega
        exact_mod_cast this
      calc
        _ ≤ D * (4*(ℓ:ℝ)) * (x / Real.log x) := by gcongr
        _ = _ := by field_simp

end OMA.R_arxiv_2603_24915_R1_H4_R1_H1_R1
