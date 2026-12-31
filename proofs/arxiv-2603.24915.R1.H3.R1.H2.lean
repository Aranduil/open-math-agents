import OMAReductions.R_arxiv_2603_24915_R1_H3_R1
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
-- Multiplication by a maps the pa-torsion into the p-torsion.
-- Each nonempty fibre is a translate of the a-torsion.

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H3_R1.H2 := by
  intro A _ fin
  let K := fun m : ℕ => {x : A | m • x = 0}
  suffices key : ∀ m : ℕ, m ≠ 0 → (K m).Finite from
    fun m hm => (key m hm).to_subtype
  refine induction_on_primes (by simp) (by simp [K]) ?_
  intro p a prime ih h
  have ha := ih (right_ne_zero_of_mul h)
  have hp : (K p).Finite := Set.finite_coe_iff.mp (fin p prime)
  refine Set.Finite.of_finite_fibers (fun x : A => a • x) (hp.subset ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (mul_smul (p : ℕ) a x).symm.trans hx
  · rintro _ ⟨x,_,rfl⟩
    refine (ha.image (fun y => y + x)).subset ?_
    rintro z ⟨_,hz⟩
    change a • z = a • x at hz
    refine ⟨z - x,?_,sub_add_cancel z x⟩
    change a • (z - x) = 0
    rw [smul_sub, hz, sub_self]
