import OMAStatements.S_arxiv_2111_13398

-- Problem: arxiv-2111.13398 (statement written in this run, statements/arxiv-2111.13398.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2111_13398

namespace OMA.Arxiv211113398Proof

theorem homology_two_zero : periodicHomologyIs 2 0 2 := by
  let f := (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype
  have hker : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap
      (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype = f.ker := by
    ext x
    change (∃ y : ℤ, 2 * y = (x : ℤ)) ↔ ((x : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun _ => eq_comm
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨⟨y, by simp [AddMonoidHom.mem_ker]⟩, hy⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)⟩

theorem homology_zero_two : periodicHomologyIs 0 2 1 := by
  let K := (AddMonoidHom.mulLeft (2 : ℤ)).ker
  let f : K →+ ZMod 1 := 0
  have hker : (AddMonoidHom.mulLeft (0 : ℤ)).range.comap K.subtype = f.ker := by
    ext x
    change (∃ y : ℤ, 0 * y = (x : ℤ)) ↔ f x = 0
    have hx : 2 * (x : ℤ) = 0 := x.property
    simp [f, show (x : ℤ) = 0 by omega]
  have hsurj : Function.Surjective f := fun x => ⟨0, Subsingleton.elim _ _⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)⟩

end OMA.Arxiv211113398Proof

open OMA.Arxiv211113398Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hzero : Even (0 : ℤ) := ⟨0, by norm_num⟩
  have hneg : ¬ Even (-1 : ℤ) := by decide
  by_cases hn : Even n
  · simpa [tateRealPlaceIs, conjugationSign, hzero, hneg, hn] using
      And.intro homology_two_zero homology_zero_two
  · simpa [tateRealPlaceIs, conjugationSign, hzero, hneg, hn] using
      And.intro homology_zero_two homology_two_zero
