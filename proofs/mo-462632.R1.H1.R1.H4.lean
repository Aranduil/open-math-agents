import OMAReductions.R_mo_462632_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace LocalSquaresAtP
open OMA.S_mo_462632

private theorem minus_three {p : ℕ} (hp : p.Prime)
    (rep : RepresentedBy p 3) : IsSquare (-3 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,h⟩ := rep
  norm_num at h
  have e := congrArg (fun a : ℤ => (a : ZMod p)) h
  simp at e
  have nz : (v : ZMod p) ≠ 0 := by
    intro hv
    have hu : (u : ZMod p) = 0 := by simpa [hv, eq_comm] using e
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
    rw [ha,hb] at h
    have he : (p:ℤ) ∣ 1 := by
      refine ⟨a^2+3*b^2,?_⟩
      apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      linear_combination h
    exact hp.not_dvd_one (by exact_mod_cast he)
  refine ⟨(u:ZMod p)/v,?_⟩
  field_simp
  linear_combination e

theorem check : OMA.R_mo_462632_R1_H1_R1.H4 := by
  intro p hp h6 hr a b c h
  let : Fact p.Prime := ⟨hp⟩
  have hm := minus_three hp hr
  have ho : IsSquare (1:ZMod p) := ⟨1,by simp⟩
  by_cases h4 : p%4 = 1
  · have h1 : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have h3 : IsSquare (3:ZMod p) := by simpa using h1.mul hm
    split_ifs at h
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        refine ⟨by decide,?_⟩ <;> norm_num [ho,h1,h3,hm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> refine ⟨by decide,?_⟩ <;>
        norm_num [ho,h1,h3,hm]
    · omega
  · rw [if_neg (show p%8 ≠ 1 by omega),if_neg (show p%8 ≠ 5 by omega)] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> refine ⟨by decide,?_⟩ <;>
      norm_num [ho,hm]

end LocalSquaresAtP

theorem OMA.solution : OMA.R_mo_462632_R1_H1_R1.H4 := LocalSquaresAtP.check
