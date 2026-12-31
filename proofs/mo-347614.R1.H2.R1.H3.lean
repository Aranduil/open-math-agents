import OMAReductions.R_mo_347614_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Recover r/s by a rational expression in Z=(y-a)/(y-b) and the constant
root ratio L=(c-a)/(b-a).
-/
open IntermediateField

theorem OMA.solution : OMA.R_mo_347614_R1_H2_R1.H3 := by
  intro M _ F a b c x y r s t h2 hab hbc hac hl hxb hr hs ht hy
  have hrs : r+s ≠ 0 := by
    intro h
    apply hab
    linear_combination hr - hs - (r-s)*h
  have hst : s+t ≠ 0 := by
    intro h
    apply hbc
    linear_combination hs - ht - (s-t)*h
  have hrt : r+t ≠ 0 := by
    intro h
    apply hac
    linear_combination hr - ht - (r-t)*h
  have hs0 : s ≠ 0 := by intro h;apply hxb;rw [h] at hs;linear_combination -hs
  have hd : r^2-s^2 ≠ 0 := by
    rw [hr,hs]
    exact sub_ne_zero.mpr (by intro e; apply hab;linear_combination -e)
  let Z := (y-a)/(y-b)
  let L := (c-a)/(b-a)
  let E := F⟮Z⟯
  have he : Z = (r+t)/(s+t) := by
    have h1 : y-a=(r+s)*(r+t) := by rw [hy];linear_combination -hr
    have h2' : y-b=(r+s)*(s+t) := by rw [hy];linear_combination -hs
    unfold Z
    rw [h1,h2']
    field_simp
  have he' : L = (r^2-t^2)/(r^2-s^2) := by
    rw [hr,hs,ht]
    unfold L
    ring
  have hz : Z ∈ E := mem_adjoin_simple_self F Z
  have hc : L ∈ E := E.algebraMap_mem (⟨L,hl⟩ : F)
  have hn : Z^2-L*(Z-1)^2 = 2*r*(r+t)/((r+s)*(s+t)) := by
    rw [he,he']
    field_simp
    ring
  have hq : 1-(1-L)*(Z-1)^2 = 2*s*(r+t)/((r+s)*(s+t)) := by
    rw [he,he']
    field_simp
    ring
  have eq : (Z^2-L*(Z-1)^2)/(1-(1-L)*(Z-1)^2) = r/s := by
    rw [hn,hq]
    field_simp
  refine ⟨r/s,?_,by rw [div_pow,hr,hs]⟩
  have hpow := pow_mem (sub_mem hz (one_mem E)) 2
  rw [← eq]
  exact div_mem (sub_mem (pow_mem hz 2) (mul_mem hc hpow))
    (sub_mem (one_mem E) (mul_mem (sub_mem (one_mem E) hc) hpow))
