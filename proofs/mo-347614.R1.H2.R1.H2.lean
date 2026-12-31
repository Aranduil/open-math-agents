import OMAReductions.R_mo_347614_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
A square root in the cubic splitting field gives compatible roots by
cyclic conjugation, so both coordinates descend to the ground field.
-/
theorem OMA.solution : OMA.R_mo_347614_R1_H2_R1.H2 := by
  intro K M _ _ ι σ a b c r x order fix hb hc hr
  let s := σ r
  let t := σ s
  have ht0 : σ t = r := order r
  have hs0 : σ s = t := rfl
  have hr0 : σ r = s := rfl
  have hx := (fix (ι x)).mpr ⟨x,rfl⟩
  have hs : s^2 = ι x-b := by rw [← hr0,← map_pow,hr,map_sub,hx,hb]
  have ht : t^2 = ι x-c := by rw [← hs0,← map_pow,hs,map_sub,hx,hc]
  have he : σ (ι x+r*s+s*t+t*r) = ι x+r*s+s*t+t*r := by
    simp only [map_add,map_mul,hx,hr0,hs0,ht0]
    ring
  have hf : σ ((r+s)*(s+t)*(t+r)) = (r+s)*(s+t)*(t+r) := by
    simp only [map_add,map_mul,hr0,hs0,ht0]
    ring
  obtain ⟨X,hX⟩ := (fix _).mp he
  obtain ⟨Y,hY⟩ := (fix _).mp hf
  refine ⟨s,t,X,Y,hs,ht,hX,?_⟩
  have ha' : ι X-a = (r+s)*(r+t) := by rw [hX];linear_combination -hr
  have hb' : ι X-b = (s+t)*(s+r) := by rw [hX];linear_combination -hs
  have hc' : ι X-c = (t+r)*(t+s) := by rw [hX];linear_combination -ht
  rw [map_pow,hY,ha',hb',hc']
  ring
