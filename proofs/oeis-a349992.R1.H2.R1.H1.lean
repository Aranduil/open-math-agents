import OMAReductions.R_oeis_a349992_R1_H2_R1

/-!
# Positive coordinates for split primes of the form a²+3b²
Credit: @retiredrats
Source: https://oeis.org/A349992
The box adapts our earlier A275299 argument and the related pigeonhole
construction in https://github.com/lefttosolve2/open-math-agents/pull/371494
by @StarrySky123123. The multiple 2p is excluded modulo four, while
the multiple 3p is handled by swapping coordinates.
-/
namespace Split349
open OMA.R_oeis_a349992_R1_H2_R1

private lemma parity (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [pow_two,Int.mul_emod]
  have l := Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)
  have u := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 4)
  interval_cases x%4 <;> decide

private lemma notSquare {p : ℕ} (hp : p.Prime) (z : ℤ) : z^2 ≠ p := by
  intro he
  have e : z.natAbs^2=p := by
    simpa using congrArg Int.natAbs he
  have h := hp.eq_one_or_self_of_dvd z.natAbs
    (by rw [← e];exact dvd_pow_self _ (by decide))
  rcases h with h|h
  · rw [h,one_pow] at e
    exact hp.ne_one e.symm
  · rw [h] at e
    nlinarith [hp.two_le]

private lemma asNorm {p : ℕ} (hp : p.Prime) (mod : p%3=1) :
    ∃ u v : ℤ, u^2+3*v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : p ≠ 2 := by omega
  have odd := (hp.mod_two_eq_one_iff_ne_two).mpr ne
  have e : legendreSym p (-3) = 1 := by
    rw [negThree ne, legendreSym.mod, ← Int.natCast_emod, mod, Nat.cast_one, legendreSym.at_one]
  have hs : IsSquare (-3 : ZMod p) := by
    by_contra h
    have h' : legendreSym p (-3) = -1 :=
      (legendreSym.eq_neg_one_iff _).mpr (by simpa using h)
    omega
  obtain ⟨w,hw⟩ := hs
  let r := p.sqrt
  let f := fun z : Fin (r+1) × Fin (r+1) => (z.1.val:ZMod p)+w*z.2.val
  have more : Fintype.card (ZMod p) < Fintype.card (Fin (r+1) × Fin (r+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.lt_succ_sqrt' p
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f more
  let X := (k.val:ℤ)-i.val
  let Y := (j.val:ℤ)-l.val
  have bd (a b : Fin (r+1)) : ((a.val:ℤ)-b.val)^2 ≤ p := by
    have h : (r:ℤ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
    have h₁ : 0 ≤ (r:ℤ) + ((a.val:ℤ)-b.val) := by omega
    have h₂ : 0 ≤ (r:ℤ) - ((a.val:ℤ)-b.val) := by omega
    linarith only [h,mul_nonneg h₁ h₂]
  have h : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra! g
    dsimp [X,Y] at g
    exact hne (Prod.ext (Fin.ext (show i.val=k.val by omega)) (Fin.ext (show j.val=l.val by omega)))
  have pos : 0 < X^2+3*Y^2 := by
    rcases h with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg X]
  have small : X^2+3*Y^2 < 4*(p:ℤ) := by
    have h' : X^2 < (p:ℤ) := lt_of_le_of_ne (bd k i) (notSquare hp X)
    linarith only [h',show Y^2 ≤ (p:ℤ) from bd j l]
  have dv : (p:ℤ) ∣ X^2+3*Y^2 := by
    have E : (X:ZMod p) = w*(Y:ZMod p) := by
      dsimp [X,Y];push_cast
      dsimp [f] at e
      linear_combination -e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [E]
    linear_combination -(Y:ZMod p)^2 * hw
  obtain ⟨t,ht⟩ := dv
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have lt : t ≤ 3 := by nlinarith
  have lo : 1 ≤ t := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos pp.le (by omega : t≤0)
    omega
  interval_cases t
  · exact ⟨X,Y,by linarith⟩
  · have := parity X
    have := parity Y
    omega
  · have dd : 3 ∣ X^2 := ⟨(p:ℤ)-Y^2,by linarith⟩
    obtain ⟨q,hq⟩ := (by norm_num : Prime (3:ℤ)).dvd_of_dvd_pow dd
    rw [hq] at ht
    exact ⟨Y,q,by linarith⟩

theorem solution (p : ℕ) (hp : p.Prime) (hm : p%3=1) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ p=a^2+3*b^2 := by
  obtain ⟨a,b,h⟩ := asNorm hp hm
  have ha : a ≠ 0 := by
    intro e
    rw [e] at h
    have : 3 ∣ (p:ℤ) := ⟨b^2,by linarith⟩
    omega
  have hb : b ≠ 0 := by
    intro e
    rw [e] at h
    exact notSquare hp a (by linarith)
  refine ⟨a.natAbs,b.natAbs,Int.natAbs_pos.mpr ha,Int.natAbs_pos.mpr hb,?_⟩
  zify
  rw [sq_abs,sq_abs]
  exact h.symm

end Split349

theorem OMA.solution : OMA.R_oeis_a349992_R1_H2_R1.H1 := Split349.solution
