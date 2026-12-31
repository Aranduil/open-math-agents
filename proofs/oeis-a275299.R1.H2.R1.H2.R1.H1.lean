import OMAReductions.R_oeis_a275299_R1_H2_R1_H2_R1

/-!
# A275299: a nontrivial multiplier at every split prime

Source: https://oeis.org/A275299
Credit: @retiredrats

The box proof uses a root of -2 and a collision modulo p. Norm 2p
reduces to p by interchanging the coordinates and halving the even one.
A related box for a different norm appears in @StarrySky123123's work:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371494
-/

namespace Split275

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

private lemma asNorm {p : ℕ} (hp : p.Prime) (mod : p%8=1 ∨ p%8=3) :
    ∃ u v : ℤ, u^2+2*v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr mod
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
  have pos : 0 < X^2+2*Y^2 := by
    rcases h with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg X]
  have small : X^2+2*Y^2 < 3*(p:ℤ) := by
    have h' : X^2 < (p:ℤ) := lt_of_le_of_ne (bd k i) (notSquare hp X)
    linarith only [h',show Y^2 ≤ (p:ℤ) from bd j l]
  have dv : (p:ℤ) ∣ X^2+2*Y^2 := by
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
  have lt : t ≤ 2 := by nlinarith
  have lo : 1 ≤ t := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos pp.le (by omega : t≤0)
    omega
  interval_cases t
  · exact ⟨X,Y,by linarith⟩
  · have dd : 2 ∣ X^2 := ⟨(p:ℤ)-Y^2,by linarith⟩
    obtain ⟨q,hq⟩ := (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow dd
    rw [hq] at ht
    exact ⟨Y,q,by linarith⟩

private theorem build {p : ℕ} (hp : p.Prime) (mod : p%8=1 ∨ p%8=3) :
    ∃ A B : ℕ, 0 < A ∧ A < p ∧ 0 < B ∧ B < p ∧ A^2+2*B^2=p^2 := by
  obtain ⟨u,v,h⟩ := asNorm hp mod
  have odd : ¬ 2 ∣ (p:ℤ) := by omega
  have ha : u^2-2*v^2 ≠ 0 := by intro e;exact odd ⟨2*v^2,by linarith⟩
  have hu : u ≠ 0 := by intro e;rw [e] at h;exact odd ⟨v^2,by linarith⟩
  have hv : v ≠ 0 := by intro e;rw [e] at h;exact notSquare hp u (by linarith)
  let A := (u^2-2*v^2).natAbs
  let B := (2*u*v).natAbs
  have a0 : 0 < A := Int.natAbs_pos.mpr ha
  have b0 : 0 < B := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) hu) hv)
  have eq : A^2+2*B^2=p^2 := by
    have e : (A:ℤ)^2+2*(B:ℤ)^2=(p:ℤ)^2 := by
      unfold A B
      rw [Int.natAbs_sq, Int.natAbs_sq,← h]
      ring
    exact_mod_cast e
  exact ⟨A,B,a0,by nlinarith,b0,by nlinarith,eq⟩

end Split275

theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H2_R1.H1 :=
  fun _ hp hm => Split275.build hp hm
