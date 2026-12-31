import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R2
import Mathlib

-- Credit: @Qwert-ly
open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix
open scoped ComplexOrder
noncomputable section
namespace HesseCert
private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private def t (A : M) := A.trace.re
private lemma ta (A B : M) : t (A+B) = t A + t B := by simp [t]
private lemma ts (A B : M) : t (A-B) = t A - t B := by simp [t]
private lemma tc (r : ℝ) (A : M) : t (r • A) = r * t A := by
  simp [t, trace_smul, Complex.real_smul]
private lemma to1 : t 1 = 3 := by simp [t, trace_one]
private lemma cyc (A B : M) : t (A*B) = t (B*A) := by rw [t, trace_mul_comm, t]
private lemma rot (A B C : M) : t (A*B*C) = t (C*A*B) := by
  rw [t, trace_mul_cycle, t]
private lemma eig (A : M) (h : A.IsHermitian) :
    let l := h.eigenvalues
    t A = l 0 + l 1 + l 2 ∧
    t (A*A) = l 0^2 + l 1^2 + l 2^2 ∧
    t (A*A*A) = l 0^3 + l 1^3 + l 2^3 := by
  intro l
  let f := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have eA : A = f (diagonal (fun i => (l i : ℂ))) := h.spectral_theorem
  rw [eA, ← map_mul, ← map_mul]
  simp [t, diagonal_mul_diagonal, Fin.sum_univ_succ, trace_map, pow_succ, mul_assoc, add_assoc]

-- Newton identities give the three signed coefficients of the characteristic polynomial.
private def good (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ a^2-b ∧ 0 ≤ a^3-3*a*b+2*c

private lemma test {a b c : ℝ}
    (h : good (a+b+c) (a^2+b^2+c^2) (a^3+b^3+c^3)) : 0 ≤ a := by
  obtain ⟨h1,h2,h3⟩ := h
  by_contra! ha
  have h4 := mul_nonneg h2 (neg_nonneg.mpr ha.le)
  have h5 := mul_nonneg h1 (sq_nonneg a)
  linarith [show a^3 < 0 by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha.ne) ha]

private lemma ps {A : M} (ha : A.IsHermitian)
    (h : good (t A) (t (A*A)) (t (A*A*A))) : A.PosSemidef := by
  obtain ⟨e1,e2,e3⟩ := eig A ha
  rw [e1,e2,e3] at h
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  fin_cases i
  · exact test h
  · rw [add_comm (ha.eigenvalues 0), add_comm (ha.eigenvalues 0 ^ 2),
      add_comm (ha.eigenvalues 0 ^ 3)] at h
    exact test h
  · rw [add_comm _ (ha.eigenvalues 2), add_comm _ (ha.eigenvalues 2 ^ 2),
      add_comm _ (ha.eigenvalues 2 ^ 3), ← add_assoc, ← add_assoc, ← add_assoc] at h
    exact test h

private lemma hs {A : M} (h : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian :=
  h.smul (by simp [IsSelfAdjoint])

private lemma add2 (A B : M) :
    t ((A+B)*(A+B)) = t (A*A) + 2*t (A*B) + t (B*B) := by
  simp only [add_mul, mul_add, ta, cyc B A]
  ring

private lemma add3 (A B : M) :
    t ((A+B)*(A+B)*(A+B)) = t (A*A*A) + 3*t (A*A*B) + 3*t (B*B*A) + t (B*B*B) := by
  simp only [add_mul, mul_add, ta]
  rw [rot A B A, rot B A A, rot A B A, rot B A B, rot A B B, rot B A B]
  ring

private lemma shift {A : M} (ha : A.IsHermitian) (r : ℝ)
    (h : good (t A+3*r) (t (A*A)+2*r*t A+3*r^2)
      (t (A*A*A)+3*r*t (A*A)+3*r^2*t A+3*r^3)) :
    (A + r • (1 : M)).PosSemidef := by
  apply ps (ha.add (hs isHermitian_one r))
  rw [add2, add3, ta]
  simp only [Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, tc, to1]
  convert h using 1 <;> ring

private lemma bound {S H : M} (hS : S.IsHermitian) (hH : H.IsHermitian)
    (hp : H*H = H) (ht : t H = 1) (a b r : ℝ)
    (h :
      let u := b*t S - r
      let v := b^2*t (S*S) - 2*b*r*t (S*H)+r^2
      let w := b^3*t (S*S*S) - 3*b^2*r*t (S*S*H)+3*b*r^2*t (S*H)-r^3
      good (u+3*a) (v+2*a*u+3*a^2) (w+3*a*v+3*a^2*u+3*a^3)) :
    (b • S + a • (1 : M) - r • H).PosSemidef := by
  rw [sub_eq_add_neg, ← neg_smul, add_right_comm]
  apply shift ((hs hS b).add (hs hH (-r)))
  rw [add2, add3, ta]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hp, tc, ht, cyc H S]
  dsimp only at h
  convert h using 1 <;> ring

private lemma cubic {a b c : ℝ}
    (e : a+b+c=3) (f : a^2+b^2+c^2=9/2) (g : a^3+b^3+c^3=63/8) :
    a*a*a = 3*(a*a) - 9/4*a + 3/8 := by
  have h : a*b+a*c+b*c=9/4 := by
    linear_combination (a+b+c+3)/2*e - f/2
  have j : a*b*c=3/8 := by
    linear_combination g/3 - (a^2+b^2+c^2-a*b-a*c-b*c)/3*e - f + h
  linear_combination a^2*e - a*h + j

private lemma ch {A : M} (ha : A.IsHermitian) (e : t A=3)
    (f : t (A*A)=9/2) (g : t (A*A*A)=63/8) :
    A*A*A = (3:ℝ) • (A*A) - (9/4:ℝ) • A + (3/8:ℝ) • (1:M) := by
  obtain ⟨e1,e2,e3⟩ := eig A ha
  rw [e1] at e
  rw [e2] at f
  rw [e3] at g
  let l := ha.eigenvalues
  have h (i : Fin 3) : l i*l i*l i = 3*(l i*l i)-9/4*l i+3/8 := by
    fin_cases i
    · exact cubic e f g
    · apply cubic (b := l 0) (c := l 2) <;> rw [add_assoc, add_left_comm, ← add_assoc] <;> assumption
    · apply cubic (b := l 0) (c := l 1) <;> rw [add_assoc, add_comm] <;> assumption
  let F := Unitary.conjStarAlgAut ℂ _ ha.eigenvectorUnitary
  have eA : A = F (diagonal (fun i => (l i : ℂ))) := ha.spectral_theorem
  have sm (r : ℝ) (B : M) : r • F B = F (r • B) := by
    simp [F, Unitary.conjStarAlgAut_apply]
  rw [eA, ← map_mul, ← map_mul, sm, sm, ← map_sub, ← map_one F, sm, ← map_add]
  congr 1
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_smul, ← diagonal_smul,
    ← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_add]
  congr 1
  funext i
  simp only [Pi.smul_apply, Complex.real_smul, mul_one]
  exact_mod_cast h i

-- The spectral projection at u is a quadratic polynomial in the sum S of three rays.
private lemma project {S : M} (ha : S.IsHermitian) (e : t S=3)
    (f : t (S*S)=9/2) (g : t (S*S*S)=63/8)
    (u : ℝ) (hu : u < 1/4)
    (hr : u^3-3*u^2+9/4*u=3/8) :
    ∃ E : M, E.IsHermitian ∧ E*E=E ∧ S*E=u • E ∧ E*S=u • E ∧ t E=1 ∧
      ∀ H : M, t H=1 → t (S*H)=3/2 → t (S*S*H)=21/8 → t (E*H)=u/3 := by
  let p := u^2-3*u+9/4
  let D := p+(u-3)*u+u^2
  have hd : D ≠ 0 := by unfold D p; nlinarith
  let T := S*S + (u-3) • S + p • (1:M)
  have ht : T.IsHermitian :=
    ((show (S*S).IsHermitian by simpa [sq] using ha.pow 2).add (hs ha _)).add
      (hs isHermitian_one _)
  have he : S*T=u • T := by
    unfold T p
    have h0 : (3/8:ℝ) = u^3-3*u^2+9/4*u := hr.symm
    rw [mul_add, mul_add, ← mul_assoc, ch ha e f g, h0, Matrix.mul_smul, Matrix.mul_smul, mul_one]
    module
  have he' : T*S=u • T := by
    have h := congrArg Matrix.conjTranspose he
    simpa [conjTranspose_mul, ht.eq, ha.eq] using h
  have h2 : T*T=D • T := by
    calc
      _ = (S*S + (u-3) • S + p • (1:M))*T := rfl
      _ = _ := by
        rw [add_mul, add_mul, mul_assoc, he, Matrix.mul_smul, he, Matrix.smul_mul, he,
          Matrix.smul_mul, one_mul]
        unfold D
        module
  refine ⟨D⁻¹ • T, hs ht _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, h2, inv_smul_smul₀ hd]
  · rw [Matrix.mul_smul, he, smul_comm]
  · rw [Matrix.smul_mul, he', smul_comm]
  · rw [tc, inv_mul_eq_div, div_eq_iff hd]
    unfold T D p
    rw [ta, ta, tc, tc, e, f, to1]
    ring
  · intro H ht' hs' hs2
    rw [Matrix.smul_mul, tc, inv_mul_eq_div, div_eq_iff hd]
    unfold T D p
    rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ta, ta, tc, tc, ht', hs', hs2]
    linear_combination -hr

private structure Ray (H : M) : Prop where
  herm : H.IsHermitian
  idem : H*H=H
  tr : t H=1

private structure Param (x : ℝ) : Prop where
  lo : 48368 / 100000 < x
  hi : x < 48370 / 100000
  root : 8*x^6-24*x^4+18*x^2-3=0

private lemma powers {x : ℝ} (hx : Param x) :
    0 ≤ x^3 ∧ x^2 < 1/4 ∧ x^3 < 1/8 ∧ 0 ≤ x^4 ∧ 0 ≤ x^5 := by
  have h : 0 < x := by linarith [hx.lo]
  have h' : x < 1/2 := by linarith [hx.hi]
  refine ⟨by positivity, ?_, ?_, by positivity, by positivity⟩
  · nlinarith
  · nlinarith [pow_lt_pow_left₀ h' h.le (show 3 ≠ (0:ℕ) by decide)]

-- Shift only the lowest eigenvalue so the dual matrix also dominates the flag score.
private lemma sharp {x : ℝ} (hx : Param x) {S : M} (ha : S.IsHermitian) (e : t S=3)
    (f : t (S*S)=9/2) (g : t (S*S*S)=63/8) :
    ∃ Y : M, t Y = x+(6-3*x^2)/(3-x) ∧ (Y-x • (1:M)).PosSemidef ∧
      ∀ H : M, Ray H → t (S*H)=3/2 → t (S*S*H)=21/8 → (Y-H).PosSemidef := by
  obtain ⟨h3,h2,h3',h4,h5⟩ := powers hx
  have hl := hx.lo
  have hh := hx.hi
  have hr := hx.root
  have hp : 0 < 3-x := by linarith
  obtain ⟨E,hE,he,hse,hes,te,heh⟩ := project ha e f g (x^2) h2 (by linear_combination hr/8)
  let d := -3/2+3*x-x^2
  let R := S + d • E
  let p := 3/2-x^2
  have hR := ha.add (hs hE d)
  have r1 : t R = 3+d := by rw [ta,tc,e,te,mul_one]
  have r2 : t (R*R) = 9/2+2*d*x^2+d^2 := by
    unfold R
    rw [add2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hse, he, tc, tc, tc, tc, f, te]
    ring
  have r3 : t (R*R*R) = 63/8+3*d*x^4+3*d^2*x^2+d^3 := by
    unfold R
    rw [add3, g]
    simp only [Matrix.smul_mul, Matrix.mul_smul, he, hes, mul_assoc S S E, hse, tc, te]
    ring
  refine ⟨(3-x)⁻¹ • (R + p • (1:M)), ?_, ?_, ?_⟩
  · rw [tc, ta, tc, to1, r1]
    unfold p d
    field_simp
    ring
  · have h : (R + (p-x*(3-x)) • (1:M)).PosSemidef := by
      apply shift hR
      rw [r1,r2,r3]
      unfold d p good
      refine ⟨by nlinarith, ?_, ?_⟩
      · linarith only [hh,h3,h4,sq_nonneg x]
      · exact le_of_eq (by linear_combination 3/4*hr)
    convert h.smul (inv_nonneg.mpr hp.le) using 1
    rw [sub_smul p (x*(3-x)), mul_comm x, mul_smul, ← add_sub_assoc,
      smul_sub, inv_smul_smul₀ hp.ne']
  · intro H hH h1 h22
    have eh := heh H hH.tr h1 h22
    have m1 : t (R*H) = 3/2+d*(x^2/3) := by
      unfold R
      rw [add_mul,ta,Matrix.smul_mul,tc,h1,eh]
    have m2 : t (R*R*H) = 21/8+(2*d*x^2+d^2)*(x^2/3) := by
      unfold R
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, he, hes, hse, ta, tc, eh, h22]
      ring
    have h : (R + p • (1:M) - (3-x) • H).PosSemidef := by
      simpa only [one_smul] using
        (bound hR hH.herm hH.idem hH.tr p 1 (3-x) (by
          change good _ _ _
          rw [r1,r2,r3,m1,m2]
          unfold d p good
          refine ⟨by nlinarith, ?_, ?_⟩
          · linarith only [hl,h2,h3',h4,h5]
          · exact le_of_eq (by linear_combination (3/4*x-3/2)*hr)))
    simpa only [smul_sub, inv_smul_smul₀ hp.ne'] using h.smul (inv_nonneg.mpr hp.le)

private lemma Ray.pos {A : M} (h : Ray A) : A.PosSemidef := by
  simpa [h.herm.eq, h.idem] using posSemidef_conjTranspose_mul_self A

private structure Family (A : Fin 9 → M) : Prop where
  ray : ∀ i, Ray (A i)
  pair : ∀ i j, i ≠ j → t (A i*A j)=1/4
  tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    t (A i*A j*A k) = -1/8 ∨ t (A i*A j*A k) = 1/16

private def tot (A : Fin 9 → M) (s : Finset (Fin 9)) := ∑ i ∈ s, A i

variable {A : Fin 9 → M} {s : Finset (Fin 9)}

private lemma basic (h : Family A) :
    (tot A s).PosSemidef ∧ t (tot A s) = s.card ∧
    (∀ i ∈ s, t (tot A s*A i) = (s.card+3:ℝ)/4) ∧
    t (tot A s*tot A s) = s.card*((s.card+3:ℝ)/4) := by
  have tsum (B : Fin 9 → M) : t (∑ i ∈ s, B i) = ∑ i ∈ s, t (B i) := by
    simp [t, trace_sum]
  have m (i) (hi : i ∈ s) : t (tot A s*A i) = (s.card+3:ℝ)/4 := by
    rw [tot, Finset.sum_mul, tsum]
    calc
      _ = ∑ j ∈ s, ((1/4:ℝ) + if j=i then 3/4 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split
        · subst j
          rw [(h.ray i).idem, (h.ray i).tr]
          norm_num
        · rename_i hj
          rw [h.pair j i hj, add_zero]
      _ = _ := by simp [Finset.sum_add_distrib, hi]; ring
  refine ⟨?_, ?_, m, ?_⟩
  · unfold tot
    exact Matrix.posSemidef_sum _ fun i _ => (h.ray i).pos
  · rw [tot, tsum]
    simp [(h.ray _).tr]
  · unfold tot at m ⊢
    rw [Finset.mul_sum, tsum, Finset.sum_congr rfl m]
    simp

private lemma extra (h : Family A) {i : Fin 9} (hi : i ∈ s) :
    let B := tot A (s.erase i)
    let S := tot A s
    let H := A i
    t (S*S*H) = t (B*B*H) + 2*t (S*H) - 1 ∧
    t (S*S*S) = t (B*B*B) + 3*t (S*S*H) - 3*t (S*H) + 1 := by
  intro B S H
  have e : S=B+H := by
    unfold S B H tot
    exact (Finset.sum_erase_add _ _ hi).symm
  have hp : H*H=H := (h.ray i).idem
  have ht : t H=1 := (h.ray i).tr
  rw [e, add3]
  simp only [add_mul, mul_add, ta, hp, ht, rot H B H, mul_assoc B H H, cyc H B]
  constructor <;> ring

private lemma triple (h : Family A) (n : s.card=3) (i : Fin 9) (hi : i ∈ s) :
    let S := tot A s
    t (S*S*S) = 3*t (S*S*A i) ∧
    (t (S*S*A i)=9/4 ∨ t (S*S*A i)=21/8) := by
  have hm := (basic h (s:=s)).2.2.1 i hi
  have he := extra h hi
  obtain ⟨j,k,hjk,hjk'⟩ := Finset.card_eq_two.mp
    (show (s.erase i).card = 2 by rw [Finset.card_erase_of_mem hi,n])
  have hij : i ≠ j := by
    have hn := Finset.notMem_erase i s
    rw [hjk'] at hn
    exact fun e => hn (by simp [e])
  have hik : i ≠ k := by
    have hn := Finset.notMem_erase i s
    rw [hjk'] at hn
    exact fun e => hn (by simp [e])
  have hrev : t (A k*A j*A i)=t (A j*A k*A i) := by
    rw [rot (A j), t, t, ← Complex.conj_re (trace _), ← Complex.star_def, ← trace_conjTranspose]
    simp [conjTranspose_mul, (h.ray _).herm.eq, mul_assoc]
  dsimp only at he ⊢
  rw [hjk', show tot A {j,k} = A j + A k by simp [tot,hjk], add3] at he
  simp only [add_mul, mul_add, ta, (h.ray j).idem, (h.ray k).idem, (h.ray j).tr,
    (h.ray k).tr, h.pair j k hjk, h.pair k j hjk.symm, h.pair j i hij.symm,
    h.pair k i hik.symm, hrev] at he
  rw [n] at hm
  norm_num at hm
  constructor
  · linarith [he.1,he.2]
  · rcases h.tri j k i hjk hij.symm hik.symm with q|q
    · left; linarith [he.1]
    · right; linarith [he.1]

private lemma four (h : Family A) (n : s.card=4) (i : Fin 9) (hi : i ∈ s) :
    let S := tot A s
    t (S*S*A i) ≤ 29/8 ∧ 5/2 + 3*t (S*S*A i) ≤ t (S*S*S) := by
  let b := s.erase i
  have nb : b.card=3 := by unfold b; rw [ Finset.card_erase_of_mem hi,n]
  have hm := (basic h (s:=s)).2.2.1 i hi
  rw [n] at hm
  norm_num at hm
  obtain ⟨he,hf⟩ := extra h hi
  have hh : 27/4 ≤ t (tot A b*tot A b*tot A b) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
    obtain ⟨h1,h2⟩ := triple h nb j hj
    rcases h2 with q|q <;> linarith
  have hg : t (tot A b*tot A b*A i) ≤ 9/8 := by
    unfold tot
    rw [Finset.sum_mul, Finset.sum_mul]
    have tsum (B : Fin 9 → M) : t (∑ j ∈ b, B j) = ∑ j ∈ b, t (B j) := by
      simp [t, trace_sum]
    rw [tsum]
    apply le_trans (b := ∑ _j ∈ b, (3/8:ℝ))
    · apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mul_sum, Finset.sum_mul, tsum]
      apply le_trans (b := ∑ k ∈ b, ((1/16:ℝ) + if j=k then 3/16 else 0))
      · apply Finset.sum_le_sum
        intro k hk
        have ji := (Finset.mem_erase.mp hj).1
        split
        · subst k
          rw [(h.ray j).idem,h.pair j i ji]
          norm_num
        · rename_i hjk
          rcases h.tri j k i hjk ji (Finset.mem_erase.mp hk).1 with q|q <;> rw [q] <;> norm_num
      · norm_num [Finset.sum_add_distrib,hj,nb]
    · norm_num [nb]
  dsimp only
  unfold b at hg hh
  constructor <;> linarith

private def cap (x : ℝ) := x + (3-x)*((6-3*x^2)/(3-x)^2) + 237/1000

-- A common upper bound on the active qutrit scores, with a rank allowance for the flag.
private lemma dual {x : ℝ} (hx : Param x) (h : Family A) (n : s.card ≤ 4) :
    ∃ Y : M, t Y + (4-(s.card:ℝ))*(237/1000) ≤ cap x ∧
      (s.card < 4 → (Y-x • (1:M)).PosSemidef) ∧ ∀ i ∈ s, (Y-A i).PosSemidef := by
  let S := tot A s
  obtain ⟨hp,ht,hm,h2⟩ := basic (s:=s) h
  have hl := hx.lo
  have hh := hx.hi
  have hx' : 0 < 3-x := by linarith
  have hc : cap x = x+(6-3*x^2)/(3-x)+237/1000 := by
    unfold cap
    field_simp
  have low : 2826/1000 ≤ cap x := by
    rw [hc]
    have l : 2589/1000-x ≤ (6-3*x^2)/(3-x) := by
      rw [le_div_iff₀ hx']
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hh.le)]
    linarith
  have dom (b : ℝ) (hb : 0 ≤ b) :
      (b • S + (4837/10000:ℝ) • (1:M) - x • (1:M)).PosSemidef := by
    rw [add_sub_assoc, ← sub_smul]
    exact (hp.smul hb).add (Matrix.PosSemidef.one.smul (show 0 ≤ 4837/10000-x by linarith))
  interval_cases hz : s.card
  · refine ⟨(0:ℝ) • S + (4837/10000:ℝ) • (1:M), ?_, fun _ => dom 0 le_rfl, ?_⟩
    · rw [ta,tc,tc,to1]; norm_num; linarith
    · simp [Finset.card_eq_zero.mp hz]
  · refine ⟨(5163/10000:ℝ) • S + (4837/10000:ℝ) • (1:M), ?_,
        fun _ => dom _ (by norm_num), ?_⟩
    · unfold S; rw [ta,tc,tc,to1,ht]; norm_num; linarith
    intro i hi
    have es : S=A i := by
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hz
      rw [hj,Finset.mem_singleton] at hi
      simp [S,tot,hj,hi]
    rw [es]
    simpa only [one_smul] using bound (h.ray i).herm (h.ray i).herm (h.ray i).idem
      (h.ray i).tr (4837/10000) (5163/10000) 1 (by norm_num [good,(h.ray i).idem,(h.ray i).tr])
  · refine ⟨(4502/10000:ℝ) • S + (4837/10000:ℝ) • (1:M), ?_,
        fun _ => dom _ (by norm_num), ?_⟩
    · unfold S; rw [ta,tc,tc,to1,ht]; norm_num; linarith
    intro i hi
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (s.erase i).card=1 by
      rw [Finset.card_erase_of_mem hi,hz])
    have ji : j ≠ i := (Finset.mem_erase.mp (show j ∈ s.erase i by simp [hj])).1
    obtain ⟨he,hf⟩ := extra h hi
    rw [hj,show tot A {j}=A j by simp [tot], (h.ray j).idem,h.pair j i ji] at he
    rw [hj,show tot A {j}=A j by simp [tot], (h.ray j).idem,(h.ray j).idem,(h.ray j).tr] at hf
    simpa only [one_smul] using bound hp.1 (h.ray i).herm (h.ray i).idem (h.ray i).tr
      (4837/10000) (4502/10000) 1 (by norm_num [good,hf,he,ht,h2,hm i hi])
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨hj1,hj2⟩ := triple h hz j hj
    rcases hj2 with q|q
    · have g : t (S*S*S)=27/4 := by unfold S; linarith
      refine ⟨(9/25:ℝ) • S + (4837/10000:ℝ) • (1:M), ?_, fun _ => dom _ (by norm_num), ?_⟩
      · unfold S; rw [ta,tc,tc,to1,ht]; norm_num; linarith
      intro i hi
      have gg := (triple h hz i hi).1
      unfold S at g
      have gm : t (tot A s*tot A s*A i)=9/4 := by linarith
      simpa only [one_smul] using bound hp.1 (h.ray i).herm (h.ray i).idem (h.ray i).tr
        (4837/10000) (9/25) 1 (by norm_num [good,g,gm,ht,h2,hm i hi])
    · have g : t (tot A s*tot A s*tot A s)=63/8 := by linarith
      obtain ⟨Y,ty,py,dy⟩ := sharp hx hp.1 (by norm_num [ht]) (by norm_num [h2]) g
      refine ⟨Y, ?_, fun _ => py, fun i hi => dy _ (h.ray i) (by norm_num [hm i hi]) ?_⟩
      · rw [ty,hc]; norm_num
      · linarith [(triple h hz i hi).1]
  · refine ⟨(27/100:ℝ) • S + (582/1000:ℝ) • (1:M), ?_, by omega, ?_⟩
    · unfold S; rw [ta,tc,tc,to1,ht]; norm_num; linarith
    intro i hi
    obtain ⟨hg,hf⟩ := four h hz i hi
    simpa only [one_smul] using bound hp.1 (h.ray i).herm (h.ray i).idem (h.ray i).tr
      (582/1000) (27/100) 1 (by norm_num [good,ht,h2,hm i hi]; linarith)

private abbrev V := Fin 3 → ℂ
private def v (i : Fin 9) : V := fun a => z (i.val / 3) (i.val % 3) a.castSucc
private def dot (i j : Fin 9) : ℂ := star (v i) ⬝ᵥ v j
private def H (i : Fin 9) : M := (1/2:ℂ) • vecMulVec (v i) (star (v i))

private lemma phase : ω^3=1 ∧ ω ≠ 1 := by
  have h : ω^2+ω+1=0 := by
    unfold ω
    have hr : (↑(Real.sqrt 3):ℂ)^2=3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    linear_combination Complex.I^2/4*hr + 3/4*Complex.I_sq
  constructor
  · linear_combination (ω-1)*h
  · intro e
    rw [e] at h
    norm_num at h

private lemma unitC {a : ℂ} (ha : a^3=1) : star a * a = 1 := by
  have h : ‖a‖^3=1 := by rw [← norm_pow, ha, norm_one]
  have hn : ‖a‖=1 := by
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp (by simpa using h)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

private lemma samePhase (k l : Fin 3) (hne : k ≠ l) :
    (1 + star (ω^k.val) * ω^l.val)^3 = -1 := by
  obtain ⟨hc,hn⟩ := phase
  have h2 : ω^2 ≠ 1 := by
    intro he
    rw [pow_succ,he,one_mul] at hc
    exact hn hc
  have h3 : ω^2 ≠ ω := by
    intro he
    rw [pow_succ,he,← sq] at hc
    exact h2 hc
  have ne : ω^k.val ≠ ω^l.val := by
    fin_cases k <;> fin_cases l <;> (try contradiction) <;> norm_num <;>
      first | exact hn | exact hn.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | grind
  let b := star (ω^k.val) * ω^l.val
  have hpow (a : ℕ) : (ω^a)^3=1 := by rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
  have hb : b^3=1 := by
    unfold b
    rw [mul_pow,← star_pow,hpow,hpow,star_one,one_mul]
  have nb : b-1 ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    have hh := congrArg (fun y => ω^k.val*y) h
    dsimp only [b] at hh
    rw [← mul_assoc,mul_comm _ (star _),unitC (hpow _),one_mul,mul_one] at hh
    exact ne hh.symm
  have e : b^2+b+1=0 := by
    apply (mul_eq_zero.mp (show (b-1)*(b^2+b+1) = 0 by linear_combination hb)).resolve_left nb
  change (1+b)^3= -1
  linear_combination (b+2)*e

private lemma dots (i j : Fin 9) : dot i j = (if i=j then 2 else dot i j) ∧
    (i ≠ j → dot i j ^ 3 = -1) := by
  let w (r : Fin 3) (k : ℕ) : V := fun a => z r.val k a.castSucc
  have aux (r s : Fin 3) (k l : ℕ) :
      star (w r k) ⬝ᵥ w s l =
        if r=s then 1+star (ω^k)*ω^l else
        if (r.val+1)%3=s.val then -(star (ω^k)) else -(ω^l) := by
    fin_cases r <;> fin_cases s <;> norm_num [w,z,e,dotProduct,Fin.sum_univ_succ,add_comm]
  let r : Fin 3 := ⟨i.val/3, by omega⟩
  let s : Fin 3 := ⟨j.val/3, by omega⟩
  let k : Fin 3 := ⟨i.val%3, by omega⟩
  let l : Fin 3 := ⟨j.val%3, by omega⟩
  have eq : dot i j = _ := aux r s k.val l.val
  have hpow (a : ℕ) : (ω^a)^3=1 := by rw [← pow_mul,mul_comm,pow_mul,phase.1,one_pow]
  constructor
  · split
    · rename_i hij
      have h1 : r=s := by simp [r,s,hij]
      have h2 : k=l := by simp [k,l,hij]
      rw [eq,if_pos h1,h2,unitC (hpow _)]
      norm_num
    · rfl
  · intro hij
    rw [eq]
    split
    · rename_i hrs
      apply samePhase k l
      intro hkl
      apply hij
      have he := congrArg Fin.val hrs
      have hf := congrArg Fin.val hkl
      dsimp [r,s,k,l] at he hf
      omega
    · split <;> rw [Odd.neg_pow (by exact ⟨1,rfl⟩ : Odd 3)]
      · rw [← star_pow,hpow,star_one]
      · rw [hpow]

private lemma signC {a : ℂ} (ha : a^3= -1) : a.re= -1 ∨ a.re=1/2 := by
  have h : (a+1)*(a^2-a+1)=0 := by linear_combination ha
  rcases mul_eq_zero.mp h with e|e
  · left
    rw [eq_neg_of_add_eq_zero_left e]
    simp
  · right
    have u := unitC (show (-a)^3=1 by rw [Odd.neg_pow (by exact ⟨1,rfl⟩ : Odd 3),ha,neg_neg])
    simp only [star_neg,neg_mul,mul_neg,neg_neg] at u
    have he : a+star a=1 := by linear_combination (star a)*e - (a-1)*u
    have hh := congrArg Complex.re he
    simp at hh
    linarith

private lemma family : Family H := by
  have dd (i) : dot i i = 2 := by simpa using (dots i i).1
  have rev (i j) : dot j i = star (dot i j) := by
    rw [dot,dot, star_dotProduct]
  constructor
  · intro i
    constructor
    · simp [H,IsHermitian,conjTranspose_vecMulVec]
    · unfold H
      rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
        show star (v i) ⬝ᵥ v i=2 from dd i, smul_smul,smul_smul]
      norm_num
    · simp only [t,H,trace_smul,trace_vecMulVec, dotProduct_comm (v i),
        show star (v i) ⬝ᵥ v i=2 from dd i,smul_eq_mul]
      norm_num
  · intro i j hij
    have hu := unitC (show (-dot i j)^3=1 by
      rw [Odd.neg_pow (by exact ⟨1,rfl⟩ : Odd 3),(dots i j).2 hij,neg_neg])
    simp only [star_neg,neg_mul,mul_neg,neg_neg] at hu
    have eq : (H i*H j).trace = 1/4 := by
      simp only [H,Matrix.smul_mul,Matrix.mul_smul, vecMulVec_mul_vecMulVec,
        vecMulVec_smul,trace_smul,trace_vecMulVec,smul_eq_mul,dotProduct_comm (v i)]
      change (1/2:ℂ)*(1/2*(dot i j * dot j i))=_
      rw [rev i j,mul_comm (dot i j),hu]
      norm_num
    norm_num [t,eq]
  · intro i j k hij hik hjk
    have eq : (H i*H j*H k).trace = (1/8:ℂ)*(dot i j*dot j k*dot k i) := by
      simp only [H,Matrix.smul_mul,Matrix.mul_smul, vecMulVec_mul_vecMulVec,
        vecMulVec_smul,trace_smul,trace_vecMulVec,smul_eq_mul,dotProduct_comm (v i)]
      unfold dot
      ring
    have h := signC (show (dot i j*dot j k*dot k i)^3= -1 by
      rw [mul_pow,mul_pow,(dots i j).2 hij,(dots j k).2 hjk,(dots k i).2 hik.symm]
      norm_num)
    unfold t
    rw [eq]
    rcases h with q|q <;> norm_num [Complex.mul_re,q]

private def block : M4 →ₗ[ℝ] M where
  toFun B := B.submatrix Fin.castSucc Fin.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma block1 : block 1 = 1 := Matrix.submatrix_one _ (Fin.castSucc_injective _)

-- The last term is linear in the full flag trace, which stays one on the noisy line.
private def score (x : ℝ) : (Fin 10 → M4) →ₗ[ℝ] ℝ where
  toFun P := (∑ i : Fin 9, t (H i * block (P i.castSucc))) +
    x*t (block (P 9)) + 237/1000*(P 9).trace.re
  map_add' P Q := by
    simp only [Pi.add_apply,map_add,mul_add,ta,Finset.sum_add_distrib,trace_add,Complex.add_re]
    ring
  map_smul' r P := by
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Matrix.mul_smul,tc,← Finset.mul_sum,
      trace_smul,Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul]
    ring

open LinearMap in
private lemma count {B : M4} (h : B*B=B) :
    0 ≤ B.trace.re ∧ (B ≠ 0 → 1 ≤ B.trace.re) := by
  have he : IsIdempotentElem B.toLin' := by
    change B.toLin' ∘ₗ B.toLin' = _
    rw [← Matrix.toLin'_mul,h]
  have ht := he.isProj_range.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht,Complex.natCast_re]
  refine ⟨by positivity, fun hn => ?_⟩
  have hp : Module.finrank ℂ (LinearMap.range B.toLin') ≠ 0 := by
    intro hz
    have hf := he.eq_zero_of_trace_eq_zero (by rw [Matrix.trace_toLin'_eq,ht,hz,Nat.cast_zero])
    exact hn (Matrix.toLin'.injective (by rw [hf,map_zero]))
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma compare {Y Z : M} {B : M4} (hb : Bᴴ=B ∧ B*B=B) (hd : (Y-Z).PosSemidef) :
    t (Z * block B) ≤ t (Y * block B) := by
  have h : B.PosSemidef := by
    simpa only [hb.1,hb.2] using posSemidef_conjTranspose_mul_self B
  have h' : (block B).PosSemidef := h.submatrix Fin.castSucc
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h'.nonneg
  have ht := (Complex.nonneg_iff.mp (hd.mul_mul_conjTranspose_same C).trace_nonneg).1
  rw [trace_mul_cycle] at ht
  rw [← sub_nonneg, ← ts, ← sub_mul, hC]
  change 0 ≤ ((Y-Z)*(Cᴴ*C)).trace.re
  rw [trace_mul_comm]
  exact ht

private lemma projective {x : ℝ} (hx : Param x) (P : Fin 10 → M4)
    (hp : ∀ a, (P a)ᴴ=P a ∧ P a*P a=P a) (hsum : ∑ a, P a=1) :
    score x P ≤ cap x := by
  classical
  let s := Finset.univ.filter (fun i : Fin 9 => P i.castSucc ≠ 0)
  have mem (i : Fin 9) : i ∈ s ↔ P i.castSucc ≠ 0 := by simp [s]
  have hsum' : (∑ i : Fin 9, P i.castSucc) + P 9=1 := by
    rw [Fin.sum_univ_castSucc] at hsum
    exact hsum
  have hr : (s.card:ℝ) + (P 9).trace.re ≤ 4 := by
    have h := congrArg (fun B : M4 => B.trace.re) hsum'
    simp only [trace_add,trace_sum,Complex.add_re,Complex.re_sum,trace_one,Fintype.card_fin,
      Complex.natCast_re] at h
    norm_num at h
    rw [← h]
    apply add_le_add_left
    calc
      _ = ∑ i : Fin 9, if P i.castSucc ≠ 0 then (1:ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp [s]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact (count (hp _).2).2 (by assumption)
        · exact (count (hp _).2).1
  have hn : s.card ≤ 4 := by
    have h : (s.card:ℝ) ≤ 4 := by linarith [(count (hp 9).2).1]
    exact_mod_cast h
  obtain ⟨Y,ty,dy,di⟩ := dual hx family hn
  have he : (∑ i : Fin 9, t (Y * block (P i.castSucc))) + t (Y * block (P 9)) = t Y := by
    have hf := congrArg block hsum'
    rw [map_add,map_sum,block1] at hf
    have hg := congrArg (fun B => t (Y*B)) hf
    simpa only [mul_add,trace_add,Complex.add_re,Finset.mul_sum,t,trace_sum,Complex.re_sum,mul_one] using hg
  have h1 : (∑ i : Fin 9, t (H i * block (P i.castSucc))) ≤
      ∑ i : Fin 9, t (Y * block (P i.castSucc)) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : P i.castSucc=0
    · simp [hi]
    exact compare (hp _) (di i ((mem i).mpr hi))
  have h2 : x*t (block (P 9)) ≤ t (Y * block (P 9)) := by
    by_cases hf : P 9=0
    · simp [hf,t]
    have hh : s.card<4 := by
      have h : (s.card:ℝ)<4 := by linarith [(count (hp 9).2).2 hf]
      exact_mod_cast h
    simpa only [Matrix.smul_mul,one_mul,tc] using compare (hp 9) (dy hh)
  change (∑ i : Fin 9, t (H i * block (P i.castSucc))) + x*t (block (P 9)) +
    237/1000*(P 9).trace.re ≤ cap x
  linarith

private lemma topTrace (B : M4) : B.trace = (block B).trace + B 3 3 := by
  rw [trace,Fin.sum_univ_castSucc]
  rfl

private lemma first (i : Fin 9) :
    block (flaggedHesse i.castSucc) = (1/3:ℝ) • H i ∧
    (flaggedHesse i.castSucc).trace = (1/3:ℂ) := by
  have e : flaggedHesse i.castSucc 3 3 = 0 := by
    have ez (r k : ℕ) : z r k 3 = 0 := by
      simp [z,OMA.S_flagged_hesse_ququart_projective_simulability.e,
        show 3 ≠ (r+1)%3 by omega,show 3 ≠ (r+2)%3 by omega]
    simp [flaggedHesse, i.isLt,vecMulVec,ez]
  have b : block (flaggedHesse i.castSucc) = (1/3:ℝ) • H i := by
    have f : block (flaggedHesse i.castSucc) =
        (1/6:ℂ) • vecMulVec (v i) (star (v i)) := by
      unfold flaggedHesse
      rw [if_pos (show i.castSucc.val < 9 from i.isLt)]
      rfl
    have sm (a : ℝ) (B : M) : a • B = (a:ℂ) • B := rfl
    rw [f,H,sm,smul_smul]
    norm_num
  have ht : (H i).trace = 1 := by
    have hh := (family.ray i).pos.trace_nonneg
    exact Complex.ext (family.ray i).tr (Complex.nonneg_iff.mp hh).2.symm
  refine ⟨b, ?_⟩
  rw [topTrace,e,b,trace_smul,ht]
  norm_num [Complex.real_smul]

private lemma last :
    block (flaggedHesse 9) = 0 ∧ (flaggedHesse 9).trace = 1 := by
  have h : block (flaggedHesse 9) = 0 := by
    ext i j
    have hi : i.val ≠ 3 := by omega
    change flaggedHesse 9 i.castSucc j.castSucc = 0
    simp [flaggedHesse,vecMulVec,e,hi]
  rw [topTrace,h]
  simp [flaggedHesse,vecMulVec,e]

private lemma noise (r y : ℝ) (i : Fin 10) (ht : (flaggedHesse i).trace = (y : ℂ)) :
    block (depolarize r flaggedHesse i) =
      r • block (flaggedHesse i) + ((1-r)*(y/4)) • (1:M) := by
  have he : depolarize r flaggedHesse i =
      r • (flaggedHesse i) + ((1-r)*(y/4)) • (1:M4) := by
    unfold depolarize
    have sm (a : ℝ) (B : M4) : a • B = (a:ℂ) • B := rfl
    rw [ht,smul_smul,sm,sm]
    push_cast
    rfl
  rw [he,map_add,map_smul,map_smul,block1]

private lemma calibration (x r : ℝ) : score x (depolarize r flaggedHesse) =
    x+(3-x)*((1+3*r)/4)+237/1000 := by
  have hf : (depolarize r flaggedHesse 9).trace = 1 := by
    simp [depolarize,trace_smul,last.2,trace_one]
  have he (i : Fin 9) : t (H i * block (depolarize r flaggedHesse i.castSucc)) =
      (1+3*r)/12 := by
    rw [noise r (1/3) _ (by push_cast; exact (first i).2), (first i).1, mul_add,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,(family.ray i).idem,
      ta,tc,tc,tc,(family.ray i).tr]
    ring
  change (∑ i : Fin 9, t (H i * block (depolarize r flaggedHesse i.castSucc))) +
    x*t (block (depolarize r flaggedHesse 9)) + 237/1000*(depolarize r flaggedHesse 9).trace.re = _
  simp only [he,hf,noise r 1 9 (by simpa using last.2),last.1,smul_zero,zero_add,tc,to1,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.one_re]
  push_cast
  ring

end HesseCert

open HesseCert in
theorem OMA.solution : OMA.R_flagged_hesse_ququart_projective_simulability_R2.H2 := by
  intro x hl hh hr
  exact ⟨score x, calibration x, fun P hp _ hs => projective ⟨hl,hh,hr⟩ P hp hs⟩
