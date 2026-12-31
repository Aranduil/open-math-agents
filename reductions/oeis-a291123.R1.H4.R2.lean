import OMAReductions.R_oeis_a291123_R1

/-
# A291123(iii), prime-constrained ternary form and simultaneous barriers

Credit: @retiredrats
Source: https://oeis.org/A291123
Inspired by the endpoint obstruction of @PianothShaveck for a quartic problem.
-- Source: https://lefttosolve.com/p/oeis-a260418-c2 (via LTS Wiki)

For the ternary problem one can block a whole periodic grid, including
both endpoints and arbitrarily many interior bands, for arbitrarily long
runs of targets. The blocking lemma does not assume primality of 2*x+1.

The reduction uses the two-square theorem in the other direction.
Only if both endpoint searches are obstructed does it require a
prime-constrained shift in the interior, tested by prime valuations.
-/
namespace OMA.R_oeis_a291123_R1_H4_R2

def H1 : Prop :=
  ∀ n : ℕ, n < 8388608 →
    ∃ u j w : ℕ, (4*u+3).Prime ∧ n=2*u*(u+1)+j*(j+1)+w^2

def H2 : Prop :=
  ∀ n X : ℕ, 8388608 ≤ n → 2*X^2 ≤ 4*n+3 → 4*n+3 < 2*(X+1)^2 →
    let blocked := fun x : ℕ =>
      let r := 4*n+3-2*x^2
      ∃ p ∈ r.primeFactors, p%4=3 ∧ ¬ Even (padicValNat p r)
    (∀ x : ℕ, x ≤ X → (2*x+1).Prime → (x ≤ 100 ∨ X ≤ x+100) → blocked x) →
    ∃ x : ℕ, 100 < x ∧ x+100 < X ∧ (2*x+1).Prime ∧ ¬ blocked x

theorem obstruction {p a b : ℕ} (hp : p.Prime) (md : p%4=3)
    (e : a^2+b^2 ≡ p [MOD p^2]) : False := by
  have dv : p ∣ a^2+b^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (e.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
  have no : ¬ p^2 ∣ a^2+b^2 := by
    intro d
    have bad := Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
    have t := Nat.le_of_dvd hp.pos bad
    nlinarith [hp.two_le]
  have nz : a^2+b^2 ≠ 0 := fun h => no (by rw [h];exact dvd_zero _)
  have f : Fact p.Prime := ⟨hp⟩
  have lt : 1 ≤ padicValNat p (a^2+b^2) := (padicValNat_dvd_iff_le nz).mp (by simpa)
  have small : ¬ 2 ≤ padicValNat p (a^2+b^2) := mt (padicValNat_dvd_iff_le nz).mpr no
  have even := Nat.eq_sq_add_sq_iff.mp (show ∃ x y : ℕ, a^2+b^2=x^2+y^2 from ⟨a,b,rfl⟩)
    p (Nat.mem_primeFactors.mpr ⟨hp,dv,nz⟩) md
  obtain ⟨k,h⟩ := even
  omega

theorem covers (s : Finset (ℕ × ℕ)) :
    ∃ R M : ℕ, 0 < M ∧ 4 ∣ M ∧ R%4=3 ∧
    ∀ v ∈ s, ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2 ∣ M ∧
        R+4*v.1 ≡ 2*v.2^2+p [MOD p^2] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨3,4,by decide,dvd_refl _,rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨R,M,pos,dv,eq,ok⟩ := ih
    obtain ⟨p,gt,hp,md⟩ := Nat.forall_exists_prime_gt_and_modEq M
      (by decide : (4:ℕ) ≠ 0) (by decide : Nat.Coprime 3 4)
    have co := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ M from
      fun d => gt.not_ge (Nat.le_of_dvd pos d))
    let z := 2*a.2^2+p+(p^2-1)*(4*a.1)
    obtain ⟨T,tr,tz⟩ := Nat.chineseRemainder (co.symm.pow_right 2) R z
    have pm : 0 < p := hp.pos
    refine ⟨T,M*p^2,by positivity,dvd_mul_of_dvd_left dv _,?_,?_⟩
    · exact (show T%4=R%4 from tr.of_dvd dv).trans eq
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|vIn
    · refine ⟨p,hp,md,dvd_mul_left _ _,(tz.add_right _).trans ?_⟩
      have one : p^2-1+1=p^2 := Nat.sub_add_cancel (show 0 < p^2 by positivity)
      unfold z
      rw [add_assoc,← show (p^2-1+1)*(4*v.1) = (p^2-1)*(4*v.1)+4*v.1 by ring,one]
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_right (p^2) (4*v.1))).add_left (2*v.2^2+p)
    obtain ⟨q,hq,mo,d,e⟩ := ok _ vIn
    exact ⟨q,hq,mo,dvd_mul_of_dvd_left d _,((tr.of_dvd d).add_right _).trans e⟩

theorem forbidden_blocks (B L T : ℕ) :
    ∃ n M X : ℕ, T < n ∧ B < M ∧ M ∣ X ∧ M*T < X ∧
      ∀ i : ℕ, i < L →
        2*X^2 ≤ 4*(n+i)+3 ∧ 4*(n+i)+3 < 2*(X+1)^2 ∧
        ∀ x y z : ℕ, 2*x^2+y^2+z^2 = 4*(n+i)+3 →
          ∀ j : ℕ, j ≤ B → ¬ (x ≡ j [MOD M] ∨ x+j ≡ 0 [MOD M]) := by
  obtain ⟨R,D,pos,fd,hR,H⟩ := covers (Finset.range L ×ˢ Finset.range (B+1))
  let M := D*(B+1)
  let X := M*(T+R+4*L+2)
  have hm : B < M := Nat.le_mul_of_pos_left (B+1) pos
  have mx : M ∣ X := dvd_mul_right _ _
  have large : T+R+4*L+2 ≤ X :=
    Nat.le_mul_of_pos_left _ (show 0 < M by omega)
  have dx : D ∣ X := dvd_trans (dvd_mul_right D (B+1)) mx
  have fX : 4 ∣ X := dvd_trans fd dx
  have fe : 4 ∣ 2*X^2 := dvd_mul_of_dvd_right (dvd_pow fX (by decide : 2 ≠ 0)) _
  obtain ⟨u,hu⟩ := fe
  have eq : 4*(u+R/4)+3=2*X^2+R := by omega
  have xx : 2*X ≤ X^2 := by nlinarith only [show 2 ≤ X by omega]
  have grid : M*T < X := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  refine ⟨u+R/4,M,X,by omega,hm,mx,grid,?_⟩
  intro i hi
  refine ⟨by omega,by nlinarith,?_⟩
  intro x y z e j hj alt
  obtain ⟨p,hp,md,pd,r⟩ := H (i,j)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr (by omega)⟩)
  change R+4*i ≡ 2*j^2+p [MOD p^2] at r
  have pm : p^2 ∣ M := dvd_mul_of_dvd_left pd _
  have px : p^2 ∣ X := dvd_trans pd dx
  have sq : x^2 ≡ j^2 [MOD p^2] := by
    rcases alt with t|t
    · exact (t.of_dvd pm).pow 2
    · have f := Nat.modEq_zero_iff_dvd.mp (t.of_dvd pm)
      have a := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left f x)).add_right (j^2)
      have b := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left f j)).add_right (x^2)
      rw [zero_add] at a b
      exact b.symm.trans ((show (x+j)*j+x^2=(x+j)*x+j^2 by ring) ▸ a)
  have total : 4*(u+R/4+i)+3 ≡ 2*j^2+p [MOD p^2] := by
    rw [show 4*(u+R/4+i)+3=2*X^2+(R+4*i) by omega]
    have dvd : p^2 ∣ 2*X^2 := dvd_mul_of_dvd_right (dvd_pow px (by decide : 2 ≠ 0)) _
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr dvd).add r
  apply obstruction (a:=y) (b:=z) hp md
  apply Nat.ModEq.add_left_cancel' (2*x^2)
  rw [← add_assoc,e]
  exact total.trans ((sq.mul_left 2).add_right p).symm

theorem near_root (n : ℕ) : ∃ X : ℕ, 2*X^2 ≤ 4*n+3 ∧ 4*n+3 < 2*(X+1)^2 := by
  let X := Nat.sqrt (2*n+1)
  have a : X*X ≤ 2*n+1 := Nat.le_sqrt.mp le_rfl
  have b : ¬ (X+1)*(X+1) ≤ 2*n+1 := fun k => (Nat.lt_succ_self X).not_ge (Nat.le_sqrt.mpr k)
  exact ⟨X,by rw [pow_two];omega,by rw [pow_two];omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a291123_R1.H4 := by
  intro h1 h2 n
  by_cases small : n < 8388608
  · obtain ⟨u,j,w,p,e⟩ := h1 n small
    refine ⟨2*u+1,2*j+1,2*w,by rwa [show 2*(2*u+1)+1=4*u+3 by ring],?_⟩
    rw [e];ring
  obtain ⟨X,lo,hi⟩ := near_root n
  let blocked := fun x : ℕ =>
    let r := 4*n+3-2*x^2
    ∃ p ∈ r.primeFactors, p%4=3 ∧ ¬ Even (padicValNat p r)
  have finish (x : ℕ) (b : x ≤ X) (pr : (2*x+1).Prime) (ok : ¬ blocked x) :
      ∃ x y z : ℕ, (2*x+1).Prime ∧ 2*x^2+y^2+z^2 = 4*n+3 := by
    have bound := Nat.pow_le_pow_left b 2
    have even : ∀ p ∈ (4*n+3-2*x^2).primeFactors, p%4=3 →
        Even (padicValNat p (4*n+3-2*x^2)) := by
      intro p hp m
      exact Classical.byContradiction (fun bad => ok ⟨p,hp,m,bad⟩)
    obtain ⟨y,z,e⟩ := Nat.eq_sq_add_sq_iff.mpr even
    exact ⟨x,y,z,pr,by omega⟩
  by_cases edges : ∀ x : ℕ, x ≤ X → (2*x+1).Prime → (x ≤ 100 ∨ X ≤ x+100) → blocked x
  · obtain ⟨x,_,b,pr,ok⟩ := h2 n X (by omega) lo hi edges
    exact finish x (by omega) pr ok
  · push Not at edges
    obtain ⟨x,b,pr,_,ok⟩ := edges
    exact finish x b pr ok

end OMA.R_oeis_a291123_R1_H4_R2
