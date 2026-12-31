import OMAReductions.R_mo_461569_R1_H1_R2

/-
# A stronger exponential bound via consecutive residues

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
In the unsplit case @PythonProgrammer77 derives r*10^r < a in
https://github.com/lefttosolve2/open-math-agents/pull/403629 .
Here we combine divisibilities at two consecutive indices, with a
different weighting, to prove 4*r^2*10^r + 2*r ≤ a. This estimate
does not need the parity condition on a.
In the split case we force the cofactor of 25^r into 9 mod 16 and
exclude its first two possible values. For the final substitution
k = B(1+Bv), as in #403629, we also keep the divisibility B ∣ v+1.
-/
namespace OMA.R_mo_461569_R1_H1_R2_H2_R2

/-- Exponential separation in the branch where both powers divide k. -/
def H1 : Prop :=
  ∀ k r a : ℕ, 1 < r → 4*r < a → 10^(2*r) ∣ k → k*(k+1) = 10^a+10^(2*r) →
    4*r^2*10^r + 2*r ≤ a

/-- Split side, with d = a − 2r. The linear relation carries the orientation. -/
def H2 : Prop :=
  ∀ r d x y : ℕ, 1 < r → r%2 = 1 → 0 < d → (d+r)%24 = 0 →
    41 ≤ y → y%16 = 9 → 25^r*y = 4^r*x + 1 → x*y ≠ 10^d + 1

/-- Same side, with s = a − 4r and k = B(1+Bv). -/
def H3 : Prop :=
  ∀ r s v : ℕ, 1 < r → r%2 = 1 → 0 < s → (s+3*r)%24 = 0 →
    4*r^2*10^r + 2*r ≤ s+4*r →
    0 < v → 10^(2*r) ∣ v+1 → (1+10^(2*r)*v)^2+v ≠ 10^s

theorem cofactor {r x y d : ℕ} (hr : 1 < r) (par : r%2 = 1) (hd : 0 < d)
    (lin : 25^r*y = 4^r*x + 1) (prod : x*y = 10^d+1) :
    41 ≤ y ∧ y%16 = 9 := by
  have a : 25^r % 16 = 9 := by
    have z : (25^2)^(r/2) ≡ 1^(r/2) [MOD 16] :=
      (show 25^2 ≡ 1 [MOD 16] by decide).pow _
    rw [one_pow, ← pow_mul] at z
    have w := z.mul_right 25
    rw [one_mul, ← pow_succ,show 2*(r/2)+1 = r by omega] at w
    exact w
  have b : 16 ∣ 4^r*x :=
    dvd_mul_of_dvd_left (pow_dvd_pow 4 (show 2 ≤ r by omega)) _
  have e : (25^r*y)%16 = 1 := by rw [lin]; omega
  rw [Nat.mul_mod, a] at e
  have u : y%16 = 9 := by omega
  have v : y ∣ 10^d+1 := prod ▸ dvd_mul_left _ _
  have h3 : ¬ 3 ∣ y := by
    intro z
    have t := z.trans v
    have g := (show 10 ≡ 1 [MOD 3] by decide).pow d
    rw [one_pow] at g
    change 10^d % 3 = 1 at g
    omega
  have h5 : ¬ 5 ∣ y := by
    intro z
    have t := z.trans v
    have g : 5 ∣ 10^d := dvd_pow (by decide) hd.ne'
    omega
  have n9 : y ≠ 9 := fun e => h3 (by rw [e]; decide)
  have n25 : y ≠ 25 := fun e => h5 (by rw [e]; decide)
  exact ⟨by omega,u⟩

theorem pull_back {k a r : ℕ} (hr : 1 < r) (low : 8*r < a)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a+10^(2*r)) :
    ∃ v : ℕ, 0 < v ∧ 10^(2*r) ∣ v+1 ∧
      (1+10^(2*r)*v)^2+v = 10^(a-4*r) := by
  let B : ℕ := 10^(2*r)
  let s := a-4*r
  have pos : 0 < B := by unfold B; positivity
  have hi : 10^a = B*(B*10^s) := by
    unfold B s
    rw [← pow_add,← pow_add, show 2*r+(2*r+(a-4*r)) = a by omega]
  obtain ⟨u,h⟩ := dv
  change k = B*u at h
  have e : B*u^2+u = B*10^s+1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [show B*(B*10^s+1) = B*(B*10^s)+B by ring]
    rw [hi,h] at eq
    change B*u*(B*u+1) = B*(B*10^s)+B at eq
    rw [← eq]
    ring
  have un : 0 < u := by
    by_contra! z
    rw [show u = 0 by omega] at e
    simp at e
  have d : B ∣ u-1 := by
    have h' : B ∣ B*u^2+(u-1) := ⟨10^s,by omega⟩
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h'
  obtain ⟨v,hv⟩ := d
  have eu : u = 1+B*v := by omega
  have new : u^2+v = 10^s := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [mul_add]
    omega
  have ds : B ∣ 10^s := pow_dvd_pow _ (by unfold s; omega)
  have vv : B ∣ v+1 := by
    have del : B ∣ u^2 - 1 := ⟨v*(2+B*v),by
      rw [eu,show (1+B*v)^2 = B*(v*(2+B*v))+1 by ring,Nat.add_sub_cancel]⟩
    have g : B ∣ (u^2-1)+(v+1) := by
      have hu : 0 < u^2 := by positivity
      rw [show u^2-1+(v+1) = 10^s by omega]
      exact ds
    exact (Nat.dvd_add_right del).mp g
  have vp : 0 < v := by
    have t := Nat.le_of_dvd (by omega : 0 < v+1) vv
    have : 10 ≤ B := by
      simpa [B] using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 2*r by omega)
    omega
  exact ⟨v,vp,vv,by rw [← eu];exact new⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_461569_R1_H1_R2.H2 := by
  intro estimate splitSide sameSide k a r _ ha hr cls order d2 side eq
  have par : r%2 = 1 := by omega
  rcases side with d5|⟨d5,low⟩
  · obtain ⟨x,hx⟩ := d2
    obtain ⟨y,hy⟩ := d5
    rw [pow_mul] at hx hy
    change k = 4^r*x at hx
    change k+1 = 25^r*y at hy
    have lin : 25^r*y = 4^r*x+1 := hy.symm.trans (congrArg (·+1) hx)
    have prod : x*y = 10^(a-2*r)+1 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (10:ℕ)^(2*r))
      calc
        _ = (4^r*x)*(25^r*y) := by
          rw [pow_mul,show (10:ℕ)^2 = 4*25 by decide,mul_pow];ring
        _ = _ := by rw [← hy,← hx,eq,mul_add,mul_one,← pow_add,Nat.add_sub_cancel' order.le]
    have safe := cofactor hr par (show 0 < a-2*r by omega) lin prod
    exact splitSide r (a-2*r) x y hr par (by omega) (by omega) safe.1 safe.2 lin prod
  · have cop : Nat.Coprime (2^(2*r)) (5^(2*r)) :=
      ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
    have d := cop.mul_dvd_of_dvd_of_dvd d2 d5
    rw [← mul_pow] at d
    have high := estimate k r a hr (by omega) d eq
    obtain ⟨v,vp,dv,e⟩ := pull_back hr low d eq
    exact sameSide r (a-4*r) v hr par (by omega) (by omega) (by omega) vp dv e
end OMA.R_mo_461569_R1_H1_R2_H2_R2
