import OMAReductions.R_oeis_a230596_R2

/-
# A230596: a divisor-chain criterion for arbitrary odd least summands

Credit: @retiredrats
Source: https://oeis.org/A230596
Norm viewpoint: @PythonProgrammer77
-- Source: https://lefttosolve.com/p/oeis-a230596 (via LTS Wiki)

Let x=h(h+1)/2 be odd and K=2h+1 prime. A chain of K³+1
nontrivial squarefree divisors of F=1+2xD², prime to K!, gives a
proper norm divisor of F with prescribed orientation. Multiply the
two factors with the opposite sign to get a nontrivial y+z=D.
This works for unbounded h, not just the short local tables in
our companion reduction on the other branch.

In particular, if no ordered solution exists, then for EACH fixed
such x<n, either F has at most K³ distinct prime factors above K,
or there is an exceptional small y<x. The latter occurs for only
O_x(sqrt(N)) inputs n up to N, by the displayed square condition.
-/

namespace OMA.R_oeis_a230596_R2_H1_R2

def H1 : Prop :=
  ∀ h D : ℕ, 0 < h → 0 < D →
    let m := h*(h+1)
    let F := 1+m*D^2
    let K := 2*h+1
    ∀ d : Fin (K^3+1) → ℕ, StrictMono d →
      (∀ i j, i < j → d i ∣ d j) →
      (∀ i, 1 < d i ∧ Squarefree (d i) ∧ (d i).Coprime K.factorial ∧ d i ∣ F) →
      ∃ (q : ℕ) (a b : ℤ), 1 < q ∧ q < F ∧ q ∣ F ∧ b ≠ 0 ∧
        a^2+(m:ℤ)*b^2=q ∧ (q:ℤ) ∣ a+(m:ℤ)*D*b

def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → (8*n-15).Prime → (8*n+17).Prime →
    (∀ h x : ℕ, (2*h+1).Prime → 2*x=h*(h+1) → x%2=1 → x<n →
      let K := 2*h+1
      ∀ d : Fin (K^3+1) → ℕ, StrictMono d →
        (∀ i j, i < j → d i ∣ d j) →
        (∀ i, 1 < d i ∧ Squarefree (d i) ∧ (d i).Coprime K.factorial ∧
          d i ∣ 1+2*x*(n-x)^2) →
        ∃ y : ℕ, 0 < y ∧ y < x ∧ 2*y ≤ n-x ∧ IsSquare (8*x*y*(n-x-y)+1)) →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧ x*y*z=t*(t+1)/2 ∧
      p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

theorem turn {m D q : ℕ} {a b : ℤ} (mp : 1 < m) (qp : 1 < q)
    (qs : q < 1+m*D^2) (qF : q ∣ 1+m*D^2)
    (bn : b ≠ 0) (eq : a^2+(m:ℤ)*b^2=q) (dv : (q:ℤ) ∣ a+(m:ℤ)*D*b) :
    ∃ u v : ℕ, u^2+m*v^2=1+m*D^2 ∧ v < D := by
  have dd : (q:ℤ) ∣ 1+(m:ℤ)*D^2 := by exact_mod_cast qF
  have qi : (0:ℤ) < q := by omega
  have mf : (1:ℤ) < m := by omega
  have g : (q:ℤ) ∣ (D:ℤ)*a-b := by
    rw [show (D:ℤ)*a-b=D*(a+(m:ℤ)*D*b)-(1+(m:ℤ)*D^2)*b by ring]
    exact dvd_sub (dvd_mul_of_dvd_right dv _) (dvd_mul_of_dvd_left dd _)
  obtain ⟨t,et⟩ := dv
  obtain ⟨w,ew⟩ := g
  have one : a*t-(m:ℤ)*b*w=1 := by
    apply mul_left_cancel₀ qi.ne'
    linear_combination -a*et+(m:ℤ)*b*ew+eq
  have ds : b*t+a*w=D := by
    apply mul_left_cancel₀ qi.ne'
    linear_combination -b*et-a*ew+(D:ℤ)*eq
  have factor : (q:ℤ)*(t^2+(m:ℤ)*w^2)=1+(m:ℤ)*D^2 := by
    rw [← eq,← ds]
    linear_combination (a*t-(m:ℤ)*b*w+1)*one
  have wn : w ≠ 0 := by
    intro z
    rw [z,mul_zero,sub_zero] at one
    have wt : t=1 ∨ t= -1 := by
      have := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right
        (show IsUnit (a*t) by rw [one];exact isUnit_one))
      exact this
    have qsmall : (q:ℤ) < 1+(m:ℤ)*D^2 := by exact_mod_cast qs
    rcases wt with wt|wt <;> rw [wt,z] at factor <;> nlinarith
  let u := a*t+(m:ℤ)*b*w
  let v := b*t-a*w
  have norm : u^2+(m:ℤ)*v^2=1+(m:ℤ)*D^2 := by
    unfold u v
    rw [← factor,← eq];ring
  have large : 1 < u^2 := by
    have e : u=1+2*(m:ℤ)*(b*w) := by unfold u;nlinarith
    have nz : b*w ≠ 0 := mul_ne_zero bn wn
    have alt : u ≤ -3 ∨ 3 ≤ u := by
      rcases lt_or_gt_of_ne nz with neg|pos
      · left;nlinarith [show b*w ≤ -1 by omega]
      · right;nlinarith [show 1 ≤ b*w by omega]
    rcases alt with l|l <;> nlinarith
  have smaller : v^2 < (D:ℤ)^2 := by
    by_contra! bad
    nlinarith only [norm,large,mul_le_mul_of_nonneg_left bad (show (0:ℤ) ≤ m by omega)]
  refine ⟨u.natAbs,v.natAbs,?_,?_⟩
  · rw [← Int.natAbs_sq u,← Int.natAbs_sq v] at norm
    exact_mod_cast norm
  · rw [← Int.natAbs_sq v] at smaller
    have t' : v.natAbs^2<D^2 := by exact_mod_cast smaller
    exact lt_of_not_ge (fun d => (not_le_of_gt t') (Nat.pow_le_pow_left d 2))


theorem parity {m D u v : ℕ} (mres : m%8=2 ∨ m%8=4 ∨ m%8=6)
    (eq : u^2+m*v^2=1+m*D^2) : u%2=1 ∧ v%2=D%2 := by
  have hm (t : ℕ) : t^2%8=0 ∨ t^2%8=1 ∨ t^2%8=4 := by
    rw [Nat.pow_mod t]
    have h := Nat.mod_lt t (by decide : 0 < 8)
    interval_cases (t%8) <;> decide
  have par (t : ℕ) : t^2%8%2=t%2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8),Nat.pow_mod]
    have h := Nat.mod_lt t (by decide : 0 < 2)
    interval_cases (t%2) <;> decide
  have e := congrArg (· % 8) eq
  rw [Nat.add_mod,Nat.add_mod 1,Nat.mul_mod,Nat.mul_mod m (D^2)] at e
  rw [← par u,← par v,← par D]
  have := hm u
  have := hm v
  have := hm D
  rcases mres with r|r|r <;> rw [r] at e <;> omega

theorem splitting {x D u v : ℕ} (eq : u^2+2*x*v^2=1+2*x*D^2)
    (lt : v < D) (par : u%2=1 ∧ v%2=D%2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2 := by
  let y := (D-v)/2
  let z := (D+v)/2
  let t := u/2
  have h1 : D=y+z := by unfold y z;omega
  have h2 : z=y+v := by unfold y z;omega
  have h3 : u=2*t+1 := by unfold t;omega
  rw [h1,h2,h3] at eq
  have final : t*(t+1) = 2*(x*y*z) := by
    rw [h2];nlinarith only [eq]
  refine ⟨y,z,t,by omega,by omega,h1.symm,?_⟩
  rw [final,Nat.mul_div_cancel_left _ (by decide)]

theorem chain_split (h1 : H1) {h x D : ℕ} (hp : 0 < h) (eq : 2*x=h*(h+1))
    (odd : x%2=1) (dp : 0 < D)
    (d : Fin ((2*h+1)^3+1) → ℕ) (inc : StrictMono d)
    (div : ∀ i j, i < j → d i ∣ d j)
    (good : ∀ i, 1 < d i ∧ Squarefree (d i) ∧ (d i).Coprime (2*h+1).factorial ∧
      d i ∣ 1+2*x*D^2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2 := by
  rw [eq] at good
  obtain ⟨q,a,b,qp,qs,dv,bn,form,dir⟩ := h1 h D hp dp d inc div good
  obtain ⟨u,v,norm,vlt⟩ := turn (by nlinarith : 1 < h*(h+1)) qp qs dv bn form dir
  rw [← eq] at norm
  exact splitting norm vlt (parity (by omega) norm)

theorem main : H1 → H2 → OMA.R_oeis_a230596_R2.H1 := by
  intro h1 h2 n hn p1 p2
  by_contra absent
  apply absent
  apply h2 n hn p1 p2
  intro h x pr eq odd small K d inc div good
  have hpos : 0 < h := by have := pr.two_le;omega
  obtain ⟨y,z,t,hy,yz,sm,prod⟩ :=
    chain_split h1 hpos eq odd (by omega : 0 < n-x) d inc div good
  by_cases xsmall : x ≤ y
  · exact False.elim (absent ⟨x,y,z,2*h+1,t,by omega,xsmall,yz,by omega,prod,pr,
      by omega,by nlinarith only [eq]⟩)
  refine ⟨y,hy,by omega,by omega,2*t+1,?_⟩
  rw [show n-x-y=z by omega]
  have e : 2*(x*y*z)=t*(t+1) := by
    rw [prod];exact Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)
  nlinarith only [e]

end OMA.R_oeis_a230596_R2_H1_R2
