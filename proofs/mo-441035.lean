import OMAStatements.S_mo_441035
-- Source: https://mathoverflow.net/questions/441035
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/628b736e18ed155093d390c058b2fd80676ef949/proofs/mo-441035.lean
-- With a single parent in generation 0, gen p b n uses generation n+1.

open OMA.S_mo_441035

section
variable {s : ℕ} (p : Fin s → ℝ) (hp : ∑ k, p k = 1)

private def lin (w : Fin s → ℝ) (z : Counts s) := ∑ k, w k * z k
private theorem shift (w : Fin s → ℝ) (z : Counts s) (k : Fin s) : lin w (z + Pi.single k 1) = lin w z + w k := by
  classical
  simp [lin, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite]

private def avg (u : Fin s → ℝ) := ∑ k, p k * u k

include hp in
private theorem calcDraw (u v : Fin s → ℝ) (t : ℕ) (a b : ℝ) :
    draw p t (fun z => (a + lin u z) * (b + lin v z)) =
      a*b + t*(a*avg p v + b*avg p u + avg p (u*v)) +
      (t:ℝ)*(t-1)*avg p u*avg p v := by
  induction t generalizing a b with
  | zero => simp [draw,lin]
  | succ t ih =>
    simp only [draw,shift]
    simp_rw [show ∀ x y z : ℝ, x+(y+z)=(x+z)+y by intros; ring, ih]
    push_cast
    let C := a*b + t*(a*avg p v + b*avg p u + avg p (u*v)) + (t:ℝ)*(t-1)*avg p u*avg p v
    trans ∑ k, (p k*C + (p k*u k)*(b+t*avg p v) + (p k*v k)*(a+t*avg p u) + p k*(u k*v k))
    · apply Finset.sum_congr rfl; intro k _; dsimp only [C]; ring
    · simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
      dsimp only [C,avg,Pi.mul_apply]
      ring

private theorem dl (t : ℕ) (a b : ℝ) (f g : Counts s → ℝ) : draw p t (fun z => a*f z+b*g z) = a*draw p t f+b*draw p t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [draw, ih, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring

private def wt (k : Fin s) : ℝ := k.val+1
private theorem lb (z : Counts s) : (births z:ℝ) = lin wt z := by simp [births,lin,wt]

include hp

-- Quadratic and linear statistics together are closed under one transition.
private theorem step (u v w : Fin s → ℝ) (a c : ℝ) (t : ℕ) :
    draw p t (fun z => a*(lin u z * lin v z) + c*lin w z) =
      (a*avg p u*avg p v)*((t:ℝ)*t) +
      (a*avg p (u*v) + c*avg p w - a*avg p u*avg p v)*t := by
  have h := calcDraw p hp u v t 0 0
  simp only [zero_add,zero_mul] at h
  have hw : draw p t (lin w) = t * avg p w := by
    change draw p t (fun z => ∑ k, w k * z k) = _
    simpa [lin,avg] using calcDraw p hp w 0 t 0 1
  rw [dl,h,hw]
  ring

private theorem moment (u v w : Fin s → ℝ) (a c : ℝ) (b n : ℕ) :
    gen p b n (fun z => a*(lin u z * lin v z) + c*lin w z) =
      F (mu p) (fac p) b n * (a*avg p u*avg p v) +
      (b*(mu p)^n)*(a*avg p (u*v) + c*avg p w) := by
  induction n generalizing u v w a c with
  | zero => rw [gen,step p hp,F]; ring
  | succ n ih =>
    have hm : avg p wt = mu p := rfl
    have hw : avg p (wt * wt) = fac p + mu p := by
      unfold avg fac mu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Pi.mul_apply, wt]
      ring
    simp only [gen,step p hp,lb,ih,hw,hm,F,pow_succ]
    ring
end

theorem OMA.solution : type_of% @OMA.S_mo_441035.main := by
  intro s p _ hp r i j n
  have h := moment p hp (Pi.single i 1) (Pi.single j 1) 0 1 0 (r.val+1) n
  simp [lin, avg, Pi.single_apply, ite_mul, mul_ite] at h
  by_cases e : i=j
  · subst j
    simpa [mul_comm,mul_left_comm,mul_assoc] using h
  · have ej : ¬j=i := Ne.symm e
    simpa [e,ej,mul_comm,mul_left_comm,mul_assoc] using h
