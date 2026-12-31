import OMAReductions.R_oeis_a391251_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A391251
-- Uses the signed block identities of @planet-poler-egion, using the
-- recurrences in @samyycX and the concatenation formulas of Dilcher
-- and Tomkins, Integers 18 (2018), Lemma 2.1.
/-!
# A three-sample arithmetic test for separated Stern squares

Let f(n) be the derivative of the Stern polynomial at 2. The two binary
recurrences for f involve only integer addition. Write E(n) for
f(n²) − 2 n f(n). Equality of the polynomials implies E(n) = 0.

For any q,r and any d with 2qr and r² below 2^d, E(2^(d+u) q + r)
is a quadratic in 2^u, even when q and r are not odd. In particular the
discriminant and the integer root test are available from three samples.
The arithmetic hypotheses below contain neither Stern polynomials nor a
search over gap lengths. They are sufficient conditions.
-/
namespace OMA.R_oeis_a391251_R1_H1_R1_H2_R1
open Polynomial OMA.S_oeis_a391251 OMA.R_oeis_a391251_R1_H1_R1

theorem value (n : ℕ) : (B n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · interval_cases n <;> simp [B]
    rcases Nat.even_or_odd n with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [show n=2*j by omega, bEven, eval_mul, eval_X, ih j (by omega)]
      push_cast
      rfl
    · rw [show n=2*j+1 by omega, bOdd, eval_add, ih j (by omega), ih (j+1) (by omega)]
      push_cast
      ring

theorem evenD (n : ℕ) :
    (derivative (B (2*n))).eval 2 = 2*(derivative (B n)).eval 2 + (n : ℤ) := by
  rw [bEven,derivative_mul,derivative_X,eval_add,eval_mul,eval_one,value,eval_mul,eval_X]
  ring

theorem oddD (n : ℕ) :
    (derivative (B (2*n+1))).eval 2 =
      (derivative (B n)).eval 2 + (derivative (B (n+1))).eval 2 := by
  rw [bOdd,map_add,eval_add]

theorem atTwo (n : ℕ) :
    ((X-1)^2 * (B (n^2) - B n ^ 2)).eval 2 = (0 : ℤ) ∧
    (derivative ((X-1)^2 * (B (n^2) - B n ^ 2))).eval 2 =
      (derivative (B (n^2))).eval 2 - 2*(n : ℤ)*(derivative (B n)).eval 2 := by
  rw [derivative_mul,map_sub,pow_two (B n),derivative_mul]
  simp only [eval_mul,eval_sub,eval_add,value,eval_pow,eval_X,eval_one,Nat.cast_pow]
  constructor <;> ring

theorem threeBlocks (d q r : ℕ) (hr : r ≤ 2^d)
    (h1 : r^2 ≤ 2^d) (h2 : 2*(q*r) < 2^d) :
    ∃ a b c : ℤ[X], ∀ u : ℕ,
      let n := 2^(d+u)*q+r
      (X-1)^2 * (B (n^2) - B n ^ 2) = X^u*(X^u*a+b)+c := by
  let w := 2*(q*r)
  let P := fun i j : ℕ => ((X-1)*B (2^d-j)+B j)*B i
  let Q := fun i j : ℕ => B j*(B i+(1-X)*B (i+1))
  let V := (X-1)*B (2^d-r^2)+B (r^2)
  let S := B (r^2)
  let U := P (q^2) w
  let T := Q (q^2) w
  let Y := P (q^2) (w+1)
  let Z := Q (q^2) (w+1)
  let G := P q r
  let H := Q q r
  refine ⟨V*U-G^2, 2*G*H-V*T-S*(U+(1-X)*Y), S*(T+(1-X)*Z)-H^2, ?_⟩
  intro u
  let t := 2^(d+u)*q^2+w
  let n := 2^(d+u)*q+r
  have hn : (X-1)*B n = X^u*G-H := by
    simpa only [n,G,P,H,Q,mul_assoc] using normPlus d u q r hr
  have hi : (X-1)*B t = X^u*U-T := by
    simpa only [t,U,P,T,Q,mul_assoc] using normPlus d u (q^2) w h2.le
  have hj : (X-1)*B (t+1) = X^u*Y-Z := by
    simpa only [t,Y,P,Z,Q,mul_assoc,add_assoc] using normPlus d u (q^2) (w+1) h2
  have hk : (X-1)*B (n^2) = X^u*V*B t-S*(B t+(1-X)*B (t+1)) := by
    rw [show n^2 = 2^(d+u)*t+r^2 by dsimp [n,t,w]; ring]
    exact normPlus d u t (r^2) h1
  change (X-1)^2 * (B (n^2) - B n ^ 2) = _
  calc
    _ = (X-1)*((X-1)*B (n^2))-((X-1)*B n)^2 := by ring
    _ = X^u*V*((X-1)*B t)-S*((X-1)*B t+(1-X)*((X-1)*B (t+1)))-(X^u*G-H)^2 := by
      rw [hk,hn]
      ring
    _ = _ := by rw [hi,hj]; ring

theorem differentiate (F : ℕ → ℤ[X]) (a b c : ℤ[X])
    (h : ∀ u : ℕ, F u = X^u*(X^u*a+b)+c)
    (hz : ∀ u, (F u).eval 2 = 0) :
    ∀ u, (derivative (F u)).eval 2 =
      (2:ℤ)^u*(2^u*(derivative a).eval 2 + (derivative b).eval 2) +
        (derivative c).eval 2 := by
  have z := hz 0
  have o := hz 1
  have t := hz 2
  simp only [h,eval_add,eval_mul,eval_pow,eval_X] at z o t
  have ha : a.eval 2 = 0 := by linarith
  have hb : b.eval 2 = 0 := by linarith
  intro u
  rw [h]
  simp only [map_add,derivative_mul,eval_add,eval_mul,eval_pow,eval_X,ha,hb]
  ring

theorem interpolate (E : ℕ → ℤ) (a b c : ℤ)
    (h : ∀ u, E u = 2^u*(2^u*a+b)+c) (u : ℕ) :
    let A := E 2 - 3*E 1 + 2*E 0
    let L := 15*E 1 - 12*E 0 - 3*E 2
    let C := 16*E 0 - 12*E 1 + 2*E 2
    6 * E u = A*(2^u)^2+L*2^u+C := by
  simp only [h]
  ring

theorem quadratic (d q r : ℕ) (hr : r ≤ 2^d) (h1 : r^2 ≤ 2^d) (h2 : 2*(q*r) < 2^d) :
    let f := fun n : ℕ => (derivative (B n)).eval 2
    let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
    ∀ u : ℕ, 6 * E u = (E 2 - 3*E 1 + 2*E 0)*(2^u)^2+
      (15*E 1 - 12*E 0 - 3*E 2)*2^u+(16*E 0 - 12*E 1 + 2*E 2) := by
  obtain ⟨a,b,c,h⟩ := threeBlocks d q r hr h1 h2
  let N := fun u : ℕ => 2^(d+u)*q+r
  let F := fun u : ℕ => (X-1)^2 * (B ((N u)^2) - B (N u) ^ 2)
  have e := differentiate F a b c h (fun u => (atTwo (N u)).1)
  exact interpolate _ _ _ _ (fun u => (atTwo (N u)).2.symm.trans (e u))

/-- In the linear case, the two coefficients fail the integer divisibility test. -/
def H1 : Prop :=
  ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 0 →
    (∀ n : ℕ, f (2*n) = 2*f n + (n:ℤ)) →
    (∀ n : ℕ, f (2*n+1) = f n + f (n+1)) →
    ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
      let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
      let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
      let A := E 2 - 3*E 1 + 2*E 0
      let L := 15*E 1 - 12*E 0 - 3*E 2
      let C := 16*E 0 - 12*E 1 + 2*E 2
      A = 0 → ¬ L ∣ C

/-- In the quadratic case a signed square root does not give an integral quotient. -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 0 →
    (∀ n : ℕ, f (2*n) = 2*f n + (n:ℤ)) →
    (∀ n : ℕ, f (2*n+1) = f n + f (n+1)) →
    ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
      let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
      let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
      let A := E 2 - 3*E 1 + 2*E 0
      let L := 15*E 1 - 12*E 0 - 3*E 2
      let C := 16*E 0 - 12*E 1 + 2*E 2
      A ≠ 0 → ∀ s : ℤ, s^2 = L^2 - 4*A*C → ¬ (2*A) ∣ s-L

lemma noRoot (a b c t : ℤ) (hl : a = 0 → ¬ b ∣ c)
    (hq : a ≠ 0 → ∀ s : ℤ, s^2 = b^2-4*a*c → ¬ (2*a) ∣ s-b)
    (he : a*t^2+b*t+c=0) : False := by
  by_cases ha : a=0
  · rw [ha] at he
    exact hl ha ⟨-t,by linarith⟩
  · exact hq ha (2*a*t+b) (by linear_combination 4*a*he) ⟨t,by ring⟩

/-- Uniform exclusion for every length of the zero block. -/
theorem exclude (hl : H1) (hs : H2) (q r : ℕ) (hq : Odd q) (hr : Odd r)
    (hf : ¬ (q=1 ∧ r=1)) (u : ℕ) :
    let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
    let n := 2^(d+u)*q+r
    B (n^2) ≠ B n ^ 2 := by
  let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
  let n := 2^(d+u)*q+r
  let f := fun j : ℕ => (derivative (B j)).eval 2
  let E := fun v : ℕ => let k := 2^(d+v)*q+r; f (k^2) - 2*(k:ℤ)*f k
  have f0 : f 0 = 0 := by simp [f,B]
  have f1 : f 1 = 0 := by simp [f,B]
  have hd : max (r^2) (2*(q*r)) < 2^d := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hd
  have hx := quadratic d q r (by nlinarith) h1.le h2 u
  change B (n^2) ≠ B n ^ 2
  intro he
  have he' : B (n^2) = B n ^ 2 := he
  have hz : E u = 0 := by
    change (derivative (B (n^2))).eval 2 - 2*(n:ℤ)*(derivative (B n)).eval 2 = 0
    rw [← (atTwo n).2,he',sub_self,mul_zero,map_zero,eval_zero]
  apply noRoot _ _ _ (2^u) (hl f f0 f1 evenD oddD q r hq hr hf)
    (hs f f0 f1 evenD oddD q r hq hr hf)
  exact hx.symm.trans (by change 6 * E u = 0; rw [hz,mul_zero])

theorem main : H1 → H2 → OMA.R_oeis_a391251_R1_H1_R1.H2 := by
  intro hl hs q r hq hr hf
  exact exclude hl hs q r hq hr hf _

end OMA.R_oeis_a391251_R1_H1_R1_H2_R1
