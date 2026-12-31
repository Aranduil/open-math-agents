import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Drift and the common factor of the return matrix

Reduction oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H2.R2
of step oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H2.

Credit: @er3s56. The parent reduction is by @LiamQuatrevaux.

Both resulting tests take only the coefficient word. Write D for its
product and ε for (-1)^P. Multiplying the matrices with rows (0,g) and
(1,1) gives the scaled homogeneous return with rows (A,B) and (C,E).
The scaled affine offset (I,J) is obtained in the same pass.

First lift z to integer offsets x by Bézout. Integrality propagates since
each g is coprime to the adjacent slope. The endpoints differ by k times
the initial primitive slope pair (a,b). At an even letter both slopes
are odd and the two offsets have the same parity. Propagating this
information backwards twice proves k even.

The return matrix has rows (D-pb,pa) and (qb,D-qa) with p,q positive.
Its determinant gives qa+pb = D-ε. We recover p and then a,b,q by gcd
and exact division. The two endpoint equations give

    Dka - I = p z₀,      J - Dkb = q z₀.

In particular N = qI+pJ = (D-ε)Dk is positive and divisible by
2D(D-ε). The two normalized offsets strictly straddle k. The scaled
determinants of all prefixes are also computable from the word.

H1 asks whether this even-drift divisibility forces d = gcd(p,q) > 1.
H2 is the remaining congruence obstruction modulo d. The second obstruction is needed even for a word of least period 18.
For example, take (a,b) = (11,15) and the letters

    2,2,9,17,2,3,1,2,1,1,12,2,1,1,2,4,1,1.

Then D = 1410048, p = 68291, q = 35062, I = 246413224, J = 339312688.
The rational determinant has initial value 1208/47 and the drift is 16.
The two residues modulo d = 47 are 9 and 37.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H2_R2

/-- The current determinant equation forces the next affine division to be exact. -/
private lemma liftStep {a b c m : ℕ} {x y w v : ℤ}
    (hab : a.Coprime b) (hm : 0 < m) (hc : m*c = a+b)
    (hw : w = a*y - b*x) (hv : w + (m : ℤ)*v = (m : ℤ)^2*b) :
    let t := ((m : ℤ)^2 + x + y) / m
    (m : ℤ)*t = (m : ℤ)^2 + x + y ∧ v = (b : ℤ)*t - c*y := by
  intro t
  have hmb : m.Coprime b := Nat.Coprime.of_dvd_left
    (show m ∣ a+b from ⟨c, hc.symm⟩) (Nat.coprime_add_self_left.mpr hab)
  have hc' : (m : ℤ)*c = a+b := by exact_mod_cast hc
  have h : (b : ℤ)*((m : ℤ)^2 + x + y) = m*(v + c*y) := by
    linear_combination -hv + hw - y*hc'
  have hd : (m : ℤ) ∣ (m : ℤ)^2 + x + y :=
    hmb.isCoprime.dvd_of_dvd_mul_left ⟨_, h⟩
  have ht : (m : ℤ)*t = (m : ℤ)^2 + x + y := Int.mul_ediv_cancel' hd
  refine ⟨ht, mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) ?_⟩
  linear_combination -h - b*ht

private lemma liftWord (P : ℕ) (hp : 0 < P) (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (step : ∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ) * z (i+1) = (g i : ℤ)^2 * u (i+1)) :
    ∃ x : ℕ → ℤ,
      (∀ i ≤ P, z i = (u i : ℤ)*x (i+1) - u (i+1)*x i) ∧
      (∀ i < P, (g i : ℤ)*x (i+2) = (g i : ℤ)^2 + x i + x (i+1)) := by
  obtain ⟨r,s,hrs⟩ := (step 0 hp).2.1.isCoprime
  let p : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (-s * z 0, r * z 0)
    (fun i v => (v.2, ((g i : ℤ)^2 + v.1 + v.2) / g i))
  let x (i : ℕ) := (p i).1
  have form (i : ℕ) : x (i+2) = ((g i : ℤ)^2 + x i + x (i+1)) / g i := by
    rfl
  have det (i : ℕ) (hi : i ≤ P) :
      z i = (u i : ℤ)*x (i+1) - u (i+1)*x i := by
    induction i with
    | zero =>
      change z 0 = u 0 * (r*z 0) - u 1 * (-s*z 0)
      linear_combination -(z 0) * hrs
    | succ i ih =>
      obtain ⟨hm, hc, he, _, hv⟩ := step i hi
      exact (liftStep hc hm he (ih (by omega)) hv).2
  refine ⟨x, det, ?_⟩
  intro i hi
  obtain ⟨hm, hc, he, _, hv⟩ := step i hi
  rw [form i]
  exact (liftStep hc hm he (det _ (by omega)) hv).1

private lemma translate {a b : ℕ} {x y r s : ℤ}
    (ha : 0 < a) (h : a.Coprime b)
    (he : (a : ℤ)*s - b*r = a*y - b*x) :
    ∃ k : ℤ, r = x + k*a ∧ s = y + k*b := by
  have hd : (a : ℤ) ∣ (b : ℤ)*(r-x) := ⟨s-y, by linear_combination -he⟩
  obtain ⟨k,hk⟩ := h.isCoprime.dvd_of_dvd_mul_left hd
  refine ⟨k, by linear_combination hk, mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) ?_⟩
  linear_combination he + b*hk

private lemma evenLetter (P : ℕ) (u g : ℕ → ℕ) (hp : 4 ≤ P)
    (cop : (u 0).Coprime (u 1))
    (recU : ∀ i < P, g i * u (i+2) = u i + u (i+1))
    (par : ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) :
    ∃ i < P, 2 ∣ g i := by
  by_contra! hn
  have no (i : ℕ) (hi : i < P) := mt (par i hi).mpr (hn i hi)
  have h := no 0 (by omega)
  have h' := no 1 (by omega)
  have h'' := no 2 (by omega)
  change ¬(u 0 % 2 = 1 ∧ u 1 % 2 = 1) at h
  change ¬(u 1 % 2 = 1 ∧ u 2 % 2 = 1) at h'
  have pos : u 0 % 2 = 1 ∨ u 1 % 2 = 1 := by
    by_contra! hh
    have hd : 2 ∣ (u 0).gcd (u 1) := Nat.dvd_gcd (by omega) (by omega)
    rw [cop.gcd_eq_one] at hd
    omega
  have first : u 2 % 2 = 1 := by
    have e := congrArg (fun n : ℕ => n % 2) (recU 0 (by omega))
    change g 0 * u 2 % 2 = (u 0 + u 1) % 2 at e
    rw [Nat.mul_mod, show g 0 % 2 = 1 by have := hn 0 (by omega); omega, one_mul, Nat.mod_mod] at e
    omega
  have second : u 3 % 2 = 1 := by
    have e := congrArg (fun n : ℕ => n % 2) (recU 1 (by omega))
    change g 1 * u 3 % 2 = (u 1 + u 2) % 2 at e
    rw [Nat.mul_mod, show g 1 % 2 = 1 by have := hn 1 (by omega); omega, one_mul, Nat.mod_mod] at e
    omega
  exact h'' ⟨first, second⟩

/-- Propagate evenness of x-1-du backwards without dividing modulo two. -/
private lemma backEven (P : ℕ) (u g : ℕ → ℕ) (x : ℕ → ℤ)
    (recU : ∀ i < P, g i * u (i+2) = u i + u (i+1))
    (recX : ∀ i < P, (g i : ℤ)*x (i+2) = (g i : ℤ)^2 + x i + x (i+1))
    (d : ℤ) (t : ℕ) (ht : t ≤ P)
    (h₀ : 2 ∣ x t - 1 - d*u t)
    (h₁ : 2 ∣ x (t+1) - 1 - d*u (t+1)) :
    ∀ i ≤ t, 2 ∣ x i - 1 - d*u i := by
  induction t with
  | zero =>
    intro i hi
    exact (Nat.eq_zero_of_le_zero hi).symm ▸ h₀
  | succ t ih =>
    intro i hi
    by_cases he : i = t+1
    · exact he.symm ▸ h₀
    refine ih (by omega) ?_ h₀ i (by omega)
    have hs : (g t : ℤ)*u (t+2) = u t + u (t+1) := by exact_mod_cast recU t ht
    have hp : 2 ∣ (g t : ℤ)^2 - (g t : ℤ) := by
      rw [pow_two, ← mul_sub_one]
      rcases show 2 ∣ (g t : ℤ) ∨ 2 ∣ (g t : ℤ)-1 by omega with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    obtain ⟨j,hj⟩ := hp
    obtain ⟨a,ha⟩ := h₀
    obtain ⟨b,hb⟩ := h₁
    refine ⟨g t*b-a-j-1, ?_⟩
    linear_combination -(recX t ht) + d*hs + (g t : ℤ)*hb - ha - hj

private lemma evenDrift (P : ℕ) (u g : ℕ → ℕ) (x : ℕ → ℤ)
    (recU : ∀ i < P, g i * u (i+2) = u i + u (i+1))
    (recX : ∀ i < P, (g i : ℤ)*x (i+2) = (g i : ℤ)^2 + x i + x (i+1))
    (par : ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (ev : ∃ i < P, 2 ∣ g i)
    (wu : u P = u 0) (wv : u (P+1) = u 1)
    (k : ℤ) (wk : x P = x 0 + k*u 0) (wl : x (P+1) = x 1 + k*u 1) :
    2 ∣ k := by
  obtain ⟨i,hi,hg⟩ := ev
  obtain ⟨ho,ho'⟩ := (par _ hi).mp hg
  have hs : 2 ∣ x i + x (i+1) := by
    have hd : (2 : ℤ) ∣ g i := by exact_mod_cast hg
    have h := recX i hi
    have h₁ := dvd_mul_of_dvd_left hd (x (i+2))
    have h₂ := dvd_mul_of_dvd_left hd (g i : ℤ)
    rw [← pow_two] at h₂
    omega
  let d := x i - 1
  have hodd (j : ℕ) (hj : u j % 2 = 1) : 2 ∣ d*u j - d := by
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right (by omega) _
  have ha := hodd i ho
  have hb := hodd (i+1) ho'
  have ht : 2 ∣ x i - 1 - d * u i := by dsimp [d] at *; omega
  have shift : 2 ∣ x (i+1) - 1 - d*u (i+1) := by dsimp [d] at *; omega
  have bd := backEven P u g x recU recX d i (by omega) ht shift
  have h₀ := bd 0 (by omega)
  have h₁ : 2 ∣ x 1 - 1 - d*u 1 := by
    by_cases hi0 : i = 0
    · subst i; exact shift
    · exact bd _ (by omega)
  have h₂ : 2 ∣ x P - 1 - (d+k)*u P := by
    rw [wk, wu, add_mul]
    omega
  have h₃ : 2 ∣ x (P+1) - 1 - (d+k)*u (P+1) := by
    rw [wl, wv, add_mul]
    omega
  have h₄ := backEven P u g x recU recX (d+k) P le_rfl h₂ h₃ i (by omega)
  rw [add_mul] at h₄
  have h₅ : 2 ∣ k*u i - k := by
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right (by omega) _
  omega

/-- A single scaled formula transports slopes (t = 0) and offsets (t = 1). -/
private lemma transport (P : ℕ) (g : ℕ → ℕ) (D : ℕ → ℤ) (L R W : ℕ → ℤ × ℤ)
    (base : D 0 = 1 ∧ L 0 = (1,0) ∧ R 0 = (0,1) ∧ W 0 = (0,0))
    (move : ∀ i, D (i+1) = D i*g i ∧
      L (i+1) = ((g i : ℤ)*(L i).2, (L i).1+(L i).2) ∧
      R (i+1) = ((g i : ℤ)*(R i).2, (R i).1+(R i).2) ∧
      W (i+1) = ((g i : ℤ)*(W i).2, (W i).1+(W i).2+D i*(g i : ℤ)^2))
    (x : ℕ → ℤ) (t : ℤ)
    (hx : ∀ i < P, (g i : ℤ)*x (i+2) = x i + x (i+1) + t*(g i : ℤ)^2) :
    ∀ i ≤ P,
      D i * x i = (L i).1*x 0 + (R i).1*x 1 + t*(W i).1 ∧
      D i * x (i+1) = (L i).2*x 0 + (R i).2*x 1 + t*(W i).2 := by
  intro i hi
  induction i with
  | zero => simp [base.1, base.2.1, base.2.2.1, base.2.2.2]
  | succ i ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    obtain ⟨hd, hl, hr, hw⟩ := move i
    rw [hd, hl, hr, hw]
    constructor
    · dsimp only
      linear_combination (g i : ℤ)*hb
    · dsimp only
      change D i * g i * x (i+2) = _
      linear_combination ha + hb + D i * hx i hi

private lemma orientation (g : ℕ → ℕ) (D : ℕ → ℤ) (L R W : ℕ → ℤ × ℤ)
    (base : D 0 = 1 ∧ L 0 = (1,0) ∧ R 0 = (0,1) ∧ W 0 = (0,0))
    (move : ∀ i, D (i+1) = D i*g i ∧
      L (i+1) = ((g i : ℤ)*(L i).2, (L i).1+(L i).2) ∧
      R (i+1) = ((g i : ℤ)*(R i).2, (R i).1+(R i).2) ∧
      W (i+1) = ((g i : ℤ)*(W i).2, (W i).1+(W i).2+D i*(g i : ℤ)^2)) (n : ℕ) :
    (L n).1*(R n).2 - (L n).2*(R n).1 = (-1 : ℤ)^n * D n := by
  induction n with
  | zero => simp [base.1, base.2.1, base.2.2.1]
  | succ i ih =>
    obtain ⟨hd, hl, hr, _⟩ := move i
    rw [hd, hl, hr, pow_succ]
    dsimp only
    linear_combination -(g i : ℤ)*ih

private lemma entries (P : ℕ) (g : ℕ → ℕ) (D : ℕ → ℤ) (L R W : ℕ → ℤ × ℤ)
    (base : D 0 = 1 ∧ L 0 = (1,0) ∧ R 0 = (0,1) ∧ W 0 = (0,0))
    (move : ∀ i, D (i+1) = D i*g i ∧
      L (i+1) = ((g i : ℤ)*(L i).2, (L i).1+(L i).2) ∧
      R (i+1) = ((g i : ℤ)*(R i).2, (R i).1+(R i).2) ∧
      W (i+1) = ((g i : ℤ)*(W i).2, (W i).1+(W i).2+D i*(g i : ℤ)^2)) (positive : ∀ i < P, 0 < g i) :
    ∀ n ≤ P, 0 < D n ∧ 0 < (L n).1 + (L n).2 ∧ 0 ≤ (L n).1 ∧
      0 < (R n).2 ∧ 0 ≤ (R n).1 ∧ 0 ≤ (W n).1 ∧ 0 ≤ (W n).2 ∧
      (0 < n → 0 < (L n).2 ∧ 0 < (R n).1 ∧ 0 < (W n).2) := by
  intro n hn
  induction n with
  | zero => simp [base.1,base.2.1,base.2.2.1,base.2.2.2]
  | succ i ih =>
    obtain ⟨hd,hl,hr,hw⟩ := move i
    obtain ⟨hD, hL, hL', hR, hR', hW, hW', hp⟩ := ih (by omega)
    have hl₂ : 0 ≤ (L i).2 := by
      by_cases hi : i = 0
      · rw [hi, base.2.1]
      · exact (hp (by omega)).1.le
    have pos : 0 < (g i : ℤ) := by exact_mod_cast positive i hn
    rw [hd, hl, hr, hw]
    dsimp only
    have pl := mul_nonneg pos.le hl₂
    have pr := mul_pos pos hR
    have pw := mul_nonneg pos.le hW'
    have pw' : 0 < D i * (g i : ℤ)^2 := by positivity
    exact ⟨mul_pos hD pos, by omega, pl, by omega, pr.le, pw,
      by omega, fun _ => ⟨hL, pr, by omega⟩⟩

/-- The primitive right eigenvector gives an integral factor in each row. -/
private lemma rowFactors {a b A B C E D ε : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : IsCoprime a b)
    (hd : 0 < D) (hB : 0 < B) (hC : 0 < C)
    (h₀ : D*a = A*a + B*b) (h₁ : D*b = C*a + E*b)
    (det : A*E - C*B = ε*D) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧
      A = D-p*b ∧ B = a*p ∧ C = b*q ∧ E = D-q*a ∧ q*a + p*b = D-ε := by
  obtain ⟨p,hp⟩ := hc.dvd_of_dvd_mul_right
    (show a ∣ B*b from ⟨D-A, by linear_combination -h₀⟩)
  obtain ⟨q,hq⟩ := hc.symm.dvd_of_dvd_mul_right
    (show b ∣ C*a from ⟨D-E, by linear_combination -h₁⟩)
  rw [hp] at h₀ hB
  rw [hq] at h₁ hC
  have hu : 0 < p := pos_of_mul_pos_right hB ha.le
  have hv : 0 < q := pos_of_mul_pos_right hC hb.le
  have hx : A = D-p*b := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination -h₀
  have hy : E = D-q*a := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination -h₁
  refine ⟨p,q,hu,hv,hx,hp,hq,hy,?_⟩
  rw [hx, hp, hq, hy] at det
  apply mul_left_cancel₀ hd.ne'
  linear_combination -det

/-- The local endpoint equations give a strict interval for the positive drift. -/
private lemma driftFilter {a b p q D I J x y z k : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < D)
    (hi : 0 ≤ I) (hj : 0 < J)
    (h₀ : D*(x+k*a) = (D-p*b)*x + a*p*y + I)
    (h₁ : D*(y+k*b) = b*q*x + (D-q*a)*y + J)
    (hz : z = a*y-b*x) (hn : z ≠ 0) :
    0 < k ∧ D*k*a = I+p*z ∧ D*k*b = J-q*z ∧
      q*I + p*J = (q*a+p*b)*D*k ∧
      ((I < D*k*a ∧ D*k*b < J) ∨ (D*k*a < I ∧ J < D*k*b)) := by
  have hI : D*k*a = I+p*z := by linear_combination h₀ - p*hz
  have hJ : D*k*b = J-q*z := by linear_combination h₁ + q*hz
  have total : q*I + p*J = (q*a+p*b)*D*k := by
    linear_combination -q*hI - p*hJ
  have pos : 0 < (q*a+p*b)*D*k := by rw [← total]; positivity
  refine ⟨pos_of_mul_pos_right pos (by positivity), hI, hJ, total, ?_⟩
  rcases lt_or_gt_of_ne hn with h | h
  · have h₁' := mul_neg_of_pos_of_neg hp h
    have h₂' := mul_neg_of_pos_of_neg hq h
    exact Or.inr ⟨by omega, by omega⟩
  · have h₁' := mul_pos hp h
    have h₂' := mul_pos hq h
    exact Or.inl ⟨by omega, by omega⟩

/-- The scaled determinant at each prefix is a signed start plus an affine wedge. -/
private lemma prefixDet (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (step : ∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1))
    (D : ℕ → ℤ) (L R W : ℕ → ℤ × ℤ)
    (base : D 0 = 1 ∧ L 0 = (1,0) ∧ R 0 = (0,1) ∧ W 0 = (0,0))
    (move : ∀ i, D (i+1) = D i*g i ∧
      L (i+1) = ((g i : ℤ)*(L i).2, (L i).1+(L i).2) ∧
      R (i+1) = ((g i : ℤ)*(R i).2, (R i).1+(R i).2) ∧
      W (i+1) = ((g i : ℤ)*(W i).2, (W i).1+(W i).2+D i*(g i : ℤ)^2)) :
    ∀ i ≤ P, D i*z i = (-1 : ℤ)^i * z 0 +
      ((u i : ℤ)*(W i).2 - (u (i+1) : ℤ)*(W i).1) := by
  intro i hi
  induction i with
  | zero => simp [base.1, base.2.2.2]
  | succ i ih =>
    obtain ⟨_, _, hu, _, hz⟩ := step i hi
    have hc : (g i : ℤ)*u (i+2) = u i + u (i+1) := by exact_mod_cast hu
    obtain ⟨hd, _, _, hw⟩ := move i
    rw [hd, hw, pow_succ]
    dsimp only
    change D i * g i * z (i+1) = (-1 : ℤ)^i * -1 * z 0 +
      ((u (i+1) : ℤ)*((W i).1+(W i).2+D i*(g i : ℤ)^2) - u (i+2)*(g i*(W i).2))
    linear_combination D i*hz - ih (by omega) + (W i).2*hc

private lemma recoverRows {a b p q A B C D : ℤ}
    (hp : 0 < p) (hb : 0 < b) (hc : IsCoprime a b)
    (hA : A = D-p*b) (hB : B = a*p) (hC : C = b*q) :
    (Int.gcd B (D-A) : ℤ) = p ∧ B/p = a ∧ (D-A)/p = b ∧ C/b = q := by
  have ht : D-A = b*p := by rw [hA]; ring
  rw [hB, ht, hC, Int.gcd_mul_right, Int.isCoprime_iff_gcd_eq_one.mp hc, one_mul,
    Int.natAbs_of_nonneg hp.le, Int.mul_ediv_cancel _ hp.ne',
    Int.mul_ediv_cancel _ hp.ne', Int.mul_ediv_cancel_left _ hb.ne']
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Reduce the endpoint equations modulo the common row factor. -/
private lemma residues {a b p q D ε I J z k : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hd : 0 < D)
    (hF : q*a + p*b = D-ε)
    (even : 2 ∣ k) (hk : 0 < k)
    (hi : D*k*a = I+p*z) (hj : D*k*b = J-q*z)
    (sum : q*I + p*J = (q*a+p*b)*D*k)
    (belt : (I < D*k*a ∧ D*k*b < J) ∨ (D*k*a < I ∧ J < D*k*b)) :
    let F := D - ε
    let N := q*I + p*J
    let d : ℤ := Int.gcd p q
    2 * D * F ∣ N ∧
      (let k := N / (D * F)
       0 < k ∧ ((I < D*k*a ∧ D*k*b < J) ∨ (D*k*a < I ∧ J < D*k*b)) ∧
       d ∣ ε*k*a-I ∧ d ∣ J-ε*k*b) := by
  intro F N d
  have hf : 0 < D-ε := by rw [← hF]; positivity
  have ht : N = D*F*k := by unfold N F; rw [sum, hF]; ring
  have hk' : N / (D*F) = k :=
    Int.ediv_eq_of_eq_mul_right (mul_pos hd hf).ne' ht
  have hf' : d ∣ D-ε := by
    rw [← hF]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_right p q) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left p q) _)
  have h₀ : d ∣ ε*k*a-I := by
    rw [show ε*k*a-I = p*z-(D-ε)*(k*a) by linear_combination hi]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p q) _)
      (dvd_mul_of_dvd_left hf' _)
  have h₁ : d ∣ J-ε*k*b := by
    rw [show J-ε*k*b = q*z+(D-ε)*(k*b) by linear_combination -hj]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_right p q) _)
      (dvd_mul_of_dvd_left hf' _)
  refine ⟨?_, ?_⟩
  · obtain ⟨n, he⟩ := even
    exact ⟨n, by rw [ht, he]; ring⟩
  · dsimp only
    rw [hk']
    exact ⟨hk, belt, h₀, h₁⟩

set_option maxHeartbeats 850000 in
private lemma wordTests (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (hp : 4 ≤ P) (pos : ∀ i ≤ P+1, 0 < u i)
    (h₀ : u P = u 0) (h₁ : u (P+1) = u 1) (hz : z P = z 0)
    (step : ∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1))
    (par : ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (D : ℕ → ℤ) (L R W : ℕ → ℤ × ℤ)
    (base : D 0 = 1 ∧ L 0 = (1,0) ∧ R 0 = (0,1) ∧ W 0 = (0,0))
    (move : ∀ i, D (i+1) = D i*g i ∧
      L (i+1) = ((g i : ℤ)*(L i).2, (L i).1+(L i).2) ∧
      R (i+1) = ((g i : ℤ)*(R i).2, (R i).1+(R i).2) ∧
      W (i+1) = ((g i : ℤ)*(W i).2, (W i).1+(W i).2+D i*(g i : ℤ)^2)) :
    let A := (L P).1
    let B := (R P).1
    let C := (L P).2
    let E := (R P).2
    let I := (W P).1
    let J := (W P).2
    let ε := (-1 : ℤ)^P
    let F := D P - ε
    let p : ℤ := Int.gcd B (D P - A)
    let a := B / p
    let b := (D P - A) / p
    let q := C / b
    let N := q*I + p*J
    let d : ℤ := Int.gcd p q
    (0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b ∧ C = b*q ∧ E = D P - q*a ∧
      q*a + p*b = F ∧
      (∀ i < P,
        let X := (L i).1*a + (R i).1*b
        let Y := (L i).2*a + (R i).2*b
        D i ∣ X ∧ D i ∣ Y ∧
        let r := X / D i
        let s := Y / D i
        0 < r ∧ 0 < s ∧ IsCoprime r s ∧
        (2 ∣ g i ↔ (r % 2 = 1 ∧ s % 2 = 1)) ∧
        (-1 : ℤ)^i*(a*J-b*I) + F*(r*(W i).2-s*(W i).1) ≠ 0)) ∧
    2 * D P * F ∣ N ∧
      (let k := N / (D P * F)
       0 < k ∧ ((I < D P*k*a ∧ D P*k*b < J) ∨ (D P*k*a < I ∧ J < D P*k*b)) ∧
       d ∣ ε*k*a-I ∧ d ∣ J-ε*k*b) := by
  have hP : 0 < P := by omega
  have cop := (step 0 hP).2.1
  have pg (i : ℕ) (hi : i < P) := (step i hi).1
  have hu (i : ℕ) (hi : i < P) := (step i hi).2.2.1
  have pa : 0 < (u 0 : ℤ) := by exact_mod_cast pos 0 (by omega)
  have pb : 0 < (u 1 : ℤ) := by exact_mod_cast pos 1 (by omega)
  have tm := transport P g D L R W base move (fun j => (u j : ℤ)) 0 (by
    intro j hj
    rw [zero_mul, add_zero]
    exact_mod_cast hu j hj)
  simp only [zero_mul, add_zero] at tm
  obtain ⟨ha, hb⟩ := tm P le_rfl
  rw [h₀] at ha
  rw [h₁] at hb
  have entry := entries P g D L R W base move pg
  obtain ⟨pd, _, _, _, _, pi, _, hh⟩ := entry P le_rfl
  obtain ⟨pc, pr, pj⟩ := hh hP
  obtain ⟨m,n,pm,pn,hA,hB,hC,hE,hF⟩ :=
    rowFactors pa pb cop.isCoprime pd pr pc ha hb (orientation g D L R W base move P)
  obtain ⟨hm,ha',hb',hn⟩ := recoverRows pm pb cop.isCoprime hA hB hC
  obtain ⟨x, det, recX⟩ := liftWord P hP u g z step
  have hdet := det P le_rfl
  rw [h₀, h₁, hz, det 0 (by omega)] at hdet
  obtain ⟨k, hk, hk'⟩ := translate (pos _ (by omega)) cop hdet.symm
  have ev := evenLetter P u g hp cop hu par
  have even := evenDrift P u g x hu recX par ev h₀ h₁ k hk hk'
  obtain ⟨tx, ty⟩ := transport P g D L R W base move x 1 (by
    intro i hi
    rw [recX i hi]
    ring) P le_rfl
  rw [hk, hA, hB, one_mul] at tx
  rw [hk', hC, hE, one_mul] at ty
  obtain ⟨pk,hi,hj,hs,belt⟩ := driftFilter pa pb pm pn pd pi pj tx ty
    (det 0 (by omega)) (step 0 hP).2.2.2.1
  have cross : (u 0 : ℤ)*(W P).2 - (u 1 : ℤ)*(W P).1 =
      (D P-(-1 : ℤ)^P)*z 0 := by
    have h := prefixDet P u g z step D L R W base move P le_rfl
    rw [h₀,h₁,hz] at h
    linear_combination -h
  simp only [hm, ha', hb', hn]
  refine ⟨⟨pm, pn, pa, pb, hC, hE, hF, ?_⟩, residues pa pb pm pn pd hF even pk hi hj hs belt⟩
  intro i hip
  obtain ⟨x₁, x₂⟩ := tm i hip.le
  have dpi := (entry i hip.le).1
  have fir := Int.ediv_eq_of_eq_mul_right dpi.ne' x₁.symm
  have sec := Int.ediv_eq_of_eq_mul_right dpi.ne' x₂.symm
  refine ⟨⟨_, x₁.symm⟩, ⟨_, x₂.symm⟩, ?_⟩
  rw [fir, sec]
  obtain ⟨_, cc, _, nz, _⟩ := step i hip
  refine ⟨by exact_mod_cast pos i (by omega),
    by exact_mod_cast pos (i+1) (by omega), cc.isCoprime, ?_, ?_⟩
  · rw [par i hip]
    omega
  · have h := prefixDet P u g z step D L R W base move i hip.le
    have hf : 0 < D P - (-1 : ℤ)^P := by rw [← hF]; positivity
    rw [cross]
    convert mul_ne_zero hf.ne' (mul_ne_zero dpi.ne' nz) using 1
    linear_combination -(D P - (-1 : ℤ)^P)*h

/-- An even integral drift must leave a nontrivial common factor. -/
def H1 : Prop := ∀ (P : ℕ) (g : ℕ → ℕ), 4 ≤ P →
    (∀ i < P, 0 < g i) → (∃ i < P, g i = 1) →
    (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) →
    let D : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 1 (fun i d => d*g i)
    let F : ℤ × ℤ → ℕ → ℤ × ℤ := fun start =>
      Nat.rec (motive := fun _ => ℤ × ℤ) start
        (fun i v => ((g i : ℤ)*v.2, v.1+v.2))
    let L := F (1,0)
    let R := F (0,1)
    let W : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (0,0)
      (fun i v => ((g i : ℤ)*v.2, v.1+v.2+D i*(g i : ℤ)^2))
    let A := (L P).1
    let B := (R P).1
    let C := (L P).2
    let E := (R P).2
    let I := (W P).1
    let J := (W P).2
    let ε := (-1 : ℤ)^P
    let F := D P - ε
    let p : ℤ := Int.gcd B (D P - A)
    let a := B / p
    let b := (D P - A) / p
    let q := C / b
    let N := q*I + p*J
    let d : ℤ := Int.gcd p q
    (0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b ∧ C = b*q ∧ E = D P - q*a ∧
      q*a + p*b = F ∧
      (∀ i < P,
        let X := (L i).1*a + (R i).1*b
        let Y := (L i).2*a + (R i).2*b
        D i ∣ X ∧ D i ∣ Y ∧
        let r := X / D i
        let s := Y / D i
        0 < r ∧ 0 < s ∧ IsCoprime r s ∧
        (2 ∣ g i ↔ (r % 2 = 1 ∧ s % 2 = 1)) ∧
        (-1 : ℤ)^i*(a*J-b*I) + F*(r*(W i).2-s*(W i).1) ≠ 0)) →
    2 * D P * F ∣ N → 1 < d

/-- The common factor must obstruct at least one endpoint residue. -/
def H2 : Prop := ∀ (P : ℕ) (g : ℕ → ℕ), 4 ≤ P →
    (∀ i < P, 0 < g i) → (∃ i < P, g i = 1) →
    (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) →
    let D : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 1 (fun i d => d*g i)
    let F : ℤ × ℤ → ℕ → ℤ × ℤ := fun start =>
      Nat.rec (motive := fun _ => ℤ × ℤ) start
        (fun i v => ((g i : ℤ)*v.2, v.1+v.2))
    let L := F (1,0)
    let R := F (0,1)
    let W : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (0,0)
      (fun i v => ((g i : ℤ)*v.2, v.1+v.2+D i*(g i : ℤ)^2))
    let A := (L P).1
    let B := (R P).1
    let C := (L P).2
    let E := (R P).2
    let I := (W P).1
    let J := (W P).2
    let ε := (-1 : ℤ)^P
    let F := D P - ε
    let p : ℤ := Int.gcd B (D P - A)
    let a := B / p
    let b := (D P - A) / p
    let q := C / b
    let N := q*I + p*J
    let d : ℤ := Int.gcd p q
    (0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b ∧ C = b*q ∧ E = D P - q*a ∧
      q*a + p*b = F ∧
      (∀ i < P,
        let X := (L i).1*a + (R i).1*b
        let Y := (L i).2*a + (R i).2*b
        D i ∣ X ∧ D i ∣ Y ∧
        let r := X / D i
        let s := Y / D i
        0 < r ∧ 0 < s ∧ IsCoprime r s ∧
        (2 ∣ g i ↔ (r % 2 = 1 ∧ s % 2 = 1)) ∧
        (-1 : ℤ)^i*(a*J-b*I) + F*(r*(W i).2-s*(W i).1) ≠ 0)) →
    2 * D P * F ∣ N → 1 < d →
    let k := N / (D P * F)
    0 < k → ((I < D P*k*a ∧ D P*k*b < J) ∨ (D P*k*a < I ∧ J < D P*k*b)) →
    ¬ d ∣ ε*k*a-I ∨ ¬ d ∣ J-ε*k*b

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ P u g z hp pos hu hv hz unit _ step par odd
  have pg (i : ℕ) (hi : i < P) := (step i hi).1
  let D : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 1 (fun i d => d*g i)
  let F : ℤ × ℤ → ℕ → ℤ × ℤ := fun start =>
    Nat.rec (motive := fun _ => ℤ × ℤ) start
      (fun i v => ((g i : ℤ)*v.2, v.1+v.2))
  let L := F (1,0)
  let R := F (0,1)
  let W : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (0,0)
    (fun i v => ((g i : ℤ)*v.2, v.1+v.2+D i*(g i : ℤ)^2))
  obtain ⟨conditions, div, posK, belt, ra, rb⟩ :=
    wordTests P u g z hp pos hu hv hz step par D L R W
      ⟨rfl,rfl,rfl,rfl⟩ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  have hd := h₁ P g hp pg unit odd conditions div
  exact (h₂ P g hp pg unit odd conditions div hd posK belt).elim
    (fun h => h ra) (fun h => h rb)

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H2_R2
