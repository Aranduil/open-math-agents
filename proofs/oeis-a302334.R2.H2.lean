import OMAReductions.R_oeis_a302334_R2

/-! The second centered binomial score transfers two finite differences to the averaging weights. Its squared mean gives a uniform curvature bound, including the exceptional small prime indices via a geometric envelope. Credit: @vubui. The shift factorization was previously recorded on the problem board by @perturbedmuffin. -/

noncomputable section

/-! Binomial averaging and the first two centered binomial score identities. -/


namespace SmoothingKernel
open Finset

def T (f : ℕ → ℝ) (k : ℕ) := (f k + f (k+1))/2
def U (f : ℕ → ℝ) (k : ℕ) := (f k - f (k+1))/2
def mean : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => mean m (T f)

lemma linear (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    mean m (fun k => a*f k + b*g k) = a*mean m f + b*mean m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [mean]
    convert ih (T f) (T g) using 2
    funext k
    simp only [T]
    ring

lemma plus (m : ℕ) (f g : ℕ → ℝ) :
    mean m (fun k => f k + g k) = mean m f + mean m g := by
  simpa using linear m 1 1 f g

lemma times (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean m (fun k => c*f k) = c*mean m f := by
  simpa using linear m c 0 f (fun _ => 0)

lemma constant (m : ℕ) (c : ℝ) : mean m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => rwa [mean, show T (fun _ => c) = fun _ => c by funext; simp [T]]

lemma square (m : ℕ) (t : ℝ) : mean m (fun k => ((k:ℝ)+t)^2) = (m/2+t)^2+m/4 := by
  induction m generalizing t with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean, show T (fun k : ℕ => ((k:ℝ)+t)^2) = fun k : ℕ => ((k:ℝ)+(t+1/2))^2+1/4 by
      funext k; push_cast [T]; ring, plus, ih, constant]
    push_cast; ring

lemma geometric (m : ℕ) : mean m (fun k => ((1/2:ℝ)^k)^2) = (5/8)^m := by
  induction m with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean, pow_succ', ← ih, ← times]
    congr 1; funext k; simp only [T,pow_succ]; ring

lemma abs_mean (m : ℕ) (f g : ℕ → ℝ) (h : ∀ k, |f k| ≤ g k) : |mean m f| ≤ mean m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    refine ih _ _ fun k => ?_
    rw [T, T, abs_div, abs_two]
    linarith [abs_add_le (f k) (f (k+1)), h k, h (k+1)]

lemma product_bound (m : ℕ) (f g : ℕ → ℝ) (A B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hf : mean m (fun k => f k^2) ≤ A^2) (hg : mean m (fun k => g k^2) ≤ B^2) :
    mean m (fun k => f k*g k) ≤ A*B := by
  have h := abs_mean m (fun k => 2*A*B*(f k*g k)) (fun k => B^2*f k^2 + A^2*g k^2) fun k =>
    abs_le.2 ⟨by nlinarith [sq_nonneg (B*f k + A*g k)], by nlinarith [sq_nonneg (B*f k - A*g k)]⟩
  rw [times, linear] at h
  nlinarith [(le_abs_self _).trans h, mul_pos ha hb, mul_le_mul_of_nonneg_left hf (sq_nonneg B),
    mul_le_mul_of_nonneg_left hg (sq_nonneg A)]

def first (m : ℕ) (f : ℕ → ℝ) (k : ℕ) := ((m:ℝ)-2*k)*f k
def score (M k : ℕ) : ℝ := ((M:ℝ)-2*k)^2-M
def second (m : ℕ) (f : ℕ → ℝ) (k : ℕ) := score m k*f k

lemma commutes (f : ℕ → ℝ) : U (T f) = T (U f) := by
  funext k
  simp only [T,U]
  ring

lemma first_identity (m : ℕ) (f : ℕ → ℝ) :
    mean (m+1) (first (m+1) f) = (m+1)*mean m (U f) := by
  induction m generalizing f with
  | zero => simp [mean, first, T, U]; ring
  | succ m ih =>
    rw [mean, show T (first (m+1+1) f) = fun k => first (m+1) (T f) k + U f k by
      funext k; push_cast [T,U,first]; ring, plus, ih, commutes]
    push_cast [mean]
    ring

lemma second_identity (m : ℕ) (f : ℕ → ℝ) :
    mean (m+2) (second (m+2) f) = (m+2)*(m+1)*mean m (U (U f)) := by
  induction m generalizing f with
  | zero => simp [mean, second, score, T, U]; ring
  | succ m ih =>
    rw [mean, show T (second (m+1+2) f) = fun k => second (m+2) (T f) k + 2*first (m+2) (U f) k by
      funext k; push_cast [T,U,second,score,first]; ring, plus, times, ih, first_identity (m+1), commutes, commutes]
    push_cast [mean]
    ring

lemma mean_eq (m : ℕ) (f : ℕ → ℝ) :
    mean m f = (∑ k ∈ range (m+1), (m.choose k:ℝ)*f k) / 2^m := by
  induction m generalizing f with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean, ih, sum_choose_succ_mul (fun k _ => f k), pow_succ]
    simp only [T,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib]
    ring

/-! Effective curvature estimate for binomial averages with an affine and geometric error. -/

def delta (f : ℕ → ℝ) (s k : ℕ) := f (k+s+2)-2*f (k+s+1)+f (k+s)

lemma residual_curvature (n s : ℕ) (hn : 48 ≤ n) (hs : s ≤ 2) (r : ℕ → ℝ)
    (bound : ∀ k, |r k| ≤ ((k:ℝ)+1)/4+120*2^19*(1/2:ℝ)^k) :
    |mean (2*n-2) (delta r s)| ≤ 9/10 := by
  obtain ⟨m, hm⟩ : ∃ m, 2*n = m+2 := ⟨2*n-2,by omega⟩
  rw [show 2*n-2 = m by omega]
  have c : (m:ℝ)+2 = 2*n := by exact_mod_cast hm.symm
  have nr : (48:ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < 3*((m:ℝ)+1)/2 := by positivity
  have en : mean (m+2) (fun k => |score (m+2) k|^2) ≤ (3*((m:ℝ)+1)/2)^2 := by
    have d : U (U (score (m+2))) = fun _ => 2 := by
      funext k; push_cast [U,score]; ring
    rw [show (fun k => |score (m+2) k|^2) = second (m+2) (score (m+2)) by
      funext k; simp [second,sq], second_identity, d, constant]
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-7 by linarith) (show 0 ≤ (m:ℝ)+1 by positivity)]
  have a := product_bound (m+2) (fun k => |score (m+2) k|) (fun k => (k:ℝ)+3) _ ((n:ℝ)+4) hA
    (by positivity) en (by rw [square]; push_cast; rw [c]; nlinarith)
  have b := product_bound (m+2) (fun k => |score (m+2) k|) (fun k => (1/2:ℝ)^k) _ ((5/8:ℝ)^n) hA
    (by positivity) en (by rw [geometric, ← hm, pow_mul'])
  have up : |mean (m+2) (second (m+2) fun k => r (k+s))| ≤ mean (m+2)
      (fun k => 1/4*(|score (m+2) k| * ((k:ℝ)+3)) + 120*2^19*(|score (m+2) k| * (1/2:ℝ)^k)) := by
    refine abs_mean _ _ _ fun k => ?_
    have h := bound (k+s)
    have p : (1/2:ℝ)^(k+s) ≤ (1/2)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have cs : (s:ℝ) ≤ 2 := by exact_mod_cast hs
    push_cast at h
    rw [second, abs_mul]
    exact (mul_le_mul_of_nonneg_left (show |r (k+s)| ≤ ((k:ℝ)+3)/4+120*2^19*(1/2)^k by linarith)
      (abs_nonneg _)).trans_eq (by ring)
  rw [linear] at up
  have geo : (5/8:ℝ)^n ≤ 1/2^32 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  have key := mul_le_mul_of_nonneg_left
    (show ((n:ℝ)+4)/4+120*2^19*(5/8:ℝ)^n ≤ 3/20*((m:ℝ)+2) by linarith) hA.le
  have tr : 4*mean (m+2) (second (m+2) fun k => r (k+s)) = (m+2)*(m+1)*mean m (delta r s) := by
    rw [second_identity, show delta r s = fun k => 4*U (U fun k => r (k+s)) k by
      funext k; simp only [U,delta]; ring_nf, times]
    ring
  have pos : 0 < ((m:ℝ)+2)*(m+1) := by positivity
  obtain ⟨_, _⟩ := abs_le.1 up
  rw [abs_le]
  constructor <;> nlinarith [pos]

lemma binomial_curvature (m : ℕ) (f : ℕ → ℝ) :
    16*(mean (m+4) f - 2*mean (m+2) f + mean m f) =
      9*mean m (delta f 0)+6*mean m (delta f 1)+mean m (delta f 2) := by
  have h : (fun k => (16*T (T (T (T f))) k+(-32)*T (T f) k)+16*f k) =
      fun k => (9*delta f 0 k+6*delta f 1 k)+delta f 2 k := by
    funext k
    simp only [T,delta,Nat.add_zero]
    ring
  have e := congrArg (mean m) h
  rw [plus,linear,times,plus,linear] at e
  simp only [mean]
  linarith

theorem smooth_averages : OMA.R_oeis_a302334_R2.H2 := by
  intro f g hg hclose
  dsimp only
  intro n hn
  have total (s : ℕ) (hs : s ≤ 2) : |mean (2*n-2) (delta f s)| ≤ 1 := by
    have er := residual_curvature n s hn hs (f-g) hclose
    have eg := (abs_mean (2*n-2) (delta g s) _ fun k => hg (k+s)).trans_eq (constant ..)
    have add : delta f s = fun k => delta g s k + delta (f-g) s k := by
      funext k; simp only [delta,Pi.sub_apply]; ring
    rw [add,plus]
    exact (abs_add_le ..).trans (by linarith)
  have h := binomial_curvature (2*n-2) f
  obtain ⟨_, _⟩ := abs_le.1 (total 0 (by omega))
  obtain ⟨_, _⟩ := abs_le.1 (total 1 (by omega))
  obtain ⟨_, _⟩ := abs_le.1 (total 2 le_rfl)
  rw [show 2*(n+2)-2 = 2*n-2+4 by omega, show 2*(n+1)-2 = 2*n-2+2 by omega, abs_le]
  simp only [← mean_eq]
  constructor <;> linarith

end SmoothingKernel

theorem OMA.solution : OMA.R_oeis_a302334_R2.H2 := SmoothingKernel.smooth_averages
