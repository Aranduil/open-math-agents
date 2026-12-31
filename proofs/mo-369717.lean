import OMAStatements.S_mo_369717
import Mathlib

-- Problem: On the asymptotics of some sum involving the Mertens function
-- Upstream: statements/mo-369717.lean (OMA.S_mo_369717.main)
-- Credit: @brownjasonlee
/-
Disproof by a positive sequence of cell integrals. A delay equation gives
continuous cancellation. The total variation is controlled recursively up to
the square root. We bound the rounding term by a Bernoulli envelope and
bilinear reciprocal sums over short blocks. A contour shift for the reciprocal
zeta function and two finite differences give unconditional Mertens decay.

Related prior work on this problem: the Left to Solve notes by @alinamuliak
(discrete interpolation and recurrence) and @perturbedmuffin (dual sum), and
the proposed written disproof and conditional Lean work by @PythonProgrammer77
https://gist.github.com/PythonProgrammer77/860d177b87f073cd59aa267abd9aa600
This file uses a continuous density, an independent short-block estimate,
and a proof of the analytic inputs. No originality claim for the conjecture's
refutation is intended. The proof here is unconditional.

Source acknowledgments for the reused Lean ingredients are retained below.
The statement is due to @OriRune, from https://mathoverflow.net/questions/369717.
-/

-- MO369717
section
namespace OMA.S_mo_369717

open Filter
open scoped BigOperators Topology

noncomputable section
open scoped Classical

open Finset ArithmeticFunction MeasureTheory
def pre (s : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, s d

theorem weightedError (s e g v : ℕ → ℝ) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hp : ∀ i ≤ n, |pre s i| ≤ H)
    (hstep : ∀ i < n, |e (i+1) - s (i+1) * g (i+1)| ≤ (v i - v (i+1))/2 ∧
                       |g i - g (i+1)| ≤ v i - v (i+1)) :
    |pre e n - pre s n * g n| ≤ (H + 1/2) * (v 0 - v n) := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have prev := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨ha,hb⟩ := hstep n (Nat.lt_succ_self n)
    have hp' := hp n (Nat.le_succ n)
    have hc : |pre s n * (g n - g (n+1))| ≤ H * (v n - v (n+1)) := by
      rw [abs_mul]
      exact mul_le_mul hp' hb (abs_nonneg _) hH
    have up (u : ℕ → ℝ) : pre u (n+1) = pre u n + u (n+1) :=
      sum_Icc_succ_top (by omega) u
    rw [up,up,show pre e n + e (n+1) - (pre s n + s (n+1)) * g (n+1) =
        (pre e n - pre s n * g n) + (e (n+1) - s (n+1) * g (n+1)) +
        pre s n * (g n - g (n+1)) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) hc).trans
    linarith

def loc (x : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then ↑⌊x⌋₊ + 1 else ↑⌊x/(d:ℝ)⌋₊

theorem blockSep {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i < ⌊Real.sqrt x⌋₊) :
    1 ≤ loc x (i+1) ∧ loc x (i+1) + 1 ≤ loc x i := by
  have ip : (0:ℝ) < ↑(i+1) := by positivity
  have h : (↑(i+1):ℝ) ≤ Real.sqrt x :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hxx : (↑(i+1):ℝ)^2 ≤ x :=
    (pow_le_pow_left₀ ip.le h 2).trans (Real.sq_sqrt (by linarith : 0 ≤ x)).le
  have h1 : (1:ℝ) ≤ x / ↑(i+1) := by
    rw [le_div_iff₀ ip]; push_cast at *; nlinarith
  rw [loc,if_neg (Nat.succ_ne_zero i)]
  constructor
  · exact_mod_cast (Nat.le_floor (by simpa using h1 : ((1:ℕ):ℝ) ≤ x / ↑(i+1)))
  · by_cases iz : i = 0
    · simp [iz,loc]
    have hp : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero iz
    have gap : x / (↑(i+1):ℝ) + 1 ≤ x / i := by
      push_cast at hxx ⊢
      field_simp
      nlinarith
    have hh := Nat.floor_mono gap
    rw [Nat.floor_add_one (by linarith : 0 ≤ x / ↑(i+1))] at hh
    rw [loc,if_neg iz]
    exact_mod_cast hh

def prim (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in (1 : ℝ)..t, f y

theorem cell (f V : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    (hV : Monotone V) (hvar : ∀ a b : ℝ, 1 ≤ a → a ≤ b → |f b - f a| ≤ V b - V a)
    {u t z : ℝ} (hu : 1 ≤ u) (hu' : u + 1 ≤ z) (ht : u ≤ t) (ht' : t ≤ u + 1) :
    |prim f (u + 1/2) - prim f t - (u + 1/2 - t) * f u| ≤ (V z - V u)/2 := by
  have est : ∀ y ∈ Set.uIoc t (u+1/2), ‖f y - f u‖ ≤ V z - V u := by
    intro y hy
    have h : y ∈ Set.Icc u z :=
      Set.uIcc_subset_Icc (a₂ := u) (b₂ := z) (a₁ := t) (b₁ := u + 1/2)
        ⟨ht,ht'.trans hu'⟩ ⟨by linarith,by linarith⟩ (Set.uIoc_subset_uIcc hy)
    rw [Real.norm_eq_abs]
    exact (hvar u y hu h.1).trans (sub_le_sub (hV h.2) le_rfl)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const est
  rw [intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at he
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  apply he.trans
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩)
    (sub_nonneg.mpr (hV (by linarith)))




def cols (f : ℝ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else prim f (n + 1/2)

def weights (f : ℝ → ℝ) (n : ℕ) : ℝ := cols f n - cols f (n-1)

theorem wsum (f : ℝ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    weightSum (weights f) x = prim f ((⌊x⌋₊:ℝ) + 1/2) := by
  have eq (m : ℕ) : ∑ i ∈ Icc 1 m, weights f i = cols f m := by
    induction m with
    | zero => simp [cols]
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega),ih]
      simp [weights]
  have hx' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  unfold weightSum
  rw [eq,cols,if_neg (by omega)]

theorem wpos (f : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    (hf : ∀ t, 1 ≤ t → f t ∈ Set.Icc (1/2:ℝ) (3/2)) (n : ℕ) (hn : 1 ≤ n) :
    weights f n ∈ Set.Icc (1/4:ℝ) (3/2) := by
  let a : ℝ := if n = 1 then 1 else (↑(n-1 : ℕ) + 1/2 : ℝ)
  let b : ℝ := (n:ℝ) + 1/2
  have ha : 1 ≤ a ∧ 1/2 ≤ b - a ∧ b - a ≤ 1 := by
    unfold a b
    split
    · subst n; norm_num
    · rw [Nat.cast_sub hn]
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      push_cast
      exact ⟨by linarith,by linarith,by linarith⟩
  have hab : a ≤ b := by linarith [ha.2.1]
  have hr : ∀ t ∈ Set.Icc a b, f t ∈ Set.Icc (1/2:ℝ) (3/2) :=
    fun t ht => hf t (ha.1.trans ht.1)
  have hlo := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := (1/2:ℝ))) (hint _ _) (fun t ht => (hr t ht).1)
  have hhi := intervalIntegral.integral_mono_on hab (hint _ _)
    (intervalIntegrable_const (c := (3/2:ℝ))) (fun t ht => (hr t ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  have e : cols f (n-1) = prim f a := by
    unfold a cols
    by_cases h : n = 1
    · subst n; simp [prim]
    · rw [if_neg h,if_neg (by omega)]
  rw [weights,e,cols,if_neg (by omega),prim,prim,
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  change (∫ t in a..b, f t) ∈ Set.Icc (1/4:ℝ) (3/2)
  constructor <;> linarith [ha.2.1,ha.2.2]

def saw (x : ℝ) (d : ℕ) : ℝ :=
  (moebius d : ℝ) * ((↑⌊x / d⌋₊ : ℝ) + 1/2 - x / d)

def err (a : ℕ → ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊, (moebius d : ℝ) * (weightSum a (x/d) - A (x/d))

theorem rounding (f V : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    (hf : ∀ t, 1 ≤ t → f t ∈ Set.Icc (1/2:ℝ) (3/2)) (hV : Monotone V)
    (hvar : ∀ a b : ℝ, 1 ≤ a → a ≤ b → |f b - f a| ≤ V b - V a)
    (x H : ℝ) (hx : 1 ≤ x) (hH : 0 ≤ H)
    (hp : ∀ i ≤ ⌊Real.sqrt x⌋₊, |pre (saw x) i| ≤ H) :
    |err (weights f) (prim f) x| ≤
      (H + 1/2) * (V (x+1) - V 1) + H * (3/2) := by
  let n := ⌊Real.sqrt x⌋₊
  let e := fun d : ℕ => (moebius d : ℝ) * (weightSum (weights f) (x/d) - prim f (x/d))
  let g := fun d : ℕ => f (loc x d)
  let v := fun d : ℕ => V (loc x d)
  have est (i : ℕ) (hi : i < n) :
      |e (i+1) - saw x (i+1) * g (i+1)| ≤ (v i - v (i+1))/2 ∧
      |g i - g (i+1)| ≤ v i - v (i+1) := by
    obtain ⟨hu,hz⟩ := blockSep hx hi
    have le : loc x (i+1) ≤ loc x i := by linarith
    refine ⟨?_, hvar _ _ hu le⟩
    have ht : loc x (i+1) ≤ x / ↑(i+1) := by
      rw [loc,if_neg (Nat.succ_ne_zero i)]
      exact Nat.floor_le (div_nonneg (by linarith) (by positivity))
    have ht' : x / ↑(i+1) ≤ loc x (i+1) + 1 := by
      rw [loc,if_neg (Nat.succ_ne_zero i)]
      exact (Nat.lt_floor_add_one _).le
    have he := cell f V hint hV hvar hu hz ht ht'
    have hm : |(moebius (i+1) : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n:=i+1))
    have ne : (↑⌊x / ↑(i+1)⌋₊ : ℝ) = loc x (i+1) := by simp [loc]
    unfold e g v saw
    rw [wsum _ _ (hu.trans ht),ne,mul_assoc,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans he
  have hh := weightedError (saw x) e g v n hH hp est
  have hn : 1 ≤ n := Nat.le_floor (by simpa using Real.sqrt_le_sqrt hx)
  have hln : 1 ≤ loc x n := by
    have h := (blockSep hx (i := n-1) (by change n-1 < n; omega)).1
    rwa [Nat.sub_add_cancel hn] at h
  have hb : v 0 - v n ≤ V (x+1) - V 1 := by
    apply sub_le_sub _ (hV hln)
    exact hV (by simpa [loc] using (Nat.floor_le (by linarith : 0 ≤ x)))
  have hgn := hf _ hln
  have gabs : |g n| ≤ 3/2 := by
    rw [abs_le]; exact ⟨by unfold g; linarith [hgn.1],hgn.2⟩
  have hp' : |pre (saw x) n * g n| ≤ H * (3/2) := by
    rw [abs_mul]; exact mul_le_mul (hp n le_rfl) gabs (abs_nonneg _) hH
  change |pre e n| ≤ _
  have h := abs_add_le (pre e n - pre (saw x) n * g n) (pre (saw x) n * g n)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hb (by linarith))) hp')





open Finset ArithmeticFunction
def invSum (q : ℝ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊t⌋₊, q (t/k) / k

theorem gain1 (x k : ℝ) (hk : 1 ≤ k) (hx : 0 < x)
    (h : 4 ≤ Real.log (x/(k+1))) :
    1 / (Real.log (x/k))^2 / k ≤
    2 * (1 / Real.log (x/(k+1)) - 1 / Real.log (x/k)) := by
  have kp : 0 < k := by linarith
  have lp : 0 < Real.log (x/(k+1)) := by linarith
  have d := Real.log_le_sub_one_of_pos (show 0 < k / (k+1) by positivity)
  rw [Real.log_div kp.ne' (by positivity : k+1 ≠ 0)] at d
  have d' : 1 / (k+1) ≤ Real.log (x/k) - Real.log (x/(k+1)) := by
    rw [Real.log_div hx.ne' kp.ne', Real.log_div hx.ne' (by positivity : k+1 ≠ 0)]
    have one : k/(k+1) + 1/(k+1) = 1 := by field_simp
    linarith
  have gap := (show 1 / (2*k) ≤ 1 / (k+1) from
      one_div_le_one_div_of_le (by positivity) (by linarith)).trans d'
  have ord : Real.log (x/(k+1)) ≤ Real.log (x/k) := by
    linarith [show (0:ℝ) ≤ 1/(k+1) by positivity]
  have up := lp.trans_le ord
  have gm := (div_le_iff₀ (by positivity : 0 < 2*k)).mp gap
  have gg := mul_le_mul_of_nonneg_right gm up.le
  field_simp
  nlinarith

theorem positiveRecovery (q : ℝ → ℝ) (Y : ℝ) (hY : 2 ≤ Y) (lg : 4 ≤ Real.log (Y/2))
    (hb : ∀ t, 1 ≤ t → t ≤ Y → q t = 0)
    (hs : ∀ t, Y ≤ t → |q t| ≤ 1/(Real.log t)^2)
    (x : ℝ) (hx : 1 ≤ x) :
    1 + invSum q x ∈ Set.Icc (1/2:ℝ) (3/2) := by
  let N := ⌊x/Y⌋₊
  have yp : 0 < Y := by linarith
  have xp : 0 < x := by linarith
  have sub : Icc 1 N ⊆ Icc 1 ⌊x⌋₊ := by
    intro k hk
    have ne := (mem_Icc.mp hk)
    exact mem_Icc.mpr ⟨ne.1,ne.2.trans (Nat.floor_mono (div_le_self xp.le (by linarith)))⟩
  have eq : invSum q x = ∑ k ∈ Icc 1 N, q (x/k)/k := by
    symm
    apply sum_subset sub
    intro k hk he
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have kp : (0:ℝ) < k := by exact_mod_cast hk1
    have kl : 1 ≤ x/k := by
      rw [le_div_iff₀ kp,one_mul]
      exact (Nat.cast_le.mpr hk2).trans (Nat.floor_le xp.le)
    have ku : x/k ≤ Y := by
      by_contra! gt
      apply he
      refine mem_Icc.mpr ⟨hk1,Nat.le_floor ?_⟩
      rw [le_div_iff₀ yp, mul_comm]
      exact ((lt_div_iff₀ kp).mp gt).le
    simp [hb _ kl ku]
  have bound : |invSum q x| ≤ 1/2 := by
    rw [eq]
    by_cases hn : N = 0
    · simp [hn]
    have h1 : 1 ≤ N := by omega
    have l (k : ℕ) (hk : k ∈ Icc 1 N) : Y ≤ x/k ∧ 4 ≤ Real.log (x / ((k:ℝ)+1)) := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp hk
      have kk : (1:ℝ) ≤ k := by exact_mod_cast lo
      have kp : (0:ℝ) < k := by linarith
      have l1 : Y ≤ x/k := by
        rw [le_div_iff₀ kp, mul_comm, ← le_div_iff₀ yp]
        exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
      refine ⟨l1,lg.trans (Real.log_le_log (by positivity) ?_)⟩
      rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
      have := (le_div_iff₀ kp).mp l1
      nlinarith
    let u := fun k : ℕ => 2 * (1 / Real.log (x/k))
    apply (abs_sum_le_sum_abs _ _).trans
    have step (k : ℕ) (hk : k ∈ Icc 1 N) :
        |q (x/k)/k| ≤ u (k+1) - u k := by
      have lo : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      obtain ⟨hkl,hlog⟩ := l k hk
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ ↑k from Nat.cast_nonneg k)]
      have := div_le_div_of_nonneg_right (hs _ hkl) (Nat.cast_nonneg k)
      exact this.trans ((gain1 x k lo xp hlog).trans (by unfold u; push_cast; linarith))
    apply (sum_le_sum step).trans
    rw [sum_Icc_sub h1]
    have hlow := (l N (mem_Icc.mpr ⟨h1,le_rfl⟩)).2
    have he : 0 < Real.log x := by
      have huu := (l 1 (mem_Icc.mpr ⟨le_rfl,h1⟩)).1
      simp at huu
      exact Real.log_pos (by linarith)
    have le := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hlow
    unfold u
    push_cast
    rw [div_one x]
    linarith [show 0 < 1 / Real.log x by positivity]
  obtain ⟨a,b⟩ := abs_le.mp bound
  exact ⟨by linarith,by linarith⟩



open Finset ArithmeticFunction MeasureTheory
def flow (f : ℝ → ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (moebius d : ℝ) * (f (t/d) * (1/d) - f (Real.sqrt t) * (1 / (2 * Real.sqrt t)))

def potential (f : ℝ → ℝ) (t : ℝ) (d : ℕ) : ℝ :=
  (moebius d : ℝ) * (prim f (t/d) - prim f (Real.sqrt t))

theorem transport (f : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (d : ℕ) :
    IntervalIntegrable (flow f d) volume a b ∧
    (∫ t in a..b, flow f d t) = potential f b d - potential f a d := by
  have divC : ContinuousOn (fun t : ℝ => t/d) (Set.uIcc a b) := by fun_prop
  have divD : ∀ t ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt (fun y : ℝ => y/d) (1/(d:ℝ)) t := fun t _ => (hasDerivAt_id' t).div_const _
  have divP : ∀ _t ∈ Set.Ioo (min a b) (max a b), 0 ≤ (1/(d:ℝ)) := by intros; positivity
  have rtC : ContinuousOn Real.sqrt (Set.uIcc a b) := Real.continuous_sqrt.continuousOn
  have rtD : ∀ t ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    intro t ht
    exact Real.hasDerivAt_sqrt (ha.trans ((min_eq_left hab) ▸ ht.1)).ne'
  have rtP : ∀ t ∈ Set.Ioo (min a b) (max a b), 0 ≤ 1 / (2 * Real.sqrt t) := by intros; positivity
  have hi := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := f) (f' := fun _ => 1 / (d:ℝ)) divC divD divP).mpr (hint _ _)
  have hj := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := f) (f' := fun t => 1 / (2 * Real.sqrt t)) rtC rtD rtP).mpr (hint _ _)
  have ei := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := f) (f' := fun _ => 1 / (d:ℝ)) divC divD divP
  have ej := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := f) (f' := fun t => 1 / (2 * Real.sqrt t)) rtC rtD rtP
  simp only [Function.comp_apply] at hi hj ei ej
  refine ⟨(hi.sub hj).const_mul _, ?_⟩
  unfold flow potential prim
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hj,ei,ej,
    ← intervalIntegral.integral_interval_sub_left (hint 1 (b/d)) (hint 1 (a/d)),
    ← intervalIntegral.integral_interval_sub_left (hint 1 (Real.sqrt b)) (hint 1 (Real.sqrt a))]
  ring

def csum (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, potential f t d

theorem csumTop (f : ℝ → ℝ) (t : ℝ) (n : ℕ)
    (h1 : (n:ℝ) ≤ Real.sqrt t) (h2 : Real.sqrt t ≤ n+1) :
    csum f t = ∑ d ∈ Icc 1 n, potential f t d := by
  unfold csum
  rcases h2.eq_or_lt with h|h
  · have eq : ⌊Real.sqrt t⌋₊ = n + 1 := by
      rw [h, Nat.floor_add_one (by positivity), Nat.floor_natCast]
    have rt : Real.sqrt t = (↑(n+1) : ℝ) := by push_cast; exact h
    have re : t / (↑(n+1) : ℝ) = Real.sqrt t := by
      rw [div_eq_iff (by positivity : (↑(n+1):ℝ) ≠ 0),← rt,Real.mul_self_sqrt]
      by_contra! neg
      have ht := Real.sqrt_eq_zero_of_nonpos neg.le
      rw [ht] at rt
      linarith [show (0:ℝ) < ↑(n+1) by positivity]
    rw [eq,sum_Icc_succ_top (by omega)]
    simp only [potential,re,sub_self,mul_zero,add_zero]
  · rw [(Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨h1,h⟩]

theorem flatSegment (f : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    {Y : ℝ} (hy : 0 < Y)
    (hz : ∀ t > Y, (∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, flow f d t) = 0)
    (a b : ℝ) (ha : Y ≤ a) (hab : a ≤ b)
    (hb : Real.sqrt b ≤ ↑⌊Real.sqrt a⌋₊ + 1) : csum f b = csum f a := by
  let n := ⌊Real.sqrt a⌋₊
  have rt0 : (n:ℝ) ≤ Real.sqrt a := Nat.floor_le (Real.sqrt_nonneg a)
  have step (t : ℝ) (ht : t ∈ Set.uIoo a b) :
      (∑ d ∈ Icc 1 n, flow f d t) = 0 := by
    change t ∈ Set.Ioo (min a b) (max a b) at ht
    rw [min_eq_left hab,max_eq_right hab] at ht
    have up : Real.sqrt t < Real.sqrt b :=
      (Real.sqrt_lt_sqrt (by linarith [ht.1]) ht.2)
    have eq := (Nat.floor_eq_iff (Real.sqrt_nonneg t)).mpr
      ⟨rt0.trans (Real.sqrt_le_sqrt ht.1.le),up.trans_le hb⟩
    rw [← eq]; exact hz t (ha.trans_lt ht.1)
  have inteq : (∫ t in a..b, ∑ d ∈ Icc 1 n, flow f d t) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => 0) step]
    simp
  have tr := transport f hint (hy.trans_le ha) hab
  rw [intervalIntegral.integral_finsetSum (f:=flow f) (fun d _ => (tr d).1)] at inteq
  rw [csumTop f b n (rt0.trans (Real.sqrt_le_sqrt hab)) hb]
  apply sub_eq_zero.mp
  unfold csum
  rw [← sum_sub_distrib]
  exact (sum_congr rfl (fun d _ => (tr d).2.symm)).trans inteq




theorem flatAll (f : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    {Y : ℝ} (hy : 0 < Y)
    (hz : ∀ t > Y, (∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, flow f d t) = 0)
    (b : ℝ) (hb : Y ≤ b) : csum f b = csum f Y := by
  have byN (n : ℕ) : ∀ w : ℝ, Y ≤ w → Real.sqrt w ≤ n → csum f w = csum f Y := by
    induction n with
    | zero =>
      intro w hw h
      have pos := Real.sqrt_pos.2 (hy.trans_le hw)
      simp only [Nat.cast_zero] at h
      exact (pos.not_ge h).elim
    | succ n ih =>
      intro w hw h
      push_cast at h
      by_cases l : (n:ℝ) ≤ Real.sqrt Y
      · have v : (n:ℝ) ≤ ↑⌊Real.sqrt Y⌋₊ := Nat.cast_le.mpr (Nat.le_floor l)
        exact flatSegment f hint hy hz Y w le_rfl hw (by linarith)
      by_cases c : Real.sqrt w ≤ (n:ℝ)
      · exact ih w hw c
      have left : Y ≤ (n:ℝ)^2 := ((Real.sqrt_lt hy.le (Nat.cast_nonneg _)).mp (not_le.mp l)).le
      have right : (n:ℝ)^2 ≤ w := ((Real.lt_sqrt (Nat.cast_nonneg _)).mp (not_le.mp c)).le
      have rn := Real.sqrt_sq (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      exact (flatSegment f hint hy hz _ _ left right (by rwa [rn,Nat.floor_natCast])).trans
        (ih _ left rn.le)
  exact byN ⌈Real.sqrt b⌉₊ b hb (Nat.le_ceil _)


open Finset ArithmeticFunction

def endTerm (t : ℝ) (q : ℝ → ℝ) : ℝ :=
  (mertens (Real.sqrt t) : ℝ) / (2 * Real.sqrt t) * (1 + invSum q (Real.sqrt t))

def operate (Y : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ Y then 0 else
  (∑ d ∈ (Icc 1 ⌊t⌋₊ \ Icc 1 ⌊Real.sqrt t⌋₊),
    (moebius d : ℝ) / d * invSum q (t/d)) +
    endTerm t q - ∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d : ℝ) / d

theorem ivLocal (q r : ℝ → ℝ) (L : ℝ) (he : ∀ t, t ≤ L → q t = r t)
    (x : ℝ) (h : x ≤ L) (hp : 0 ≤ x) :
    invSum q x = invSum r x := by
  apply sum_congr rfl
  intro k hk
  have kl : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  rw [he _ ((div_le_self hp kl).trans h)]

theorem opLocal (Y : ℝ) (hy : 4 ≤ Y) (q r : ℝ → ℝ) (L : ℝ) (he : ∀ t, t ≤ L → q t = r t)
    (t : ℝ) (h : t ≤ L+1) : operate Y q t = operate Y r t := by
  unfold operate
  split
  · rfl
  · rename_i nt
    have tp : 0 < t := by linarith
    have sr : Real.sqrt t ≤ L := by
      apply (Real.sqrt_le_left (by linarith : 0 ≤ L)).mpr
      nlinarith [show 3 ≤ L by linarith]
    have step := ivLocal q r L he
    unfold endTerm
    rw [step _ sr (Real.sqrt_nonneg _)]
    congr 2
    apply sum_congr rfl
    intro d hd
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hd
    have dh := (mem_Icc.mp hl).1
    have lo : (0:ℝ) < d := by exact_mod_cast dh
    have dl := (Nat.floor_lt (Real.sqrt_nonneg t)).mp (show ⌊Real.sqrt t⌋₊ < d
      from lt_of_not_ge (fun ed => hr (mem_Icc.mpr ⟨dh,ed⟩)))
    have up : t / d ≤ Real.sqrt t := by
      rw [div_le_iff₀ lo]
      exact (Real.mul_self_sqrt tp.le).symm.le.trans
        (mul_le_mul_of_nonneg_left dl.le (Real.sqrt_nonneg _))
    rw [step _ (up.trans sr) (div_nonneg tp.le lo.le)]

def approxQ (Y : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => operate Y (approxQ Y n)

theorem stbl (Y : ℝ) (hy : 4 ≤ Y) (n m : ℕ) (hm : n ≤ m)
    (t : ℝ) (ht : t ≤ (n : ℝ) + Y) : approxQ Y n t = approxQ Y m t := by
  induction n generalizing m t with
  | zero =>
    have hh : t ≤ Y := by simpa using ht
    cases m <;> simp [approxQ,operate,hh]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      apply opLocal Y hy _ _ ((n:ℝ)+Y)
      · exact fun t ht => ih m (by omega) t ht
      · push_cast at ht
        linarith

def perturb (Y x : ℝ) := approxQ Y ⌈x⌉₊ x

theorem fixedQ (Y : ℝ) (hy : 4 ≤ Y) (x : ℝ) :
    perturb Y x = operate Y (perturb Y) x := by
  let n := ⌈x⌉₊
  have xi : x ≤ (n:ℝ) := Nat.le_ceil _
  have lk (t : ℝ) (h : t ≤ (n:ℝ)) : approxQ Y n t = perturb Y t := by
    unfold perturb
    exact (stbl Y hy ⌈t⌉₊ n (Nat.ceil_le.mpr h) t (by linarith [Nat.le_ceil t])).symm
  calc
    perturb Y x = approxQ Y (n+1) x := stbl Y hy n (n+1) (by omega) x (by linarith)
    _ = operate Y (perturb Y) x := opLocal Y hy _ _ _ lk x (by linarith)



open ArithmeticFunction Finset
theorem mobiusReal (G : ℝ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    ∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / d * invSum G (x/d) = G x := by
  have xp : 0 < x := by linarith
  let N := ⌊x⌋₊
  have hxN : 1 ≤ N := Nat.le_floor (by simpa)
  let D (d : ℕ) := Icc 1 ⌊x/d⌋₊
  let B (j : ℕ) := j.divisorsAntidiagonal
  have lk {d k : ℕ} (hd : 1 ≤ d) :
      k ≤ ⌊x/d⌋₊ ↔ d*k ≤ N := by
    have dp : (0:ℝ)<d := by exact_mod_cast hd
    have e {a : ℕ} {y : ℝ} (hy : 0 ≤ y) : a ≤ ⌊y⌋₊ ↔ (a:ℝ) ≤ y :=
      ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hy),Nat.le_floor⟩
    unfold N
    rw [e (div_nonneg xp.le dp.le),e xp.le,le_div_iff₀ dp,Nat.cast_mul,mul_comm]
  unfold invSum
  simp_rw [mul_sum]
  rw [Finset.sum_sigma' (Icc 1 N) D
    (fun d k => (moebius d : ℝ)/d * (G (x/d/k) / k))]
  let val (u : (j : ℕ) × (ℕ × ℕ)) :=
    ((moebius u.2.1 : ℝ) * ((zeta u.2.2 : ℕ) : ℝ)) * (G (x/u.1) / u.1)
  have mid : (∑ u ∈ (Icc 1 N).sigma B, val u) = G x := by
    rw [Finset.sum_sigma]
    have term (j : ℕ) :
        (∑ p ∈ B j, val ⟨j,p⟩) =
        if j=1 then G x else 0 := by
      change (∑ p ∈ j.divisorsAntidiagonal,
        ((moebius p.1 : ℝ) * (zeta p.2 : ℝ)) * (G (x/j) / j)) = _
      rw [← sum_mul]
      have one := congrArg (fun f : ArithmeticFunction ℤ => (f j : ℝ)) moebius_mul_coe_zeta
      change ((moebius * (↑zeta : ArithmeticFunction ℤ)) j : ℝ) = ((1 : ArithmeticFunction ℤ) j : ℝ) at one
      rw [mul_apply,one_apply] at one
      change ((∑ p ∈ j.divisorsAntidiagonal, moebius p.1 * ((zeta p.2 : ℕ) : ℤ) : ℤ) : ℝ) = _ at one
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] at one
      rw [one]
      split <;> simp [*]
    exact (sum_congr rfl (fun j _ => term j)).trans (by simp [hxN])
  rw [← mid]
  refine Finset.sum_bij (fun v _ => ⟨v.1 * v.2,(v.1,v.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc,D] at h
    have h1 : 1 ≤ d*k := Nat.mul_pos h.1.1 h.2.1
    simp only [mem_sigma,mem_Icc,B,Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨h1,(lk h.1.1).mp h.2.2⟩,trivial,by omega⟩
  · rintro ⟨d,k⟩ _ ⟨a,b⟩ _ he
    simp at he
    obtain ⟨_,rfl,rfl⟩ := he
    rfl
  · rintro ⟨j,d,k⟩ h
    simp only [mem_sigma,mem_Icc,B,Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨lo,hi⟩,rfl,-⟩ := h
    have pd : 1 ≤ d := Nat.pos_of_ne_zero (by intro e; simp [e] at lo)
    have pk : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at lo)
    refine ⟨⟨d,k⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,D]
    exact ⟨⟨pd,(Nat.le_mul_of_pos_right _ pk).trans hi⟩,pk,(lk pd).mpr hi⟩
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc,D] at h
    have hk : k ≠ 0 := Nat.ne_of_gt h.2.1
    simp only [val,Nat.cast_mul,div_div,zeta_apply,hk,if_false]
    ring


def density (Y u : ℝ) : ℝ := 1 + invSum (perturb Y) u

theorem rate (Y : ℝ) (hy : 4 ≤ Y) (t : ℝ) (ht : Y < t) :
    (∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, flow (density Y) d t) = 0 := by
  let q := perturb Y
  have xp : 1 < t := by linarith
  have rx := (Real.sqrt_lt (by linarith : 0 ≤ t) (by linarith : 0 ≤ t)).2 (by nlinarith)
  have sub : Icc 1 ⌊Real.sqrt t⌋₊ ⊆ Icc 1 ⌊t⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans (Nat.floor_mono rx.le)⟩
  have h := mobiusReal q t xp.le
  rw [← sum_sdiff sub] at h
  have e : q t = operate Y q t := fixedQ Y hy t
  unfold operate at e
  rw [if_neg (not_le.mpr ht)] at e
  have key : (∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d:ℝ) / d) +
      (∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d:ℝ) / d * invSum q (t/d)) - endTerm t q = 0 := by linarith
  unfold endTerm mertens at key
  rw [Int.cast_sum,Finset.sum_div,Finset.sum_mul,←sum_add_distrib,←sum_sub_distrib] at key
  refine Eq.trans ?_ key
  apply sum_congr rfl
  intro d hd
  dsimp only [flow,density,q]
  ring


theorem cancel (Y : ℝ) (hy : 4 ≤ Y)
    (hint : ∀ a b, IntervalIntegrable (density Y) volume a b)
    (t : ℝ) (ht : Y ≤ t) : csum (density Y) t = csum (density Y) Y :=
  flatAll _ hint (by linarith : 0 < Y) (rate Y hy) t ht

open MeasureTheory Finset
theorem chooseMeas {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (i : ℝ → J) (hi : Measurable i) (g : J → ℝ → ℝ) (hg : ∀ j, Measurable (g j)) :
    Measurable fun x => g (i x) x := by
  have he : Measurable (fun v : J × ℝ => g v.1 v.2) :=
    measurable_from_prod_countable_right hg
  exact he.comp (hi.prodMk measurable_id)

theorem invMeas (q : ℝ → ℝ) (hq : Measurable q) : Measurable (invSum q) := by
  apply chooseMeas (fun t : ℝ => ⌊t⌋₊) measurable_id.nat_floor
    (fun j t => ∑ k ∈ Icc 1 j, q (t/k) / k)
  intro j
  apply Finset.measurable_fun_sum
  intro k _
  exact (hq.comp (measurable_id.div measurable_const)).div measurable_const

theorem opMeas (Y : ℝ) (q : ℝ → ℝ) (hq : Measurable q) : Measurable (operate Y q) := by
  have mi := invMeas q hq
  have ms : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have m1 : Measurable (fun t : ℝ => (mertens (Real.sqrt t) : ℝ)) :=
    (measurable_of_countable (fun j : ℕ => ((∑ d ∈ Icc 1 j, moebius d : ℤ) : ℝ))).comp ms.nat_floor
  have m2 : Measurable (fun t : ℝ => ∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d : ℝ) / d) :=
    (measurable_of_countable (fun j : ℕ => ∑ d ∈ Icc 1 j, (moebius d : ℝ) / d)).comp ms.nat_floor
  have m3 : Measurable (fun t => endTerm t q) := by
    exact (m1.div (measurable_const.mul ms)).mul (measurable_const.add (mi.comp ms))
  unfold operate
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  refine Measurable.sub (Measurable.add ?_ m3) m2
  apply chooseMeas (fun t : ℝ => (⌊t⌋₊,⌊Real.sqrt t⌋₊)) (measurable_id.nat_floor.prodMk ms.nat_floor)
    (fun j t => ∑ d ∈ (Icc 1 j.1 \ Icc 1 j.2), (moebius d : ℝ) / d * invSum q (t/d))
  intro j
  apply Finset.measurable_fun_sum
  intro d _
  exact measurable_const.mul (mi.comp (measurable_id.div measurable_const))

theorem densityMeas (Y : ℝ) : Measurable (density Y) := by
  have hm (n : ℕ) : Measurable (approxQ Y n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact opMeas Y _ ih
  have hp : Measurable (perturb Y) :=
    chooseMeas (fun t => ⌈t⌉₊) measurable_id.nat_ceil (approxQ Y) hm
  exact measurable_const.add (invMeas _ hp)

theorem justOneBound (Y : ℝ) (hy : 4 ≤ Y) (lg : 4 ≤ Real.log (Y/2))
    (hs : ∀ t, Y ≤ t → |perturb Y t| ≤ 1/(Real.log t)^2) :
    (∀ t ≥ Y, csum (density Y) t = csum (density Y) Y) ∧
    (∀ n ≥ 1, weights (density Y) n ∈ Set.Icc (1/4:ℝ) (3/2)) ∧
    (∀ a b, IntervalIntegrable (density Y) volume a b) := by
  have hb (t : ℝ) (_ht : 1 ≤ t) (h : t ≤ Y) : perturb Y t = 0 := by
    rw [fixedQ Y hy t,operate,if_pos h]
  have hf (t : ℝ) : density Y t ∈ Set.Icc (1/2:ℝ) (3/2) := by
    rcases le_or_gt 1 t with h|h
    · exact positiveRecovery _ Y (by linarith) lg hb hs t h
    · norm_num [density,invSum,Nat.floor_eq_zero.mpr h, Icc_eq_empty_of_lt]
  have hi (a b : ℝ) : IntervalIntegrable (density Y) volume a b := by
    apply IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (3/2:ℝ)))
      (densityMeas Y).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ density Y x by linarith [(hf x).1]), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    exact (hf x).2
  exact ⟨cancel _ hy hi,wpos _ hi (fun t _ => hf t),hi⟩


open Finset ArithmeticFunction

def edge (a : ℕ → ℝ) (x : ℝ) := if (↑⌊x⌋₊:ℝ) = x then a ⌊x⌋₊ else 0

theorem splitExact (a : ℕ → ℝ) (x : ℝ) (hx : 1 < x) :
    (∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊, (moebius d : ℝ) *
      (weightSum a (x/d) - weightSum a (Real.sqrt x))) =
        truncated a x + edge a x := by
  let r := Real.sqrt x
  let N := Icc 1 ⌊x⌋₊
  let D := Icc 1 ⌊r⌋₊
  let J := N \ D
  have xp : 0 < x := by linarith
  have rp : 0 < r := Real.sqrt_pos.mpr xp
  have rr : r*r = x := Real.mul_self_sqrt xp.le
  have rx : r < x := (Real.sqrt_lt xp.le xp.le).mpr (by nlinarith)
  have ch (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
      n ∈ Icc 1 ⌊y⌋₊ ↔ 1 ≤ n ∧ (n:ℝ) ≤ y := by
    rw [mem_Icc]
    exact and_congr_right fun _ =>
      ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hy), Nat.le_floor⟩
  have jm (n : ℕ) : n ∈ J ↔ 1 ≤ n ∧ (n:ℝ) ≤ x ∧ r < (n:ℝ) := by
    unfold J N D
    rw [Finset.mem_sdiff,ch _ _ xp.le,ch _ _ rp.le]
    grind
  have rows (d : ℕ) (hd : d ∈ D) :
      (moebius d : ℝ) * (weightSum a (x/d) - weightSum a r) =
      ∑ n ∈ J, if (n:ℝ)*d ≤ x then a n * (moebius d : ℝ) else 0 := by
    have dl := (ch _ _ rp.le).mp hd
    have dp : (0:ℝ) < d := by exact_mod_cast dl.1
    have sub : D ⊆ Icc 1 ⌊x/d⌋₊ := by
      intro m hm
      have h := (ch _ _ rp.le).mp hm
      exact (ch _ _ (div_nonneg xp.le dp.le)).mpr ⟨h.1, (le_div_iff₀ dp).mpr
        ((mul_le_mul h.2 dl.2 dp.le rp.le).trans rr.le)⟩
    have s : J.filter (fun n : ℕ => (n:ℝ)*d ≤ x) = (Icc 1 ⌊x/d⌋₊ \ D) := by
      have le : x/(d:ℝ) ≤ x := div_le_self xp.le (by exact_mod_cast dl.1)
      ext n
      rw [mem_filter, jm,Finset.mem_sdiff,ch _ _ (div_nonneg xp.le dp.le)]
      unfold D
      rw [ch _ _ rp.le, ← le_div_iff₀ dp]
      grind
    rw [← sum_filter,s,← sum_mul,weightSum,weightSum,← sum_sdiff sub,add_sub_cancel_right,mul_comm]
  have columns (n : ℕ) (hn : n ∈ J) :
      (∑ d ∈ D, if (n:ℝ)*d ≤ x then a n * (moebius d : ℝ) else 0) =
      a n * (mertens (x/n) : ℝ) := by
    obtain ⟨l,_,h⟩ := (jm _).mp hn
    have np := rp.trans h
    have u : x/n ≤ r := (div_le_iff₀ np).mpr (rr.symm.le.trans
      (mul_le_mul_of_nonneg_left h.le rp.le))
    have s : D.filter (fun d : ℕ => (n:ℝ)*d ≤ x) = Icc 1 ⌊x/n⌋₊ := by
      ext d
      unfold D
      rw [mem_filter,ch _ _ rp.le,ch _ _ (div_nonneg xp.le np.le),mul_comm (n:ℝ),← le_div_iff₀ np]
      grind
    rw [←sum_filter,s,←mul_sum,mertens,Int.cast_sum]
  let f := fun n : ℕ => a n * (mertens (x/n) : ℝ)
  have step : (∑ d ∈ D, (moebius d : ℝ) * (weightSum a (x/d) - weightSum a r)) =
      ∑ n ∈ J, f n := by
    rw [sum_congr rfl rows,sum_comm]
    exact sum_congr rfl columns
  have bot : J.filter (fun n : ℕ => (n:ℝ) < x) =
      N.filter (fun n : ℕ => r < (n:ℝ) ∧ (n:ℝ) < x) := by
    ext n
    unfold N
    rw [mem_filter,jm,mem_filter,ch _ _ xp.le]
    tauto
  have top : J.filter (fun n : ℕ => ¬(n:ℝ) < x) =
      if (↑⌊x⌋₊:ℝ) = x then {⌊x⌋₊} else ∅ := by
    ext n
    rw [mem_filter,jm]
    have lb : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
    have uniq : (n:ℝ) = x → ⌊x⌋₊ = n := fun e => by rw [←e,Nat.floor_natCast]
    split <;> simp only [mem_singleton,notMem_empty] <;> grind
  refine step.trans ?_
  rw [← sum_filter_add_sum_filter_not J (fun n : ℕ => (n:ℝ) < x) f,bot,top]
  apply congrArg (fun z => truncated a x + z)
  unfold edge
  split
  · rename_i eq
    simp [f,eq,div_self xp.ne',mertens]
  · simp

open Finset MeasureTheory ArithmeticFunction

theorem errIdentity (f : ℝ → ℝ) (x : ℝ) (hx : 1 < x) :
    truncated (weights f) x + edge (weights f) x =
     csum f x + err (weights f) (prim f) x -
       (mertens (Real.sqrt x) : ℝ) * (weightSum (weights f) (Real.sqrt x) - prim f (Real.sqrt x)) := by
  rw [← splitExact _ _ hx]
  unfold csum err mertens
  rw [Int.cast_sum,Finset.sum_mul,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold potential
  ring

theorem diffbound (f : ℝ → ℝ) (hint : ∀ a b, IntervalIntegrable f volume a b)
    (hf : ∀ t, 1 ≤ t → f t ∈ Set.Icc (1/2:ℝ) (3/2)) (t : ℝ) (ht : 1 ≤ t) :
    |weightSum (weights f) t - prim f t| ≤ 3/4 := by
  let v := (↑⌊t⌋₊:ℝ) + 1/2
  have one : 1 ≤ (↑⌊t⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using ht : (↑(1:ℕ):ℝ) ≤ t))
  have e : ∀ u ∈ Set.uIoc t v, ‖f u‖ ≤ 3/2 := by
    intro u hu
    have r := (Set.uIoc_subset_uIcc hu).1
    have low : 1 ≤ u := (le_min ht (show 1 ≤ v by unfold v; linarith)).trans r
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hf _ low).1] : 0 ≤ f u)]
    exact (hf u low).2
  have b := intervalIntegral.norm_integral_le_of_norm_le_const e
  rw [wsum _ _ ht,prim,prim,intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  rw [Real.norm_eq_abs] at b
  apply b.trans
  have h : |v-t| ≤ 1/2 := by
    unfold v
    have h1 := Nat.floor_le (show 0 ≤ t by linarith)
    have h2 := Nat.lt_floor_add_one t
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem cleanEstimate (Y : ℝ) (hy : 4 ≤ Y) (lg : 4 ≤ Real.log (Y/2))
    (hs : ∀ t, Y ≤ t → |perturb Y t| ≤ 1/(Real.log t)^2)
    (V : ℝ → ℝ) (hV : Monotone V)
    (hvar : ∀ a b : ℝ, 1 ≤ a → a ≤ b → |density Y b - density Y a| ≤ V b - V a)
    (x H : ℝ) (hx : Y ≤ x) (hH : 0 ≤ H)
    (hp : ∀ i ≤ ⌊Real.sqrt x⌋₊, |pre (saw x) i| ≤ H) :
    |truncated (weights (density Y)) x| ≤
      |csum (density Y) Y| + ((H + 1/2) * (V (x+1) - V 1) + H * (3/2)) +
      |(mertens (Real.sqrt x) : ℝ)| * (3/4) + 3/2 := by
  have hb (t : ℝ) (_ht : 1 ≤ t) (h : t ≤ Y) : perturb Y t = 0 := by
    rw [fixedQ Y hy t,operate,if_pos h]
  have hf (t : ℝ) (h : 1 ≤ t) : density Y t ∈ Set.Icc (1/2:ℝ) (3/2) :=
    positiveRecovery _ Y (by linarith) lg hb hs t h
  have xp : 1 < x := by linarith
  obtain ⟨hc,hw,hi⟩ := justOneBound Y hy lg hs
  have eh := errIdentity (density Y) x xp
  rw [hc x hx] at eh
  have he : |edge (weights (density Y)) x| ≤ 3/2 := by
    unfold edge
    split
    · have f := hw _ (show 1 ≤ ⌊x⌋₊ from Nat.le_floor (by simpa using xp.le))
      rw [abs_le]
      exact ⟨by linarith [f.1],f.2⟩
    · norm_num
  rw [eq_sub_of_add_eq eh]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ he
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl
    (rounding _ _ hi hf hV hvar x H xp.le hH hp))) ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (diffbound _ hi hf _ (by simpa using Real.sqrt_le_sqrt xp.le)) (abs_nonneg _)



theorem growth (a : ℕ → ℝ) (ha : ∀ n ≥ 1, a n ∈ Set.Icc (1/4:ℝ) (3/2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * Real.sqrt x / Real.log x ≤ weightSum a x := by
  refine ⟨1/8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hl
  change 1 ≤ Real.log x at hl
  have hs : Real.sqrt x ≤ x :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have e : (∑ n ∈ Icc 1 ⌊x⌋₊, (1/4:ℝ)) ≤ weightSum a x :=
    sum_le_sum (fun n hn => (ha n (mem_Icc.mp hn).1).1)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel] at e
  refine le_trans (div_le_self (by positivity) hl) ?_
  linarith [Nat.lt_floor_add_one x]


theorem fourInputs (Y : ℝ) (hy : 4 ≤ Y) (lg : 4 ≤ Real.log (Y/2))
    (hs : ∀ t, Y ≤ t → |perturb Y t| ≤ 1/(Real.log t)^2)
    (V : ℝ → ℝ) (hV : Monotone V)
    (hvar : ∀ a b : ℝ, 1 ≤ a → a ≤ b → |density Y b - density Y a| ≤ V b - V a)
    (vs : ∀ᶠ x : ℝ in atTop, V (x+1) - V 1 ≤ x ^ (0.001:ℝ))
    (sawBound : ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊, |pre (saw x) i| ≤ x ^ (0.495:ℝ))
    (p : ℝ) (pl : 0.496 ≤ p) (pr : p < zeroSupremum)
    (mb : ∀ᶠ x : ℝ in atTop, |(mertens (Real.sqrt x):ℝ)| ≤ x ^ p) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) := by
  let a := weights (density Y)
  have hw : ∀ n ≥ 1, a n ∈ Set.Icc (1/4:ℝ) (3/2) := (justOneBound Y hy lg hs).2.1
  have pos (n : ℕ) : 0 ≤ a n := by
    cases n with
    | zero => simp [a,weights]
    | succ n => linarith [(hw (n+1) (by omega)).1]
  let K := |csum (density Y) Y| + 6
  have up : ∀ᶠ x : ℝ in atTop, |truncated a x| ≤ K * x ^ p := by
    filter_upwards [eventually_ge_atTop Y,vs,sawBound,mb] with x hx hv hq hm
    have hx1 : 1 ≤ x := by linarith
    have xp : 0 < x := by linarith
    have hh : 0 ≤ x ^ (0.495:ℝ) := by positivity
    have e := cleanEstimate Y hy lg hs V hV hvar x _ hx hh hq
    apply e.trans
    have mulv := mul_le_mul_of_nonneg_left hv (show 0 ≤ x ^ (0.495:ℝ) + 1/2 by linarith)
    have prod : x ^ (0.495:ℝ) * x ^ (0.001:ℝ) ≤ x ^ p := by
      rw [← Real.rpow_add xp]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have s1 := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.495:ℝ) ≤ p by linarith)
    have s2 := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.001:ℝ) ≤ p by linarith)
    have s3 := Real.rpow_le_rpow_of_exponent_le hx1 (show (0:ℝ) ≤ p by linarith)
    rw [Real.rpow_zero] at s3
    have s4 := le_mul_of_one_le_right (abs_nonneg (csum (density Y) Y)) s3
    unfold K
    linarith only [mulv,prod,s1,s2,s3,s4,hm]
  intro claim
  let ε := (zeroSupremum - p)/2
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨C,cpos,low⟩ := claim a pos (growth a hw) ε ep
  have bt : ∀ᶠ x : ℝ in atTop, K/C < x ^ ε :=
    (tendsto_rpow_atTop ep).eventually (eventually_gt_atTop _)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (up.and bt)
  obtain ⟨x,hx,x1,contra⟩ := low X
  obtain ⟨hup,hbt⟩ := hX x hx
  have xp : 0 < x := by linarith
  have lt := mul_lt_mul_of_pos_right ((div_lt_iff₀ cpos).mp hbt) (Real.rpow_pos_of_pos xp p)
  rw [show zeroSupremum - ε = ε + p by unfold ε; ring,Real.rpow_add xp] at contra
  linarith only [lt,hup,contra]

open Finset ArithmeticFunction

def TV (f : ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ x, |f x| ≤ C) ∧ ∃ v : ℝ → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ C) ∧
    ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x

def BVto (f : ℝ → ℝ) (R C : ℝ) : Prop :=
  ∃ g, TV g C ∧ ∀ x, 1 ≤ x → x ≤ R → g x = f x

variable {f g : ℝ → ℝ} {A B : ℝ}
theorem TV.nonneg (h : TV f A) : 0 ≤ A := (abs_nonneg _).trans (h.1 0)
theorem TV.widen (h : TV f A) (le : A ≤ B) : TV f B := by
  obtain ⟨fb,v,vb,inc⟩ := h
  exact ⟨fun x => (fb x).trans le,v,fun x => ⟨(vb x).1,(vb x).2.trans le⟩,inc⟩
theorem TV.fixed (a : ℝ) : TV (fun _ => a) |a| := by
  refine ⟨fun _ => le_rfl,fun _ => 0,fun _ => ⟨le_rfl, abs_nonneg _⟩,?_⟩
  simp
theorem TV.up (h : Monotone f) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : TV f 1 := by
  refine ⟨fun t => (abs_of_nonneg (hb t).1).le.trans (hb t).2, f, hb, ?_⟩
  intro x y hxy
  exact (abs_of_nonneg (sub_nonneg.mpr (h hxy))).le
theorem TV.down (h : Antitone f) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : TV f 1 := by
  refine ⟨fun t => (abs_of_nonneg (hb t).1).le.trans (hb t).2,fun t => 1 - f t,
    fun t => ⟨by linarith [(hb t).2],by linarith [(hb t).1]⟩, ?_⟩
  intro x y hxy
  rw [abs_of_nonpos (sub_nonpos.mpr (h hxy))]
  linarith
theorem TV.comp (h : TV f A) (hm : Monotone g) : TV (fun x => f (g x)) A := by
  obtain ⟨fb,v,vb,inc⟩ := h
  exact ⟨fun t => fb _,fun t => v (g t),fun _ => vb _,fun _ _ he => inc _ _ (hm he)⟩
theorem TV.add (h : TV f A) (k : TV g B) : TV (fun x => f x + g x) (A+B) := by
  obtain ⟨fb,v,vb,inc⟩ := h
  obtain ⟨gb,w,wb,jnc⟩ := k
  refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (fb x) (gb x)),fun t => v t + w t,
    fun t => ⟨add_nonneg (vb _).1 (wb _).1, add_le_add (vb _).2 (wb _).2⟩,?_⟩
  intro a b e
  rw [add_sub_add_comm,add_sub_add_comm (v b)]
  exact (abs_add_le _ _).trans (add_le_add (inc a b e) (jnc a b e))
theorem TV.scale (h : TV f A) (c : ℝ) : TV (fun x => c * f x) (|c| * A) := by
  obtain ⟨fb,v,vb,inc⟩ := h
  refine ⟨fun x => ?_,fun t => |c| * v t,fun t => ⟨mul_nonneg (abs_nonneg _) (vb _).1,
       mul_le_mul_of_nonneg_left (vb _).2 (abs_nonneg _)⟩,?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (fb x) (abs_nonneg _)
  · intro a b e
    rw [← mul_sub,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (inc _ _ e) (abs_nonneg _)
theorem TV.mul (h : TV f A) (k : TV g B) : TV (fun x => f x * g x) (2*A*B) := by
  have ap := h.nonneg
  have bp := k.nonneg
  obtain ⟨fb,v,vb,inc⟩ := h
  obtain ⟨gb,w,wb,jnc⟩ := k
  refine ⟨fun x => ?_,fun t => B * v t + A * w t,fun t => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (fb _) (gb _) (abs_nonneg _) ap).trans (by nlinarith)
  · exact ⟨add_nonneg (mul_nonneg bp (vb t).1) (mul_nonneg ap (wb t).1),
      by nlinarith [mul_le_mul_of_nonneg_left (vb t).2 bp,mul_le_mul_of_nonneg_left (wb t).2 ap]⟩
  · intro a b e
    rw [show f b * g b - f a * g a = (f b - f a)*g b + f a * (g b - g a) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul (inc _ _ e) (gb b) (abs_nonneg _) ((abs_nonneg _).trans (inc _ _ e)),
      mul_le_mul (fb a) (jnc _ _ e) (abs_nonneg _) ap]

theorem TV.sum (S : Finset ℕ) (u : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (h : ∀ d ∈ S, TV (u d) (c d)) :
    TV (fun x => ∑ d ∈ S, u d x) (∑ d ∈ S, c d) := by
  induction S using Finset.induction_on with
  | empty => simpa using TV.fixed 0
  | @insert d S he ih =>
    simp only [sum_insert he]
    exact (h d (mem_insert_self _ _)).add
      (ih fun a ha => h a (mem_insert_of_mem ha))

def gate (s t : ℝ) := if s ≤ t then (1:ℝ) else 0
def beyond (s t : ℝ) := if t ≤ s then (0:ℝ) else 1
def before (s t : ℝ) := if s ≤ t then (0:ℝ) else 1

theorem TV.gateT (s : ℝ) : TV (gate s) 1 := by
  apply TV.up
  · intro x y e; unfold gate; split_ifs <;> linarith
  · intro t; unfold gate; split <;> norm_num
theorem TV.beyondT (s : ℝ) : TV (beyond s) 1 := by
  apply TV.up
  · intro x y e; unfold beyond; split_ifs <;> linarith
  · intro t; unfold beyond; split <;> norm_num
theorem TV.beforeT (s : ℝ) : TV (before s) 1 := by
  apply TV.down
  · intro x y e; unfold before; split_ifs <;> linarith
  · intro t; unfold before; split <;> norm_num

def hh (R : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊R⌋₊, 1 / (k : ℝ)
theorem hhpos (R : ℝ) : 0 ≤ hh R := by unfold hh; positivity
theorem hlog (R : ℝ) (hr : 1 ≤ R) : hh R ≤ 1 + Real.log R := by
  have hr' : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa)
  have f : (0:ℝ) < ⌊R⌋₊ := by exact_mod_cast hr'
  have eq : hh R = (harmonic ⌊R⌋₊ : ℝ) := by
    unfold hh
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [eq]
  exact (harmonic_le_one_add_log _).trans (by gcongr; exact Nat.floor_le (by linarith))

theorem invBound {R : ℝ} (h : BVto f R A) : BVto (invSum f) R (2*A*hh R) := by
  obtain ⟨g,k,e⟩ := h
  let u (d : ℕ) (x : ℝ) := (1/(d:ℝ)) * (gate d x * g (x/d))
  have t (d : ℕ) (_ : d ∈ Icc 1 ⌊R⌋₊) : TV (u d) (2*A*(1/(d:ℝ))) := by
    have m : Monotone (fun x : ℝ => x/d) := fun _ _ h => div_le_div_of_nonneg_right h (by positivity)
    exact (((TV.gateT d).mul (k.comp m)).scale (1/(d:ℝ))).widen (by
      rw [abs_of_nonneg (show 0 ≤ 1 / (d:ℝ) by positivity)]
      exact le_of_eq (by ring))
  unfold hh
  rw [mul_sum]
  refine ⟨_,TV.sum _ u _ t,?_⟩
  intro x hx hxr
  let S := Icc 1 ⌊R⌋₊
  have sel : S.filter (fun d : ℕ => (d:ℝ) ≤ x) = Icc 1 ⌊x⌋₊ := by
    ext d
    simp only [S,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.1.1,Nat.le_floor h.2⟩,fun h =>
      ⟨⟨h.1,h.2.trans (Nat.floor_mono hxr)⟩,(Nat.cast_le.mpr h.2).trans (Nat.floor_le (by linarith))⟩⟩
  have equiv (d : ℕ) (hd : d ∈ S) :
      u d x = if (d:ℝ) ≤ x then f (x/d)/d else 0 := by
    have dl : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    unfold u gate
    split
    · rename_i hdx
      rw [e _ ((le_div_iff₀ (by linarith : (0:ℝ) < d)).mpr (by linarith))
        ((div_le_self (by linarith) dl).trans hxr)]
      ring
    · simp
  rw [sum_congr rfl equiv,← sum_filter,sel]
  rfl

def ratioAt (d t : ℝ) : ℝ := d / max d t
theorem TV.ratioT (d : ℝ) (hd : 0 < d) : TV (ratioAt d) 1 := by
  apply TV.down
  · intro x y e
    exact div_le_div_of_nonneg_left hd.le (hd.trans_le (le_max_left _ _)) (max_le_max le_rfl e)
  · intro t
    have p := hd.trans_le (le_max_left d t)
    exact ⟨div_nonneg hd.le p.le,(div_le_one p).mpr (le_max_left _ _)⟩

def chunk (g : ℝ → ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (moebius d : ℝ)/d * ((gate d t * before d (Real.sqrt t)) * g (t/d) +
    gate d (Real.sqrt t) * (1/2 * (ratioAt d (Real.sqrt t) * (1 + g (Real.sqrt t))) + (-1)))

theorem chunkCost (h : TV g A) (ha : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) :
    TV (chunk g d) (16*A*(1/(d:ℝ))) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have m : Monotone (fun x : ℝ => x/d) := fun _ _ e => div_le_div_of_nonneg_right e dp.le
  have s : Monotone Real.sqrt := fun _ _ e => Real.sqrt_le_sqrt e
  have h1 := ((TV.gateT d).mul ((TV.beforeT d).comp s)).mul (h.comp m)
  have h2 := (((TV.ratioT d dp).mul ((TV.fixed 1).add h)).comp s).scale (1/2)
  have h3 := ((TV.gateT d).comp s).mul (h2.add (TV.fixed (-1)))
  apply ((h1.add h3).scale ((moebius d:ℝ)/d)).widen
  have mu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  rw [abs_div,abs_of_pos dp,mul_comm (16*A)]
  refine mul_le_mul (div_le_div_of_nonneg_right mu dp.le) ?_ (h1.add h3).nonneg (by positivity)
  norm_num
  linarith

theorem chunkEq {q : ℝ → ℝ} {R : ℝ}
    (e : ∀ x, 1 ≤ x → x ≤ Real.sqrt R → g x = invSum q x)
    (t : ℝ) (hl : 1 ≤ t) (hu : t ≤ R) (d : ℕ) (hd : 1 ≤ d) :
    chunk g d t = (if (d:ℝ) ≤ t ∧ ¬ (d:ℝ) ≤ Real.sqrt t
      then (moebius d:ℝ)/d * invSum q (t/d) else 0) +
      (if (d:ℝ) ≤ Real.sqrt t then
        (moebius d:ℝ)/(2 * Real.sqrt t) * (1 + invSum q (Real.sqrt t)) - (moebius d:ℝ)/d
      else 0) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have rp : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt hl
  have ru := Real.sqrt_le_sqrt hu
  unfold chunk gate before
  by_cases h : (d:ℝ) ≤ Real.sqrt t
  · simp only [h,not_true_eq_false,and_false,if_false,if_true,mul_zero,zero_mul,zero_add,one_mul,
      ratioAt,max_eq_right h,e _ rp ru]
    have rt : 0 < Real.sqrt t := by linarith
    field_simp
    ring
  · by_cases h' : (d:ℝ) ≤ t
    · have lo : 1 ≤ t / d := (le_div_iff₀ dp).mpr (by linarith)
      have up : t / d ≤ Real.sqrt t := by
        rw [div_le_iff₀ dp]
        exact (Real.mul_self_sqrt (by linarith : 0 ≤ t)).symm.le.trans
          (mul_le_mul_of_nonneg_left (not_le.mp h).le (Real.sqrt_nonneg _))
      simp [h,h',e _ lo (up.trans ru)]
    · simp [h,h']

theorem sumChunk {q : ℝ → ℝ} {R : ℝ}
    (e : ∀ x, 1 ≤ x → x ≤ Real.sqrt R → g x = invSum q x)
    (t : ℝ) (hl : 1 ≤ t) (hu : t ≤ R) :
    (∑ d ∈ Icc 1 ⌊R⌋₊, chunk g d t) =
      (∑ d ∈ (Icc 1 ⌊t⌋₊ \ Icc 1 ⌊Real.sqrt t⌋₊), (moebius d : ℝ)/d * invSum q (t/d)) +
        endTerm t q - ∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d:ℝ)/d := by
  have ts : Real.sqrt t ≤ t := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have ch (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
      n ∈ Icc 1 ⌊y⌋₊ ↔ 1 ≤ n ∧ (n:ℝ) ≤ y := by
    rw [mem_Icc]
    exact and_congr_right fun _ =>
      ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hy), Nat.le_floor⟩
  have sm : (Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d:ℝ) ≤ t ∧ ¬ (d:ℝ) ≤ Real.sqrt t) =
      (Icc 1 ⌊t⌋₊ \ Icc 1 ⌊Real.sqrt t⌋₊) := by
    ext d
    rw [mem_filter,Finset.mem_sdiff,ch _ R (by linarith),ch _ t (by linarith),
      ch _ _ (Real.sqrt_nonneg _)]
    grind
  have sn : (Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d:ℝ) ≤ Real.sqrt t) =
      Icc 1 ⌊Real.sqrt t⌋₊ := by
    ext d
    rw [mem_filter,ch _ R (by linarith),ch _ _ (Real.sqrt_nonneg _)]
    grind
  rw [sum_congr rfl (fun d hd => chunkEq e t hl hu d (mem_Icc.mp hd).1), sum_add_distrib,
    ← sum_filter,← sum_filter, sm,sn,sum_sub_distrib,←sum_mul,←sum_div,endTerm,mertens,
    Int.cast_sum,add_sub_assoc]

theorem nextQ {R Y : ℝ} (hY : 4 ≤ Y) (ha : 1 ≤ A)
    (h : BVto (invSum (perturb Y)) (Real.sqrt R) A) :
    BVto (perturb Y) R (32*A*hh R) := by
  obtain ⟨g,k,e⟩ := h
  have ht := TV.sum (Icc 1 ⌊R⌋₊) (chunk g) (fun d => 16*A*(1/(d:ℝ)))
    (fun d hd => chunkCost k ha d (mem_Icc.mp hd).1)
  rw [← mul_sum] at ht
  refine ⟨_,((TV.beyondT Y).mul ht).widen (show 2*1*(16*A*hh R) ≤ _ from le_of_eq (by ring)),?_⟩
  intro t hl hu
  rw [fixedQ Y hY t,operate,beyond]
  split
  · simp
  · rw [one_mul]
    exact sumChunk e t hl hu

theorem afterStep {R Y : ℝ} (hY : 4 ≤ Y) (hr : 1 ≤ R) (ha : 1 ≤ A)
    (h : BVto (invSum (perturb Y)) (Real.sqrt R) A) :
    BVto (invSum (perturb Y)) R (64*(1+Real.log R)^2*A) := by
  obtain ⟨g,hg,e⟩ := invBound (nextQ hY ha h)
  refine ⟨g,hg.widen ?_,e⟩
  have u := pow_le_pow_left₀ (hhpos R) (hlog R hr) 2
  linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ A by linarith)]

theorem withEnvelope {Y : ℝ} (hY : 4 ≤ Y) (E : ℝ → ℝ) (ep : ∀ r ≥ 1, 1 ≤ E r)
    (ev : ∀ r > Y, 64*(1+Real.log r)^2 * E (Real.sqrt r) ≤ E r) (R : ℝ) (hr : 1 ≤ R) :
    BVto (invSum (perturb Y)) R (E R) := by
  have go (n : ℕ) : ∀ r : ℝ, 1 ≤ r → r ≤ (n:ℝ) + Y →
      BVto (invSum (perturb Y)) r (E r) := by
    induction n with
    | zero =>
      intro r hl hu
      rw [Nat.cast_zero,zero_add] at hu
      refine ⟨_,(TV.fixed 0).widen (by rw [abs_zero]; linarith [ep r hl]),?_⟩
      intro t ht htr
      symm
      apply sum_eq_zero
      intro d hd
      have lo : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      have lt := (div_le_self (by linarith : 0 ≤ t) lo).trans (htr.trans hu)
      rw [fixedQ Y hY,operate,if_pos lt,zero_div]
    | succ n ih =>
      intro r hl hu
      by_cases c : r ≤ (n:ℝ)+Y
      · exact ih _ hl c
      have sr : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hl
      have su : Real.sqrt r ≤ (n:ℝ)+Y := by
        push_cast at hu
        apply (Real.sqrt_le_left (by linarith)).mpr
        nlinarith [show 4 ≤ (n:ℝ)+Y by linarith]
      obtain ⟨g,k,e⟩ := afterStep hY hl (ep _ sr) (ih _ sr su)
      exact ⟨g,k.widen (ev _ (by linarith)),e⟩
  exact go ⌈R⌉₊ R hr (by linarith [Nat.le_ceil R])


inductive Steps (f : ℝ → ℝ) : ℝ → ℝ → Prop where
  | zero (t : ℝ) : Steps f t 0
  | step {x y a : ℝ} : Steps f x a → 1 ≤ x → x ≤ y → Steps f y (a + |f y - f x|)

def accum (f : ℝ → ℝ) (x : ℝ) := sSup {a : ℝ | Steps f x a}

theorem stepsLe {R C : ℝ} (h : BVto f R C) {x a : ℝ} (s : Steps f x a)
    (hx : 1 ≤ x) (hR : x ≤ R) : a ≤ C := by
  obtain ⟨g,⟨_,v,hv,inc⟩,he⟩ := h
  suffices a ≤ v x from this.trans (hv x).2
  induction s with
  | zero t => exact (hv t).1
  | @step u w b st hl hu ih =>
    have h := inc _ _ hu
    rw [he _ hx hR,he _ hl (hu.trans hR)] at h
    linarith [ih hl (hu.trans hR)]

theorem accumControl {E : ℝ → ℝ} (h : ∀ r ≥ 1, BVto f r (E r)) :
    Monotone (accum f) ∧
    (∀ a b, 1 ≤ a → a ≤ b → |f b - f a| ≤ accum f b - accum f a) ∧
    (∀ r ≥ 1, accum f r - accum f 1 ≤ E r) := by
  have ne (t : ℝ) : {u : ℝ | Steps f t u}.Nonempty := ⟨0, Steps.zero t⟩
  have bd (t : ℝ) (ht : 1 ≤ t) : BddAbove {u : ℝ | Steps f t u} :=
    ⟨E t,fun _ hu => stepsLe (h _ ht) hu ht le_rfl⟩
  have base (t : ℝ) (ht : 1 ≤ t) : 0 ≤ accum f t := le_csSup (bd t ht) (Steps.zero t)
  have ctrl (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : |f b - f a| ≤ accum f b - accum f a := by
    rw [le_sub_comm]
    apply csSup_le (ne a)
    intro c hc
    exact le_sub_iff_add_le.mpr
      (le_csSup (bd _ (ha.trans hab)) (Steps.step hc ha hab))
  refine ⟨?_,ctrl,?_⟩
  · intro a b hab
    by_cases ha : 1 ≤ a
    · exact sub_nonneg.mp ((abs_nonneg _).trans (ctrl _ _ ha hab))
    have low (x : ℝ) (hx : ¬1 ≤ x) : accum f x = 0 := by
      apply IsGreatest.csSup_eq
      refine ⟨Steps.zero x,?_⟩
      intro y hy
      change Steps f x y at hy
      cases hy with
      | zero => exact le_rfl
      | step _ hl hu => exact (hx (hl.trans hu)).elim
    rw [low a ha]
    by_cases hb : 1 ≤ b
    · exact base b hb
    · rw [low b hb]
  · intro r hr
    apply (sub_le_self _ (base 1 le_rfl)).trans
    exact csSup_le (ne r) (fun _ hs => stepsLe (h r hr) hs hr le_rfl)

theorem slowScale :
    ∀ᶠ r : ℝ in atTop, 64*(1+Real.log r)^2 * (Real.sqrt r) ^ (0.0005:ℝ) ≤
      r ^ (0.0005:ℝ) := by
  have lg := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.000125)).def
    (show (0:ℝ) < 1/16 by norm_num)
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000125)).eventually
    (eventually_ge_atTop 16)
  filter_upwards [lg,big,eventually_ge_atTop (1:ℝ)] with r hl hb hr
  have rp : 0 < r := by linarith
  change 16 ≤ r ^ (0.000125:ℝ) at hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr),
    abs_of_nonneg (show 0 ≤ r ^ (0.000125:ℝ) by positivity)] at hl
  have a : 8*(1+Real.log r) ≤ r ^ (0.000125:ℝ) := by linarith
  have s := pow_le_pow_left₀ (by linarith [Real.log_nonneg hr]) a 2
  have u : 64*(1+Real.log r)^2 ≤ (r ^ (0.000125:ℝ))^2 := by linarith
  apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (Real.sqrt r) ^ (0.0005:ℝ))).trans
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul rp.le,←Real.rpow_natCast,←Real.rpow_mul rp.le,
    ←Real.rpow_add rp]
  norm_num

theorem smallVar :
    ∀ᶠ Y : ℝ in atTop, ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ a b, 1 ≤ a → a ≤ b → |density Y b - density Y a| ≤ V b - V a) ∧
      ∀ᶠ x : ℝ in atTop, V (x+1) - V 1 ≤ x ^ (0.001:ℝ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp slowScale
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (4:ℝ)] with Y hy hp
  have h := withEnvelope hp (fun r => r ^ (0.0005:ℝ)) (fun _ h => Real.one_le_rpow h (by norm_num))
    (fun r h => hR r (hy.trans h.le))
  obtain ⟨m,e,b⟩ := accumControl h
  refine ⟨_, m,?_,?_⟩
  · intro x y hl hu
    unfold density
    rw [add_sub_add_left_eq_sub]
    exact e _ _ hl hu
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    refine (b (x+1) (by linarith)).trans ?_
    have hx1 : 0 ≤ x := by linarith
    have le : x+1 ≤ x^2 := by nlinarith
    have p := Real.rpow_le_rpow (by linarith : 0 ≤ x+1) le (show (0:ℝ) ≤ 0.0005 by norm_num)
    exact p.trans (by rw [←Real.rpow_natCast,←Real.rpow_mul hx1]; norm_num)

def mPref (n : ℕ) := ∑ d ∈ Icc 1 n, (moebius d : ℝ)/d
def mSmall (r : ℝ) := mPref ⌊r⌋₊
def abelSum (m n : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ Ioc m n, (moebius d : ℝ)/d * f d

theorem abelCore (m n : ℕ) (h : m ≤ n) (g v : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hpre : ∀ i ≥ m, |mPref i - mPref m| ≤ B)
    (hvar : ∀ i ≥ m, |g i - g (i+1)| ≤ v i - v (i+1)) :
    |abelSum m n g - (mPref n - mPref m) * g n| ≤ B * (v m - v n) := by
  induction n, h using Nat.le_induction with
  | base => simp [abelSum]
  | succ n hn ih =>
    have h₁ : mPref (n+1) = mPref n + (moebius (n+1):ℝ)/↑(n+1) :=
      sum_Icc_succ_top (by omega) _
    have h₂ : abelSum m (n+1) g = abelSum m n g + (moebius (n+1):ℝ)/↑(n+1) * g (n+1) :=
      sum_Ioc_succ_top hn _
    have est : |(mPref n - mPref m)*(g n - g (n+1))| ≤ B*(v n - v (n+1)) := by
      rw [abs_mul]
      exact mul_le_mul (hpre _ hn) (hvar _ hn) (abs_nonneg _) hb
    rw [h₁,h₂,show abelSum m n g + (moebius (n+1):ℝ)/↑(n+1) * g (n+1) -
          (mPref n + (moebius (n+1):ℝ)/↑(n+1) - mPref m) * g (n+1) =
        (abelSum m n g - (mPref n - mPref m)*g n) + (mPref n - mPref m)*(g n - g (n+1)) by ring]
    apply (abs_add_le _ _).trans
    linarith

theorem tailCost {t : ℝ} (ht : 1 ≤ t) (h : BVto f (Real.sqrt t) A) (hb : 0 ≤ B)
    (hf : ∀ u ≥ Real.sqrt t, |mSmall u| ≤ B) :
    |(∑ d ∈ (Icc 1 ⌊t⌋₊ \ Icc 1 ⌊Real.sqrt t⌋₊), (moebius d : ℝ)/d * f (t/d))| ≤ 4*B*A := by
  obtain ⟨g,⟨hg,v,hv,inc⟩,e⟩ := h
  let m := ⌊Real.sqrt t⌋₊
  let n := ⌊t⌋₊
  let w := fun d : ℕ => t / d
  have tp : 0 ≤ t := by linarith
  have ml : 1 ≤ m := Nat.le_floor (by simpa using Real.sqrt_le_sqrt ht)
  have mn : m ≤ n := Nat.floor_mono ((Real.sqrt_le_left tp).mpr (by nlinarith))
  have pre (i : ℕ) (hi : m ≤ i) : |mPref i - mPref m| ≤ 2*B := by
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,sub_self,abs_zero]; positivity
    have lo := (Nat.floor_lt (Real.sqrt_nonneg t)).mp lt
    have hi' : |mPref i| ≤ B := by simpa [mSmall] using hf i lo.le
    exact (abs_sub _ _).trans (by linarith [show |mPref m| ≤ B from hf _ le_rfl])
  have varStep (i : ℕ) (hi : m ≤ i) :
      |g (w i) - g (w (i+1))| ≤ v (w i) - v (w (i+1)) := by
    have ip : (0:ℝ) < i := by exact_mod_cast ml.trans hi
    exact inc _ _ (div_le_div_of_nonneg_left tp ip (by push_cast; linarith))
  have est := abelCore m n mn (fun i => g (w i)) (fun i => v (w i)) (by positivity) pre varStep
  have seteq : (Icc 1 ⌊t⌋₊ \ Icc 1 ⌊Real.sqrt t⌋₊) = Ioc m n := by
    ext i
    dsimp only [m,n]
    rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc]
    omega
  have sumEq : (∑ d ∈ Ioc m n, (moebius d : ℝ)/d * f (t/d)) = abelSum m n (fun i => g (w i)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨l,u⟩ := mem_Ioc.mp hi
    have l' := (Nat.floor_lt (Real.sqrt_nonneg t)).mp l
    have ip := (Real.sqrt_nonneg t).trans_lt l'
    have lower : 1 ≤ t/i := (le_div_iff₀ ip).mpr (by
      rw [one_mul]; exact (Nat.cast_le.mpr u).trans (Nat.floor_le tp))
    have upper : t/i ≤ Real.sqrt t := (div_le_iff₀ ip).mpr
      ((Real.mul_self_sqrt tp).symm.le.trans (mul_le_mul_of_nonneg_left l'.le (Real.sqrt_nonneg _)))
    dsimp only [w]
    rw [e _ lower upper]
  rw [seteq,sumEq]
  have cost : |(mPref n - mPref m) * g (w n)| ≤ 2*B*A := by
    rw [abs_mul]; exact mul_le_mul (pre n mn) (hg _) (abs_nonneg _) (by positivity)
  have vt := mul_le_mul_of_nonneg_left (show v (w m) - v (w n) ≤ A by
    linarith [(hv (w m)).2,(hv (w n)).1]) (show 0 ≤ 2*B by positivity)
  have tri := abs_sub_le (abelSum m n (fun i => g (w i))) ((mPref n - mPref m) * g (w n)) 0
  simp only [sub_zero] at tri
  linarith

theorem qCost {Y t : ℝ} (hy : 4 ≤ Y) (ht : Y ≤ t)
    (h : BVto (invSum (perturb Y)) (Real.sqrt t) A) (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ u ≥ Real.sqrt t, |mSmall u| ≤ B)
    (hm : |(mertens (Real.sqrt t):ℝ) / Real.sqrt t| ≤ B) :
    |perturb Y t| ≤ 6 * B * A := by
  have tp : 1 ≤ t := by linarith
  have c := tailCost tp h hb hf
  have e : |endTerm t (perturb Y)| ≤ B*A := by
    obtain ⟨g,hg,eq⟩ := h
    have sr : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt tp
    have eq' := eq _ sr le_rfl
    have v : |1 + invSum (perturb Y) (Real.sqrt t)| ≤ 2*A := by
      rw [←eq']
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hg.1 (Real.sqrt t)])
    rw [endTerm,show (mertens (Real.sqrt t):ℝ) / (2 * Real.sqrt t) =
        (mertens (Real.sqrt t):ℝ) / Real.sqrt t / 2 by ring,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2)) v (abs_nonneg _)
      (by positivity)).trans (by linarith)
  have last : |(∑ d ∈ Icc 1 ⌊Real.sqrt t⌋₊, (moebius d:ℝ)/d)| ≤ B := hf _ le_rfl
  rw [fixedQ Y hy t, operate]
  split
  · rw [abs_zero]
    have ap : 0 ≤ A := by linarith
    positivity
  · apply (abs_sub _ _).trans
    exact (add_le_add ((abs_add_le _ _).trans (add_le_add c e)) last).trans
      (by nlinarith)

def rootLog (r : ℝ) := Real.sqrt (Real.log r)
def budget (a r : ℝ) := Real.exp (a * rootLog r)

theorem rootLarge : Tendsto rootLog atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop

theorem rootChange {r : ℝ} (hr : 1 ≤ r) :
    rootLog r / 2 ≤ rootLog (Real.sqrt r) ∧ rootLog (Real.sqrt r) ≤ 3/4 * rootLog r := by
  have lg := Real.log_nonneg hr
  unfold rootLog
  rw [Real.log_sqrt (by linarith : 0 ≤ r)]
  have s := Real.sq_sqrt lg
  have p := Real.sqrt_nonneg (Real.log r)
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith
  · apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith

theorem polyDom {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, 256*u^4 ≤ Real.exp (a*u) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (256/(a/5)^5)] with u hu h
  have up : 0 < u := by linarith
  have one : 256 ≤ u * (a/5)^5 := (div_le_iff₀ (by positivity)).mp h
  have e : a/5*u ≤ Real.exp (a/5*u) := by linarith [Real.add_one_le_exp (a/5*u)]
  calc
    _ ≤ (u * (a/5)^5) * u^4 := mul_le_mul_of_nonneg_right one (by positivity)
    _ = (a/5*u)^5 := by ring
    _ ≤ Real.exp (a/5*u)^5 := pow_le_pow_left₀ (by positivity) e 5
    _ = _ := by rw [←Real.exp_nat_mul]; push_cast; congr 1; ring

theorem budgetSlow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, 64 * (1 + Real.log r)^2 * budget a (Real.sqrt r) ≤ budget a r ∧
      6 * (Real.log r)^2 ≤ budget a (Real.sqrt r) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℝ), rootLarge.eventually (polyDom (show 0 < a/4 by linarith))]
    with r hr hr1 h
  have z : (rootLog r)^2 = Real.log r := Real.sq_sqrt (Real.log_nonneg hr1)
  have u : 256 * Real.log r ^ 2 ≤ Real.exp (a/4*rootLog r) := by
    rwa [←z,←pow_mul]
  obtain ⟨left,right⟩ := rootChange hr1
  constructor
  · have v : 64 * (1 + Real.log r)^2 ≤ Real.exp (a/4 * rootLog r) := by nlinarith
    apply (mul_le_mul_of_nonneg_right v (Real.exp_pos _).le).trans
    unfold budget
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  · have v : 6 * (Real.log r)^2 ≤ Real.exp (a/4 * rootLog r) := by nlinarith
    apply v.trans
    rw [budget,Real.exp_le_exp]
    have z' : 0 ≤ rootLog r := Real.sqrt_nonneg _
    nlinarith

def MobiusDecay : Prop := ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℝ in atTop,
    |mSmall u| ≤ 1/(budget a u)^2 ∧ |(mertens u : ℝ)/u| ≤ 1/(budget a u)^2

theorem smallCorrection (hm : MobiusDecay) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ≥ Y, |perturb Y t| ≤ 1/(Real.log t)^2 := by
  obtain ⟨a,ha,hm⟩ := hm
  obtain ⟨U,hU⟩ := eventually_atTop.mp hm
  obtain ⟨L,hL⟩ := eventually_atTop.mp (budgetSlow ha)
  have bg (r : ℝ) (_ : 1 ≤ r) : 1 ≤ budget a r :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (4:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop U)] with Y hl hy hu
  have h := withEnvelope hy _ bg (fun r hr => (hL _ (hl.trans hr.le)).1)
  intro t ht
  have tp : 1 < t := by linarith
  have logp := Real.log_pos tp
  have rp : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt tp.le
  have ru : U ≤ Real.sqrt t := le_trans hu (Real.sqrt_le_sqrt ht)
  have bp := (show (0:ℝ) < 1 by norm_num).trans_le (bg _ rp)
  have m (u : ℝ) (le : Real.sqrt t ≤ u) : |mSmall u| ≤ 1/(budget a (Real.sqrt t))^2 := by
    apply (hU u (ru.trans le)).1.trans
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ bp.le
    unfold budget rootLog
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) le)) ha.le
  have cost := qCost hy ht (h _ rp) (bg _ rp) (by positivity) m (hU _ ru).2
  apply cost.trans
  have aux := (hL t (hl.trans ht)).2
  field_simp
  nlinarith

def Zeros : Set ℝ :=
  {r : ℝ | ∃ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ r = s.re}

def RHStrip : Prop := ∀ r ∈ Zeros, r = (1/2:ℝ)
def ClassicalZeta : Prop := Zeros.Nonempty ∧ (∀ r ∈ Zeros, 1-r ∈ Zeros) ∧
  (RHStrip → ∀ᶠ y : ℝ in atTop, |(mertens y : ℝ)| ≤ y ^ (0.75:ℝ))

theorem easyM (y : ℝ) (hy : 0 ≤ y) : |(mertens y : ℝ)| ≤ y := by
  unfold mertens
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cap : ∀ n : ℕ, |(moebius n : ℝ)| ≤ 1 := by
    intro n; exact_mod_cast (abs_moebius_le_one (n:=n))
  apply (sum_le_sum (fun n _ => cap n)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
  exact Nat.floor_le hy

theorem endpoint (h : ClassicalZeta) :
    ∃ p : ℝ, 0.496 ≤ p ∧ p < zeroSupremum ∧
      ∀ᶠ x : ℝ in atTop, |(mertens (Real.sqrt x):ℝ)| ≤ x ^ p := by
  rcases lt_or_ge (1/2:ℝ) zeroSupremum with wide|narrow
  · refine ⟨1/2, by norm_num, wide, ?_⟩
    exact Eventually.of_forall fun x =>
      (easyM _ (Real.sqrt_nonneg x)).trans (Real.sqrt_eq_rpow x).le
  have hi : BddAbove Zeros := by
    refine ⟨1,?_⟩
    rintro r ⟨s,_,_,up,rfl⟩
    exact up.le
  have up (r : ℝ) (h : r ∈ Zeros) : r ≤ zeroSupremum := le_csSup hi h
  have rh : RHStrip := by
    intro r hr
    linarith [up r hr,up _ (h.2.1 _ hr)]
  obtain ⟨r,hr⟩ := h.1
  have lb := up r hr
  rw [rh _ hr] at lb
  refine ⟨0.496,le_rfl,by linarith,?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (h.2.2 rh),eventually_ge_atTop (1:ℝ)]
    with x hx hx1
  change |(mertens (Real.sqrt x):ℝ)| ≤ (Real.sqrt x) ^ (0.75:ℝ) at hx
  apply hx.trans
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by linarith : 0 ≤ x)]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

def sineWave (h : ℕ) (u : ℝ) : ℝ := Real.sin (2*Real.pi*h*u)
def cosineWave (h : ℕ) (u : ℝ) : ℝ := Real.cos (2*Real.pi*h*u)
def saw0 (u : ℝ) := (↑⌊u⌋₊ : ℝ) + 1/2 - u

def VaalerApprox : Prop := ∀ J : ℕ, 1 ≤ J → ∃ a b : ℕ → ℝ,
    (∀ h ∈ Icc 1 J, |a h| ≤ 2 ∧ |b h| ≤ 1) ∧
    ∀ t ≥ 0, |saw0 t - ∑ h ∈ Icc 1 J, a h * sineWave h t| ≤
      1/((J:ℝ)+1) + ∑ h ∈ Icc 1 J, b h * cosineWave h t

def waveSums (x : ℝ) (i h : ℕ) (K : ℝ) : Prop :=
    |(∑ d ∈ Icc 1 i, (moebius d:ℝ) * sineWave h (x/d))| ≤ K ∧
    |(∑ d ∈ Icc 1 i, cosineWave h (x/d))| ≤ K

def ReciprocalEstimate : Prop := ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊,
    ∀ h ∈ Icc 1 ⌊x ^ (0.00625:ℝ)⌋₊, waveSums x i h (x ^ (0.488:ℝ))

theorem combineWaves (V : VaalerApprox) (J : ℕ) (hj : 1 ≤ J) (x K : ℝ)
    (hx : 0 ≤ x) (i : ℕ) (hw : ∀ h ∈ Icc 1 J, waveSums x i h K) :
    |pre (saw x) i| ≤ i/((J:ℝ)+1) + 3 * J * K := by
  obtain ⟨a,b,hc,hv⟩ := V J hj
  let D := Icc 1 i
  let F := Icc 1 J
  let s := fun d : ℕ => (moebius d:ℝ) * (∑ h ∈ F, a h * sineWave h (x/d))
  let e := fun d : ℕ => 1/((J:ℝ)+1) + ∑ h ∈ F, b h * cosineWave h (x/d)
  have one (d : ℕ) : |saw x d - s d| ≤ e d := by
    have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    change |(moebius d:ℝ) * saw0 (x/d) - (moebius d:ℝ) * _| ≤ _
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hv _ (by positivity))
  have sinCut : |∑ d ∈ D, s d| ≤ J * (2*K) := by
    have eq : (∑ d ∈ D, s d) = ∑ h ∈ F, a h *
        (∑ d ∈ D, (moebius d:ℝ) * sineWave h (x/d)) := by
      unfold s
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro d _
      ring
    rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have val : (∑ _h ∈ F, 2*K) = (J:ℝ)*(2*K) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    rw [←val]
    apply sum_le_sum
    intro h hh
    rw [abs_mul]
    exact mul_le_mul (hc h hh).1 (hw h hh).1 (abs_nonneg _) (by norm_num)
  have cosCut : (∑ d ∈ D, e d) ≤ i/((J:ℝ)+1) + J*K := by
    unfold e
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
      ←mul_div_assoc,mul_one,sum_comm]
    apply add_le_add le_rfl
    have val : (∑ _h ∈ F, K) = (J:ℝ)*K := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    rw [←val]
    apply sum_le_sum
    intro h hh
    rw [←mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc h hh).2).trans (hw h hh).2
  have rem : |pre (saw x) i - ∑ d ∈ D, s d| ≤ (∑ d ∈ D, e d) := by
    change |(∑ d ∈ D, saw x d) - _| ≤ _
    rw [←sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => one d)
  have tri := abs_sub_le (pre (saw x) i) (∑ d ∈ D, s d) 0
  simp only [sub_zero] at tri
  linarith

theorem uniformSaw (V : VaalerApprox) (R : ReciprocalEstimate) :
    ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊, |pre (saw x) i| ≤ x ^ (0.495:ℝ) := by
  have big := (tendsto_rpow_atTop (show (0:ℝ) < 0.00075 by norm_num)).eventually
      (eventually_ge_atTop 4)
  filter_upwards [R,big,eventually_ge_atTop (1:ℝ)] with x hr hb hx
  have xp : 0 < x := by linarith
  let J := ⌊x ^ (0.00625:ℝ)⌋₊
  have up : (J:ℝ) ≤ x ^ (0.00625:ℝ) := Nat.floor_le (by positivity)
  have lo : x ^ (0.00625:ℝ) < (J:ℝ) + 1 := Nat.lt_floor_add_one _
  have jp : 1 ≤ J := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.00625))
  intro i hi
  have ip : (i:ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have a : (i:ℝ)/(J+1:ℝ) ≤ x ^ (0.49425:ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < J+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_left lo.le (by positivity))
    rw [←Real.rpow_add xp]
    rw [Real.sqrt_eq_rpow] at ip
    exact ip.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have b : (J:ℝ)*x ^ (0.488:ℝ) ≤ x ^ (0.49425:ℝ) := by
    exact (mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ x ^ (0.488:ℝ))).trans
      (by rw [←Real.rpow_add xp]; norm_num)
  change 4 ≤ x ^ (0.00075:ℝ) at hb
  have c : 4 * x ^ (0.49425:ℝ) ≤ x ^ (0.495:ℝ) := by
    apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x ^ (0.49425:ℝ))).trans
    rw [←Real.rpow_add xp]
    norm_num
  apply (combineWaves V J jp x _ xp.le i (hr i hi)).trans
  linarith only [a,b,c]

open Finset ArithmeticFunction
theorem mobiusSplit (L : ArithmeticFunction ℤ) :
    moebius = L + L - L * L * (↑zeta : ArithmeticFunction ℤ) +
      (moebius - L) * ((moebius - L) * (↑zeta : ArithmeticFunction ℤ)) := by
  rw [sub_mul moebius L (↑zeta : ArithmeticFunction ℤ),moebius_mul_coe_zeta]
  have e : moebius * (L * (↑zeta : ArithmeticFunction ℤ)) = L := by
    rw [mul_left_comm,moebius_mul_coe_zeta,mul_one]
  rw [sub_mul,mul_sub,mul_sub,e]
  ring

theorem sqEnergy (S T : Finset ℕ) (u : ℕ → ℕ → ℂ) :
    (↑(∑ m ∈ S, ‖∑ n ∈ T, u m n‖^2 : ℝ) : ℂ) =
      ∑ n ∈ T, ∑ k ∈ T, ∑ m ∈ S, u m n * star (u m k) := by
  rw [Complex.ofReal_sum]
  have aux (m : ℕ) :
      ((‖∑ n ∈ T, u m n‖^2:ℝ):ℂ) =
      ∑ n ∈ T, ∑ k ∈ T, u m n * star (u m k) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    change (∑ n ∈ T, u m n) * star (∑ n ∈ T, u m n) = _
    rw [star_sum,sum_mul_sum]
  simp_rw [aux]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  exact Finset.sum_comm

theorem bilinearBound (S T : Finset ℕ) (u : ℕ → ℕ → ℂ) (a b : ℕ → ℂ)
    {W E : ℝ} (he : 0 ≤ E)
    (aa : ∀ m ∈ S, ‖a m‖ ≤ W) (bb : ∀ n ∈ T, ‖b n‖ ≤ W)
    (hd : ∀ n ∈ T, ‖∑ m ∈ S, u m n * star (u m n)‖ ≤ (S.card:ℝ))
    (ho : ∀ n ∈ T, ∀ k ∈ T, n ≠ k → ‖∑ m ∈ S, u m n * star (u m k)‖ ≤ E) :
    ‖∑ m ∈ S, a m * ∑ n ∈ T, b n * u m n‖^2 ≤
      W^4 * S.card * T.card * (S.card + T.card*E) := by
  let v := fun m n => b n * u m n
  have paired : (∑ m ∈ S, ‖∑ n ∈ T, v m n‖^2) ≤
      W^2 * T.card * (S.card + T.card*E) := by
    have h := congrArg (fun z : ℂ => ‖z‖) (sqEnergy S T v)
    rw [Complex.norm_of_nonneg (by positivity)] at h
    rw [h]
    apply (norm_sum_le _ _).trans
    have up : (∑ n ∈ T, ∑ k ∈ T, W^2 * ((if n = k then (S.card:ℝ) else 0) + E)) =
         W^2 * T.card * (S.card + T.card*E) := by
      have rw1 (n : ℕ) (hn : n ∈ T) : (∑ k ∈ T, W^2 * ((if n = k then (S.card:ℝ) else 0) + E)) =
          W^2 * (S.card + T.card*E) := by
        rw [←mul_sum,sum_add_distrib,sum_ite_eq T n (fun _ => (S.card:ℝ)),if_pos hn,sum_const,nsmul_eq_mul]
      rw [sum_congr rfl rw1,sum_const,nsmul_eq_mul]
      ring
    rw [←up]
    apply sum_le_sum
    intro n hn
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    have bound : ‖∑ m ∈ S, u m n * star (u m k)‖ ≤ ((if n = k then (S.card:ℝ) else 0) + E) := by
      by_cases c : n = k
      · subst k; simp only [if_true]; exact (hd _ hn).trans (le_add_of_nonneg_right he)
      · rw [if_neg c,zero_add]; exact ho n hn k hk c
    have eq : (∑ m ∈ S, v m n * star (v m k)) =
        (b n * star (b k)) * (∑ m ∈ S, u m n * star (u m k)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      unfold v
      rw [star_mul]
      ring
    rw [eq,norm_mul,norm_mul,norm_star]
    have hp : ‖b n‖ * ‖b k‖ ≤ W^2 := by
      rw [sq]; exact mul_le_mul (bb _ hn) (bb _ hk) (norm_nonneg _) ((norm_nonneg _).trans (bb _ hn))
    exact mul_le_mul hp bound (norm_nonneg _) (sq_nonneg _)
  have l : (∑ m ∈ S, ‖a m‖ ^ 2) ≤ (S.card:ℝ) * W^2 := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=S) (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (aa m hm) 2)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq S _ _).trans
  exact (mul_le_mul l paired (by positivity) (by positivity)).trans (by exact le_of_eq (by ring))

theorem shortBlock (S T : Finset ℕ) (u : ℕ → ℕ → ℂ) (a b : ℕ → ℂ)
    {W E B M : ℝ} (he : 0 ≤ E) (ht : (T.card:ℝ) ≤ B) (hs : (S.card:ℝ) ≤ M) (low : B*E ≤ M)
    (aa : ∀ m ∈ S, ‖a m‖ ≤ W) (bb : ∀ n ∈ T, ‖b n‖ ≤ W)
    (hd : ∀ n ∈ T, ‖∑ m ∈ S, u m n * star (u m n)‖ ≤ (S.card:ℝ))
    (ho : ∀ n ∈ T, ∀ k ∈ T, n ≠ k → ‖∑ m ∈ S, u m n * star (u m k)‖ ≤ E) :
    ‖∑ m ∈ S, a m * ∑ n ∈ T, b n * u m n‖ ≤
      2 * W^2 * M * Real.sqrt B := by
  have h := bilinearBound S T u a b he aa bb hd ho
  have p := (Nat.cast_nonneg _).trans hs
  have q := (Nat.cast_nonneg _).trans ht
  have eq := Real.sq_sqrt q
  have step : (S.card:ℝ) + T.card*E ≤ 4*M := by
    linarith [mul_le_mul_of_nonneg_right ht he]
  have lim : W^4 * S.card * T.card * (S.card + T.card*E) ≤ W^4 * M * B * (4*M) := by
    gcongr
  have up : 0 ≤ 2 * W^2 * M * Real.sqrt B := by positivity
  have aux : W^4 * M * B * (4*M) = (2 * W^2 * M * Real.sqrt B)^2 := by
    rw [mul_pow,eq]
    ring
  exact le_of_sq_le_sq (h.trans (lim.trans aux.le)) up

theorem derivativeScale (D M N z r : ℝ) (d : 1 ≤ D) (m : 0 < M) (n : 0 < N)
    (rangeLo : D ≤ 8 * (M*N)) (rangeHi : M*N ≤ D)
    (zlo : D^2 ≤ z) (zhi : z ≤ D^2 * D ^ (0.097:ℝ))
    (rl : 1 ≤ r) (rh : r ≤ D ^ (0.1:ℝ)) :
    1/M ≤ z*r/(M^3*N^2) ∧ z*r/(M^3*N^2) ≤ 64 * D ^ (0.197:ℝ)/M := by
  have h : z*r/(M^3*N^2) = z*r/((M*N)^2*M) := by ring
  rw [h]
  have low : (M*N)^2 ≤ z*r := le_trans ((pow_le_pow_left₀ (by positivity) rangeHi 2).trans zlo)
    (le_mul_of_one_le_right ((sq_nonneg _).trans zlo) rl)
  have high : z*r ≤ (M*N)^2 * (64 * D ^ (0.197:ℝ)) := by
    have k := mul_le_mul zhi rh (by linarith : 0 ≤ r) (by positivity)
    rw [mul_assoc,←Real.rpow_add (by linarith : 0 < D),
      show (0.097:ℝ)+0.1 = 0.197 by norm_num] at k
    have aux := pow_le_pow_left₀ (show 0 ≤ D by linarith) rangeLo 2
    apply k.trans
    nlinarith only [mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ D ^ (0.197:ℝ))]
  rw [←div_div]
  constructor
  · exact div_le_div_of_nonneg_right ((one_le_div (by positivity)).mpr low) m.le
  · exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rwa [mul_comm (64 * D ^ (0.197:ℝ))])) m.le


def sinPart (x : ℝ) (h d : ℕ) := (moebius d:ℝ) * sineWave h (x/d)
def cosPart (x : ℝ) (h d : ℕ) := cosineWave h (x/d)
def segment (s : ℕ → ℝ) (n : ℕ) := ∑ d ∈ Ioc (n/2) n, s d
def DyadicInput : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ h ∈ Icc 1 ⌊x ^ (0.00625:ℝ)⌋₊,
    ∀ n ≤ ⌊Real.sqrt x⌋₊, x ^ (0.48:ℝ) < (n:ℝ) →
      |segment (sinPart x h) n| ≤ (n:ℝ) ^ (0.96:ℝ) ∧
      |segment (cosPart x h) n| ≤ (n:ℝ) ^ (0.96:ℝ)
def decayFrac := (1/2:ℝ) ^ (0.96:ℝ)
def geoCoeff := 1/(1-decayFrac)
theorem fracLt : decayFrac < 1 :=
  Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by norm_num)
theorem geoPos : 0 < geoCoeff := one_div_pos.mpr (sub_pos.mpr fracLt)

theorem dyadicInd (f : ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x) (hf : ∀ d, |f d| ≤ 1)
    (hs : ∀ n ≤ ⌊Real.sqrt x⌋₊, x ^ (0.48:ℝ) < (n:ℝ) → |segment f n| ≤ (n:ℝ) ^ (0.96:ℝ)) :
    ∀ n ≤ ⌊Real.sqrt x⌋₊, |pre f n| ≤ x ^ (0.48:ℝ) + geoCoeff * (n:ℝ) ^ (0.96:ℝ) := by
  have cp := geoPos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases test : (n:ℝ) ≤ x ^ (0.48:ℝ)
    · have h : |pre f n| ≤ n := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        have s : (∑ _d ∈ Icc 1 n, (1:ℝ)) = n := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
        exact (sum_le_sum fun d _ => hf d).trans s.le
      exact (h.trans test).trans (le_add_of_nonneg_right (by positivity))
    have pos := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.48)).trans_lt (not_le.mp test)
    have npos : 1 < n := by exact_mod_cast pos
    have less : n/2 < n := by omega
    have small := ih _ less (less.le.trans hn)
    have big := hs _ hn (not_le.mp test)
    have eq : pre f n = pre f (n/2) + segment f n := by
      have sub : Icc 1 (n/2) ⊆ Icc 1 n := fun d hd =>
        mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans less.le⟩
      have diff : Icc 1 n \ Icc 1 (n/2) = Ioc (n/2) n := by
        ext d; rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc]; omega
      unfold pre segment
      rw [← sum_sdiff sub,diff,add_comm]
    have half : (↑(n/2 : ℕ):ℝ) ≤ (1/2)*(n:ℝ) := by
      have c : (2:ℝ) * ↑(n/2 : ℕ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      linarith
    have u := Real.rpow_le_rpow (by positivity) half (by norm_num : (0:ℝ) ≤ 0.96)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at u
    have id : geoCoeff*(1-decayFrac) = 1 := by
      unfold geoCoeff
      exact one_div_mul_cancel (sub_pos.mpr fracLt).ne'
    have step := mul_le_mul_of_nonneg_left u cp.le
    have rewrite : geoCoeff * ((1/2:ℝ)^(0.96:ℝ) * (n:ℝ)^(0.96:ℝ)) + (n:ℝ)^(0.96:ℝ) =
        geoCoeff * (n:ℝ)^(0.96:ℝ) := by
      unfold decayFrac at id
      linarith [congrArg (fun v : ℝ => v * (n:ℝ)^(0.96:ℝ)) id]
    rw [eq]
    exact (abs_add_le _ _).trans (by linarith only [step,rewrite,small,big])

theorem fromDyadic (p : DyadicInput) : ReciprocalEstimate := by
  have lim := (tendsto_rpow_atTop (show (0:ℝ) < 0.008 by norm_num)).eventually
    (eventually_ge_atTop (1+geoCoeff))
  filter_upwards [p,lim,eventually_ge_atTop (1:ℝ)] with x g h hx
  intro i hi k hk
  have xp : 0 < x := by linarith
  have t : (i:ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have pow : (i:ℝ) ^ (0.96:ℝ) ≤ x ^ (0.48:ℝ) := by
    apply (Real.rpow_le_rpow (by positivity) t (by norm_num : (0:ℝ) ≤ 0.96)).trans
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul xp.le]
    norm_num
  have cap : x ^ (0.48:ℝ) + geoCoeff * (i:ℝ) ^ (0.96:ℝ) ≤ x ^ (0.488:ℝ) := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left pow geoPos.le)).trans
    change 1 + geoCoeff ≤ x ^ (0.008:ℝ) at h
    have b := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ (0.48:ℝ))
    rw [←Real.rpow_add xp] at b
    norm_num at b
    linarith
  have sf (d : ℕ) : |sinPart x k d| ≤ 1 := by
    rw [sinPart,abs_mul]
    have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (Real.abs_sin_le_one _)
  exact ⟨(dyadicInd _ x hx sf (fun n hn lo => (g k hk n hn lo).1) i hi).trans cap,
    (dyadicInd (cosPart x k) x hx (fun _ => Real.abs_cos_le_one _)
      (fun n hn lo => (g k hk n hn lo).2) i hi).trans cap⟩

theorem assembled (m : MobiusDecay) (z : ClassicalZeta) (v : VaalerApprox) (r : DyadicInput) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) := by
  have logY : ∀ᶠ Y : ℝ in atTop, 4 ≤ Real.log (Y/2) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4))
    filter_upwards [eventually_ge_atTop (2*a)] with u hu
    exact ha _ (by linarith)
  obtain ⟨Y,hY,lg,hs,V,mV,hV,sv⟩ :=
    ((eventually_ge_atTop (4:ℝ)).and (logY.and ((smallCorrection m).and smallVar))).exists
  obtain ⟨p,lo,hi,hp⟩ := endpoint z
  exact fourInputs Y hY lg hs V mV hV sv (uniformSaw v (fromDyadic r)) p lo hi hp
end
end OMA.S_mo_369717
end

-- Bernoulli
section

/-
The two sections below are excerpts from the Apache-2.0 submission by @stevenczp.
The two cited sections supply the envelope and its Fourier truncation.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/Erdos375.erdos_375.variants.bounded_gap.lean#L233-L273
section
/- 用周期二次 Bernoulli 多项式的差分在跳点两侧控制锯齿函数。 -/

namespace Erdos375Envelope

noncomputable def B (x : ℝ) : ℝ := bernoulliFun 2 (Int.fract x)

/-- 差分窗口最多穿过一个整数。跳过整数时，前向斜率降低、后向斜率升高。 -/
theorem sandwich (x d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    (B (x+d) - B x)/(2*d) - d/2 ≤ Int.fract x - 1/2 ∧
    Int.fract x - 1/2 ≤ (B x - B (x-d))/(2*d) + d/2 := by
  let r := Int.fract x
  have hr : 0 ≤ r := Int.fract_nonneg _
  have hr' : r < 1 := Int.fract_lt_one _
  have shift (s : ℝ) : Int.fract (x+s) = Int.fract (r+s) := by
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [add_right_comm, Int.fract_add_intCast]
  have hplus := shift d
  have hminus : Int.fract (x-d) = Int.fract (r-d) := by simpa [sub_eq_add_neg] using shift (-d)
  simp only [B, bernoulliFun_two, hplus, hminus]
  change _ - _ ≤ r - 1/2 ∧ r - 1/2 ≤ _ + _
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    by_cases h : r+d < 1
    · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
      dsimp [r] at *
      nlinarith
    · rw [← Int.fract_sub_one (r+d), Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      dsimp [r] at *
      nlinarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    by_cases h : 0 ≤ r-d
    · rw [Int.fract_eq_self.mpr ⟨h, by linarith⟩]
      dsimp [r] at *
      nlinarith
    · rw [← Int.fract_add_one (r-d), (Int.fract_eq_self (a := r-d+1)).mpr ⟨by linarith, by linarith⟩]
      dsimp [r] at *
      nlinarith

end Erdos375Envelope
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/Erdos375.erdos_375.variants.bounded_gap.lean#L407-L459
section
open Filter Finset

namespace Erdos375Bernoulli

private theorem series (x : ℝ) :
    HasSum (fun n : ℕ => (1/(n:ℝ)^2) * Real.cos (2*Real.pi*n*x))
      (Real.pi^2 * (Int.fract x ^ 2 - Int.fract x + 1/6)) := by
  have hs := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide)
    (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hcos (n : ℕ) : Real.cos (2*Real.pi*n*Int.fract x) = Real.cos (2*Real.pi*n*x) := by
    rw [Int.fract]
    convert Real.cos_sub_int_mul_two_pi (2*Real.pi*n*x) ((n:ℤ)*⌊x⌋) using 2 <;> push_cast <;> ring
  simp only [show 2*1 = 2 by decide, hcos] at hs
  convert hs using 1
  change _ = _ * bernoulliFun 2 (Int.fract x)
  rw [bernoulliFun_two]
  norm_num [Nat.factorial] <;> ring_nf <;> simp

/-- 在正整数频率 H 截断二次 Bernoulli 多项式的傅里叶级数。 -/
theorem truncation (x : ℝ) (H : ℕ) (hH : 0 < H) :
    |Real.pi^2*(Int.fract x ^ 2 - Int.fract x + 1/6) -
      ∑ n ∈ range (H+1), (1 / (n:ℝ)^2) * Real.cos (2*Real.pi*n*x)| ≤ 1/(H:ℝ) := by
  let f (n : ℕ) := (1/(n:ℝ)^2) * Real.cos (2*Real.pi*n*x)
  have term (n : ℕ) (hn : H ≤ n) : |f (n+1)| ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
    have hp : (0:ℝ) < n := by exact_mod_cast hH.trans_le hn
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/((n+1:ℕ):ℝ)^2)]
    push_cast
    calc
      _ ≤ (1/((n:ℝ)+1)^2)*1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by
        field_simp
        nlinarith
  have tail : ∀ n ≥ H,
      |(∑ j ∈ range (n+1), f j) - ∑ j ∈ range (H+1), f j| ≤ 1/(H:ℝ) - 1/(n:ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_range_succ]
      calc
        _ = |((∑ j ∈ range (n+1), f j) - ∑ j ∈ range (H+1), f j) + f (n+1)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by push_cast; linarith [term n hn]
  have ht := ((series x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
    (∑ j ∈ range (H+1), f j)
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_ge_atTop H] with n hn
  exact (tail n hn).trans (sub_le_self _ (by positivity))

end Erdos375Bernoulli
end
end

-- FourierBridge
section

/-!
A replacement for the Vaaler approximation route. Only the frequency range changes.
The sine sum carries Möbius weights. The cosine sum is unweighted.
-/
namespace OMA.S_mo_369717
open Finset ArithmeticFunction Filter Erdos375Envelope
noncomputable section
open scoped Classical

def poly (H : ℕ) (t : ℝ) :=
  ∑ h ∈ range (H+1), (1/(h:ℝ)^2) * cosineWave h t

def oddPart (H : ℕ) (d t : ℝ) := poly H (t-d) - poly H (t+d)
def evenPart (H : ℕ) (d t : ℝ) := 2 * poly H t - poly H (t-d) - poly H (t+d)

theorem sandwichError {t d : ℝ} {H : ℕ} (ht : 0 ≤ t)
    (hd : 0 < d) (hd' : d ≤ 1) (hH : 0 < H) :
    |(4*Real.pi^2*d)*saw0 t - oddPart H d t| ≤
      evenPart H d t + (2*Real.pi^2*d^2 + 6/H) := by
  have rem (w : ℝ) : |Real.pi^2*B w - poly H w| ≤ 1/(H:ℝ) := by
    unfold B
    rw [bernoulliFun_two]
    simpa only [poly,cosineWave,one_div] using Erdos375Bernoulli.truncation w H hH
  have val : saw0 t = 1/2 - Int.fract t := by
    unfold saw0 Int.fract
    rw [←Int.natCast_floor_eq_floor ht,Int.cast_natCast]
    ring
  have e := sandwich t d hd hd'
  have a := mul_le_mul_of_nonneg_left ((div_le_iff₀ (show 0 < 2*d by positivity)).mp
    (sub_le_iff_le_add.mp e.1)) (sq_nonneg Real.pi)
  have b := mul_le_mul_of_nonneg_left ((le_div_iff₀ (show 0 < 2*d by positivity)).mp
    (sub_le_iff_le_add.mpr e.2 :
      Int.fract t - 1/2 - d/2 ≤ (B t - B (t-d))/(2*d))) (sq_nonneg Real.pi)
  have hp := abs_le.mp (rem (t+d))
  have hm := abs_le.mp (rem (t-d))
  have h0 := abs_le.mp (rem t)
  rw [val,oddPart,evenPart,abs_le,show 6/(H:ℝ) = 6*(1/H) by ring]
  constructor <;> linarith only [a,b,hp.1,hp.2,hm.1,hm.2,h0.1,h0.2,
    show 0 ≤ 1 / (H:ℝ) by positivity]

theorem oddExpand (H : ℕ) (d t : ℝ) :
    oddPart H d t = ∑ h ∈ range (H+1), (1/(h:ℝ)^2) *
      ((2*sineWave h d) * sineWave h t) := by
  unfold oddPart poly
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  unfold cosineWave sineWave
  rw [mul_sub _ t d,mul_add _ t d,Real.cos_sub,Real.cos_add]
  ring

theorem evenExpand (H : ℕ) (d t : ℝ) :
    evenPart H d t = ∑ h ∈ range (H+1), (1/(h:ℝ)^2) *
      ((2-2*cosineWave h d) * cosineWave h t) := by
  unfold evenPart poly
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  unfold cosineWave
  rw [mul_sub _ t d,mul_add _ t d,Real.cos_sub,Real.cos_add]
  ring

theorem freqBudget {H : ℕ} (u : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (S : Finset ℕ)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A) (hc : ∀ h, |c h| ≤ A)
    (hu : ∀ h ∈ Icc 1 H, |∑ j ∈ S, u h j| ≤ K) :
    |∑ j ∈ S, ∑ h ∈ range (H+1), (1/(h:ℝ)^2) * (c h * u h j)| ≤ 2*(A*K) := by
  have cap : ∑ h ∈ range (H+1), (1/(h:ℝ)^2) ≤ 2 := by
    have hs := hasSum_zeta_two.summable.sum_le_tsum (range (H+1))
        (fun (n : ℕ) _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hs
    exact hs.trans (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
  rw [sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right cap (mul_nonneg ha hk))
  rw [sum_mul]
  apply sum_le_sum
  intro h hh
  by_cases he : h = 0
  · simp [he]
  simp only [←mul_sum,abs_mul,abs_of_nonneg (show 0 ≤ 1/(h:ℝ)^2 by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hc h)
    (hu h (mem_Icc.mpr ⟨by omega,by have := mem_range.mp hh; omega⟩)) (abs_nonneg _) ha)
    (by positivity)

theorem smoothFinite {x d K : ℝ} {H i : ℕ} (hx : 0 ≤ x)
    (hd : 0 < d) (hd' : d ≤ 1) (hH : 0 < H) (hk : 0 ≤ K)
    (hw : ∀ h ∈ Icc 1 H, waveSums x i h K) :
    |pre (saw x) i| ≤ i*d + (6*(i:ℝ)/H + 12*K)/d := by
  let z := fun j : ℕ => (moebius j:ℝ) * oddPart H d (x/j)
  let u := fun j : ℕ => evenPart H d (x/j)
  let S := Icc 1 i
  have zBound : |∑ j ∈ S, z j| ≤ 2*(2*K) := by
    have formula (j : ℕ) : z j = ∑ h ∈ range (H+1), 1/(h:ℝ)^2 *
          (2*sineWave h d * sinPart x h j) := by
      unfold z
      rw [oddExpand,mul_sum]
      apply sum_congr rfl
      intro h _
      unfold sinPart
      ring
    simp_rw [formula]
    refine freqBudget (sinPart x) (fun h => 2*sineWave h d) S hk (by norm_num) ?_
      (fun h hh => (hw h hh).1)
    intro h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  have uBound : |∑ j ∈ S, u j| ≤ 2*(4*K) := by
    simp only [u,evenExpand]
    refine freqBudget (cosPart x) (fun h => 2-2*cosineWave h d) S hk (by norm_num) ?_
      (fun h hh => (hw h hh).2)
    intro h
    have e : |cosineWave h d| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at e ⊢
    constructor <;> linarith
  let C := 4*Real.pi^2*d
  let r := 2*Real.pi^2*d^2 + 6/H
  have one (j : ℕ) : |C*saw x j - z j| ≤ u j + r := by
    have hm : |(moebius j:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=j))
    have de : saw x j = (moebius j:ℝ) * saw0 (x/j) := rfl
    unfold z
    rw [de,mul_left_comm,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (sandwichError (by positivity : 0 ≤ x/j) hd hd' hH)
  have agg : |C*pre (saw x) i - ∑ j ∈ S, z j| ≤ (∑ j ∈ S, u j) + i*r := by
    change |C*(∑ j ∈ S, saw x j) - _| ≤ _
    rw [mul_sum,←sum_sub_distrib]
    have s := sum_le_sum (s := S) (fun j _ => one j)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at s
    exact (Finset.abs_sum_le_sum_abs _ _).trans s
  have tri := abs_sub_le (C*pre (saw x) i) (∑ j ∈ S, z j) 0
  have cp : 0 < C := by unfold C; positivity
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos cp] at tri
  have up : C*|pre (saw x) i| ≤ (i:ℝ)*r + 12*K := by
    linarith only [tri,agg,zBound,(abs_le.mp uBound).2]
  apply le_of_mul_le_mul_left _ cp
  apply up.trans
  have pi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have a : (i:ℝ)* (2*Real.pi^2*d^2) ≤ C*(i*d) := by
    unfold C
    nlinarith only [show 0 ≤ (i:ℝ) * Real.pi^2 * d^2 by positivity]
  have b : (6*(i:ℝ)/H + 12*K) ≤ C*((6*(i:ℝ)/H + 12*K)/d) := by
    unfold C
    rw [mul_assoc,show d*((6*(i:ℝ)/H + 12*K)/d) = (6*(i:ℝ)/H + 12*K) by field_simp]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  unfold r
  rw [mul_add (i:ℝ),←mul_div_assoc,mul_comm (i:ℝ) 6]
  linarith only [a,b]

def LongDyadic : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ h ∈ Icc 1 ⌊x ^ (0.012:ℝ)⌋₊,
    ∀ n ≤ ⌊Real.sqrt x⌋₊, x ^ (0.48:ℝ) < (n:ℝ) →
      |segment (sinPart x h) n| ≤ (n:ℝ) ^ (0.96:ℝ) ∧
      |segment (cosPart x h) n| ≤ (n:ℝ) ^ (0.96:ℝ)
def LongWaves : Prop := ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊,
    ∀ h ∈ Icc 1 ⌊x ^ (0.012:ℝ)⌋₊, waveSums x i h (x ^ (0.488:ℝ))
theorem fromLongDyadic (p : LongDyadic) : LongWaves := by
  have lim := (tendsto_rpow_atTop (show (0:ℝ) < 0.008 by norm_num)).eventually
    (eventually_ge_atTop (1+geoCoeff))
  filter_upwards [p,lim,eventually_ge_atTop (1:ℝ)] with x g h hx
  intro i hi k hk
  have xp : 0 < x := by linarith
  have t : (i:ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have pow : (i:ℝ) ^ (0.96:ℝ) ≤ x ^ (0.48:ℝ) := by
    apply (Real.rpow_le_rpow (by positivity) t (by norm_num : (0:ℝ) ≤ 0.96)).trans
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul xp.le]
    norm_num
  have cap : x ^ (0.48:ℝ) + geoCoeff * (i:ℝ) ^ (0.96:ℝ) ≤ x ^ (0.488:ℝ) := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left pow geoPos.le)).trans
    change 1 + geoCoeff ≤ x ^ (0.008:ℝ) at h
    have b := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ (0.48:ℝ))
    rw [←Real.rpow_add xp] at b
    norm_num at b
    linarith
  have sf (d : ℕ) : |sinPart x k d| ≤ 1 := by
    rw [sinPart,abs_mul]
    have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (Real.abs_sin_le_one _)
  exact ⟨(dyadicInd _ x hx sf (fun n hn lo => (g k hk n hn lo).1) i hi).trans cap,
    (dyadicInd (cosPart x k) x hx (fun _ => Real.abs_cos_le_one _)
      (fun n hn lo => (g k hk n hn lo).2) i hi).trans cap⟩

theorem smoothSaw (h : LongDyadic) :
    ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊, |pre (saw x) i| ≤ x ^ (0.495:ℝ) := by
  have big := (tendsto_rpow_atTop (show (0:ℝ) < 0.001 by norm_num)).eventually
    (eventually_ge_atTop 25)
  filter_upwards [fromLongDyadic h, big,eventually_ge_atTop (1:ℝ)] with x hw hb hx
  change 25 ≤ x ^ (0.001:ℝ) at hb
  have xp : 0 < x := by linarith
  let H := ⌊x ^ (0.012:ℝ)⌋₊
  let d := x ^ (-0.006:ℝ)
  have hp : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.012))
  have hr : (1:ℝ) ≤ H := by exact_mod_cast hp
  have hr' : (0:ℝ) < H := by linarith
  have hlo : x ^ (0.012:ℝ) ≤ 2*H := by
    have y : x ^ (0.012:ℝ) < (H:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have dp : 0 < d := Real.rpow_pos_of_pos xp _
  have du : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  intro i hi
  have ip : (i:ℝ) ≤ x ^ (0.5:ℝ) := by
    have v := (Nat.cast_le.mpr hi).trans (Nat.floor_le (Real.sqrt_nonneg x))
    rwa [Real.sqrt_eq_rpow,show (1/2:ℝ) = 0.5 by norm_num] at v
  apply (smoothFinite xp.le dp du hp (by positivity) (hw i hi)).trans
  have one : (i:ℝ) * d ≤ x ^ (0.494:ℝ) := by
    apply (mul_le_mul_of_nonneg_right ip dp.le).trans
    unfold d
    rw [← Real.rpow_add xp]
    norm_num
  have two : 6*(i:ℝ)/H ≤ 12 * x ^ (0.488:ℝ) := by
    rw [div_le_iff₀ hr']
    have u := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ x ^ (0.488:ℝ))
    rw [←Real.rpow_add xp, show (0.012:ℝ)+0.488 = 0.5 by norm_num] at u
    linarith only [ip,u]
  have three : (6*(i:ℝ)/H+12*x ^ (0.488:ℝ))/d ≤ 24*x ^ (0.494:ℝ) := by
    rw [div_le_iff₀ dp,mul_assoc]
    unfold d
    rw [← Real.rpow_add xp,show (0.494:ℝ) + -0.006 = 0.488 by norm_num]
    linarith only [two]
  have cap := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x ^ (0.494:ℝ))
  rw [←Real.rpow_add xp,show (0.001:ℝ)+0.494 = 0.495 by norm_num] at cap
  linarith only [cap,one,three]

theorem threeInputs (m : MobiusDecay) (z : ClassicalZeta) (r : LongDyadic) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) := by
  have logY : ∀ᶠ Y : ℝ in atTop, 4 ≤ Real.log (Y/2) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4))
    filter_upwards [eventually_ge_atTop (2*a)] with u hu
    exact ha _ (by linarith)
  obtain ⟨Y,hY,lg,hs,V,mV,hV,sv⟩ :=
    ((eventually_ge_atTop (4:ℝ)).and (logY.and ((smallCorrection m).and smallVar))).exists
  obtain ⟨p,lo,hi,hp⟩ := endpoint z
  exact fourInputs Y hY lg hs V mV hV sv (smoothSaw r) p lo hi hp

end
end OMA.S_mo_369717
end

-- Littlewood
section
/-
RH-to-Mertens excerpt for the critical-line branch. Original source links retained.
Credit @julianibarz and the upstream projects identified in each section.
Apache-2.0. Original problem import removed, line ranges 2878-4846, added audit.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/oeis-a070548.lean#L2878-L4846
section

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Kernel.lean

/-!
# The Cesàro–Perron kernel via Mellin inversion

The Mellin transform of `t ↦ max 0 (1 - t)` is `1 / (s (s + 1))` for `0 < re s`, and Mellin
inversion then evaluates `(1/2π) ∫ y^(c+ti) / ((c+ti)(c+ti+1)) dt = max 0 (1 - 1/y)`.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic.PerronKernel

/-- The function whose Mellin transform is `1 / (s (s + 1))`. -/
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp
lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1
lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
/-- The reciprocal of the denominator is integrable on the vertical line. -/
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]
theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Weighted.lean

/-!
# Perron's formula with the weight `(1 − n/N)`

`(1/2πi) ∫_{(c)} y^s / (s(s+1)) ds = max(0, 1 − 1/y)` for `y > 0`, `c > 0`, and the resulting
weighted Perron formula for an absolutely convergent Dirichlet series.
-/

open Complex MeasureTheory Set Filter

namespace Erdos985.Analytic.PerronKernel
theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
/-- The kernel `y^s / (s(s+1))` on the line `re s = c`. -/
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]
lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]
lemma term_mul_eq (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem perron_weighted (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eq a c t N n hN
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioo] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hn0)]
      · have hlt : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [hlt]
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Bounds.lean

/-!
# Pointwise and integral bounds for the rational Perron kernels on `Re s = c`
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v

end Erdos985.Analytic.PerronAux
section
open Filter Real
open scoped Nat Topology

namespace OMA.OeisA070548

private lemma zetaFractionalTailMeasurable : ∀ s : ℂ,
    MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  intro s
  have h1 : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.floor_mono.measurable))
  have h2 : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * -(s + 1))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-(s + 1)))
  have h_ae : (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * Complex.exp ((Real.log t : ℂ) * -(s + 1)))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))]
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log (le_of_lt ht0)]
  exact (h1.mul h2).aestronglyMeasurable.congr h_ae

private lemma zetaFractionalTailIntegrable : ∀ {s : ℂ}, 1 / 4 < s.re →
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  intro s hs
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-5 / 4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  refine h_dom.mono' (zetaFractionalTailMeasurable s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
  have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h_re : (-(s + 1)).re ≤ -5 / 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
  calc ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
    _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
    _ ≤ 1 * t ^ (-5 / 4 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
    _ = t ^ (-5 / 4 : ℝ) := one_mul _

private lemma zetaEulerMaclaurinRight : ∀ {s : ℂ}, 1 < s.re →
    (s - 1) * riemannZeta s - s =
      -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  intro s hs
  have h_bigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
      Real.rpow_one, one_mul, le_refl]
  have h_ls := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hs h_bigO (fun _ => by norm_num)
  have h_lhs : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s = riemannZeta s := by
    have h_f1 : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by
      ext n
      simp
    rw [h_f1, LSeries_one_eq_riemannZeta hs]
  rw [h_lhs] at h_ls
  have h_t_pow : ∀ t ∈ Set.Ioi (1 : ℝ),
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ (-s) := by congr 1; ring
  have h_neg_s_re : (-s).re < -1 := by
    rw [Complex.neg_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : (s - 1).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have h_int_t_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_t_pow]
    rw [integral_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h_neg_eq : -s + 1 = -(s - 1) := by ring
    rw [h_neg_eq, neg_div_neg_eq]
  have h_int_t : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)).congr_fun
      (fun t ht => (h_t_pow t ht).symm) measurableSet_Ioi
  have h_int_frac : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    zetaFractionalTailIntegrable (by linarith)
  have h_fun_eq :
      (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    simp only [Complex.ofReal_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [h_fun_eq, MeasureTheory.integral_sub h_int_t h_int_frac, h_int_t_val] at h_ls
  have h_inv : (s - 1) * (1 / (s - 1)) = 1 := mul_one_div_cancel hs1
  calc (s - 1) * riemannZeta s - s
    _ = (s - 1) * (s * (1 / (s - 1) -
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) - s := by
      rw [h_ls]
    _ = s * ((s - 1) * (1 / (s - 1))) - s -
        s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      ring
    _ = -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [h_inv]
      ring

private lemma zetaFractionalMellinDifferentiable :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 1 / 4 < s.re} := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  let F : ℂ → ℝ → ℂ := fun s t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))
  let bound : ℝ → ℝ := fun t => 8 * t ^ (-9 / 8 : ℝ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  have hU_nhds : U ∈ nhds s₀ := hU_open.mem_nhds hs₀
  have hF_meas : ∀ᶠ s in nhds s₀, MeasureTheory.AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall zetaFractionalTailMeasurable
  have hF_int : MeasureTheory.Integrable (F s₀) μ := zetaFractionalTailIntegrable hs₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have h_log : Measurable (fun t : ℝ => (Real.log t : ℂ) * (-1 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-1 : ℂ)
    have h_ae : (fun t : ℝ => F s₀ t * ((Real.log t : ℂ) * (-1 : ℂ))) =ᵐ[μ] F' s₀ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp [F, F']
      rw [Complex.ofReal_log (le_of_lt ht0)]
      ring
    exact ((zetaFractionalTailMeasurable s₀).mul h_log.aestronglyMeasurable).congr h_ae
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -5 / 4 := by
        have : 1 / 4 < s.re := hs
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    have h_log_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have h_log_bound : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have h_rpow_pos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 (1 / 8)
      have h_log_rpow : Real.log (t ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log t :=
        Real.log_rpow ht0 (1 / 8)
      have h_log_le : Real.log (t ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos h_rpow_pos
      linarith
    have h_norm3 : ‖Complex.log (t : ℂ)‖ ≤ 8 * t ^ (1 / 8 : ℝ) := by
      rw [← Complex.ofReal_log (le_of_lt ht0), Complex.norm_real, Real.norm_of_nonneg h_log_nonneg]
      exact h_log_bound
    have h_prod : ‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ ≤
        t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) :=
      mul_le_mul h_norm2 h_norm3 (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _)
    calc ‖F' s t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ * ‖(-1 : ℂ)‖) := by
        dsimp [F']
        rw [norm_mul, norm_mul, norm_mul]
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖) := by
        rw [norm_neg, norm_one, mul_one]
      _ ≤ 1 * (t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ))) :=
        mul_le_mul h_norm1 h_prod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 8 * (t ^ (-5 / 4 : ℝ) * t ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * t ^ (-9 / 8 : ℝ) := by
        rw [← Real.rpow_add ht0]
        norm_num
  have h_bound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 / 8 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 8
  have h_deriv : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (fun w => F w t) (F' s t) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s _hs
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have hd1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      hd1.const_cpow (Or.inl ht_ne)
    exact hd2.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds hF_meas hF_int hF'_meas h_bound h_bound_int h_deriv).2
  exact h_main.differentiableAt.differentiableWithinAt

private lemma zetaPoleRemovedDifferentiable :
    Differentiable ℂ (fun s : ℂ => if s = 1 then (1 : ℂ) else (s - 1) * riemannZeta s) := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem).mp
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have h_diff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have h_eq : (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) =ᶠ[nhds s]
        (fun w : ℂ => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact if_neg hw
    exact (h_eq.differentiableAt_iff.mpr h_diff).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self]
    have h_tendsto : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
      riemannZeta_residue_one
    have h_eq : (fun w : ℂ => (w - 1) * riemannZeta w) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (Set.mem_compl_singleton_iff.mp hw)).symm
    have h1 : (if (1 : ℂ) = 1 then (1 : ℂ) else (1 - 1) * riemannZeta 1) = 1 := if_pos rfl
    rw [ContinuousWithinAt, h1]
    exact h_tendsto.congr' h_eq

private lemma zetaFractionalMellinBound : ∀ {s : ℂ}, 1 / 2 ≤ s.re →
    ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
  intro s hs
  let F : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have h_norm_int : ‖∫ t in Set.Ioi (1 : ℝ), F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ :=
    MeasureTheory.norm_integral_le_integral_norm F
  have h_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
      ‖F t‖ ≤ t ^ (-3 / 2 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_frac_nonneg : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith
    have h_frac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h_frac_nonneg]
      exact h_frac_le
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -3 / 2 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    calc ‖F t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
      _ ≤ 1 * t ^ (-3 / 2 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
      _ = t ^ (-3 / 2 : ℝ) := one_mul _
  have h_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have h_mono : ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun t => norm_nonneg (F t))) h_int h_ae
  have h_eval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  linarith

theorem riemannZeta_norm_le_on_half_plane : ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 2 * ‖s‖ + 1 :=
by
  intro s hs_re hs1
  let U : Set ℂ := {w : ℂ | 1 / 4 < w.re}
  let J : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
  let h : ℂ → ℂ := fun w => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w
  let L : ℂ → ℂ := fun w => h w - w
  let R : ℂ → ℂ := fun w => -w * (w - 1) * J w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear (1 / 4)
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hL_diff : Differentiable ℂ L := zetaPoleRemovedDifferentiable.sub differentiable_id
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.differentiableOn.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U :=
    ((differentiableOn_id.neg.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
      zetaFractionalMellinDifferentiable)
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    norm_num
  have h_ev : L =ᶠ[nhds (2 : ℂ)] R := by
    have hV_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_V : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hV_open.mem_nhds h2_V] with w hw
    have hw1 : w ≠ 1 := by
      intro h_eq
      rw [h_eq, Complex.one_re] at hw
      exact lt_irrefl 1 hw
    dsimp [L, R, h, J]
    rw [if_neg hw1]
    exact zetaEulerMaclaurinRight hw
  have h_eqOn : Set.EqOn L R U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_pre h2_mem h_ev
  have hs_U : s ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    linarith
  have h_LR : L s = R s := h_eqOn hs_U
  dsimp [L, R, h] at h_LR
  rw [if_neg hs1] at h_LR
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h_zeta_eq : riemannZeta s = 1 / (s - 1) - s * J s + 1 := by
    apply mul_left_cancel₀ hs_sub
    calc (s - 1) * riemannZeta s
      _ = -s * (s - 1) * J s + s := eq_add_of_sub_eq h_LR
      _ = (s - 1) * (1 / (s - 1) - s * J s + 1) := by
        linear_combination -mul_one_div_cancel hs_sub
  have hJ_bound : ‖J s‖ ≤ 2 := zetaFractionalMellinBound hs_re
  have h_tri1 : ‖1 / (s - 1) - s * J s + 1‖ ≤ ‖1 / (s - 1) - s * J s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  have h_tri2 : ‖1 / (s - 1) - s * J s‖ ≤ ‖1 / (s - 1)‖ + ‖s * J s‖ := norm_sub_le _ _
  rw [norm_div, norm_one, norm_mul] at h_tri2
  rw [norm_one] at h_tri1
  rw [h_zeta_eq]
  nlinarith [norm_nonneg s]

end OMA.OeisA070548
end

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/RH.lean

/-!
# Step 1: RH in usable forms

* `riemannZeta_ne_zero_of_RH`, `riemannZeta₁_ne_zero_of_RH`: no zeros right of the critical line.
* `xiZeta_zero_re_of_RH`: every zero of `ξ` lies on the critical line.
-/

namespace Lindelof

open Complex
/-- RH: `ζ` has no zeros with `Re s > 1/2` (other than the junk value at the pole). -/
theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have := hRH s h htriv hs1
  linarith
/-- RH: the entire function `ζ₁(s) = (s - 1) ζ(s)` has no zeros with `Re s > 1/2`. -/
theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannZeta₁_one]
  · intro h
    apply riemannZeta_ne_zero_of_RH hRH hs hs1
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
end Lindelof
-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/LogZeta.lean

/-!
# Step 5: a logarithm of `ζ₁(s) / (s + 1)` on `Re s > 1/2`
`ζ₁(s) / (s + 1) = ζ(s) (s - 1)/(s + 1)` is holomorphic and, under RH, nonvanishing on the
half-plane; the half-plane is simply connected, so it has a holomorphic logarithm. Normalized
against the Euler product, that logarithm is bounded on `2 ≤ σ ≤ 5`. (Dividing by `s + 1`
removes the `log (s - 1)` growth, which would otherwise spoil the three-lines step.)
-/

namespace Lindelof

open Complex Set Filter Topology ArithmeticFunction
/-- The half-plane `Re s > 1/2`. -/
def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

/-- The function whose logarithm we take: `ζ₁(s) / (s + 1)`. -/
noncomputable def zetaQ (s : ℂ) : ℂ := riemannZeta₁ s / (s + 1)
/-- Two distinct solutions of `exp z = 1` are at least `2π` apart. -/
lemma two_pi_le_norm_sub_of_exp_eq_one {z w : ℂ} (hz : exp z = 1) (hw : exp w = 1)
    (hne : z ≠ w) : 2 * Real.pi ≤ ‖z - w‖ := by
  have h : exp (z - w) = 1 := by rw [exp_sub, hz, hw, div_one]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa using hn))
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  nlinarith [Real.pi_pos]
/-- The solution set of `exp z = 1` is discrete. -/
lemma isDiscrete_exp_eq_one : IsDiscrete {z : ℂ | exp z = 1} :=
  ⟨DiscreteTopology.of_forall_le_dist (r := 2 * Real.pi) (by positivity) fun a b hab => by
    show 2 * Real.pi ≤ dist a b
    rw [Subtype.dist_eq, dist_eq_norm]
    exact two_pi_le_norm_sub_of_exp_eq_one a.2 b.2 (Subtype.coe_injective.ne hab)⟩
/-- Two continuous logarithms of the same function on a preconnected set differ by a
constant. -/
lemma sub_eq_sub_of_exp_eq {U : Set ℂ} (hU : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ s ∈ U, exp (f s) = exp (g s))
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x - g x = f y - g y :=
  hU.constant_of_mapsTo isDiscrete_exp_eq_one (hf.sub hg)
    (fun s hs => by simp [exp_sub, h s hs]) hx hy
/-- A continuous logarithm of a holomorphic function on an open set is holomorphic. -/
lemma differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {g M : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hM : ContinuousOn M U) (h : ∀ s ∈ U, exp (M s) = g s) :
    DifferentiableOn ℂ M U := by
  intro s₀ hs₀
  have hg0 : g s₀ ≠ 0 := by rw [← h s₀ hs₀]; exact exp_ne_zero _
  have hgd : ∀ s ∈ U, DifferentiableAt ℂ g s := fun s hs => hg.differentiableAt (hU.mem_nhds hs)
  have hcont : ContinuousAt (fun s => g s / g s₀) s₀ := (hgd s₀ hs₀).continuousAt.div_const _
  have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (g s₀ / g s₀) := by
    rw [div_self hg0]; exact Metric.ball_mem_nhds _ one_pos
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ U ∧ g s / g s₀ ∈ Metric.ball (1 : ℂ) 1 :=
    (hU.eventually_mem hs₀).and (hcont.preimage_mem_nhds hball)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hslit : ∀ s ∈ Metric.ball s₀ ε, g s / g s₀ ∈ slitPlane := by
    intro s hs
    have h1 := (hB s hs).2
    rw [Metric.mem_ball, dist_eq_norm] at h1
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (abs_re_le_norm (g s / g s₀ - 1)).trans_lt h1
    rw [sub_re, one_re] at this
    linarith [neg_abs_le ((g s / g s₀).re - 1)]
  set L : ℂ → ℂ := fun s => log (g s / g s₀) + M s₀ with hL
  have hLd : ∀ s ∈ Metric.ball s₀ ε, DifferentiableAt ℂ L s := fun s hs =>
    (((hgd s (hB s hs).1).div_const _).clog (hslit s hs)).add_const _
  have hLc : ContinuousOn L (Metric.ball s₀ ε) := fun s hs =>
    (hLd s hs).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Metric.ball s₀ ε) :=
    hM.mono fun s hs => (hB s hs).1
  have hexp : ∀ s ∈ Metric.ball s₀ ε, exp (M s) = exp (L s) := by
    intro s hs
    rw [hL, exp_add, exp_log ((div_ne_zero_iff.mpr ⟨?_, hg0⟩)), h s (hB s hs).1, h s₀ hs₀,
      div_mul_cancel₀ _ hg0]
    rw [← h s (hB s hs).1]; exact exp_ne_zero _
  have hs₀B : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
  have heq : ∀ s ∈ Metric.ball s₀ ε, M s = L s := by
    intro s hs
    have := sub_eq_sub_of_exp_eq (convex_ball s₀ ε).isPreconnected hMc hLc hexp hs hs₀B
    simp only [hL, div_self hg0, log_one, zero_add, sub_self] at this
    exact sub_eq_zero.mp this
  have hevEq : M =ᶠ[𝓝 s₀] L :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hε) heq
  exact ((hLd s₀ hs₀B).congr_of_eventuallyEq hevEq).differentiableWithinAt
/-- The coefficients `Λ(n) / log n` of `log ζ`. -/
noncomputable def logZetaCoeff : ℕ → ℂ := fun n ↦ Λ n / Real.log n

lemma norm_logZetaCoeff_le (n : ℕ) : ‖logZetaCoeff n‖ ≤ 1 := by
  simp only [logZetaCoeff, norm_div, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)
lemma LSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logZetaCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_logZetaCoeff_le n) hs
lemma continuousOn_LSeries_logZetaCoeff :
    ContinuousOn (LSeries logZetaCoeff) {s | 1 < s.re} := by
  refine (LSeries_differentiableOn logZetaCoeff).continuousOn.mono fun s (hs : 1 < s.re) => ?_
  show LSeries.abscissaOfAbsConv logZetaCoeff < s.re
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hs)
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_logZetaCoeff (by simpa using hy)
lemma norm_LSeries_logZetaCoeff_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries logZetaCoeff s‖ ≤ ∑' n, ‖LSeries.term logZetaCoeff 2 n‖ := by
  have h2 : Summable (LSeries.term logZetaCoeff 2) :=
    LSeriesSummable_logZetaCoeff (by norm_num)
  have hs' : Summable (LSeries.term logZetaCoeff s) :=
    LSeriesSummable_logZetaCoeff (by linarith)
  have hpoint (n : ℕ) : ‖LSeries.term logZetaCoeff s n‖ ≤ ‖LSeries.term logZetaCoeff 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re logZetaCoeff (s := 2) (s' := s) (by simpa using hs) n
  have hsum := hs'.norm.tsum_le_tsum hpoint h2.norm
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hs'.norm).trans hsum
/-- The logarithm of `(s - 1)/(s + 1)` used for normalization is bounded on `σ ≥ 2`. -/
lemma norm_log_sub_log_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖log (s - 1) - log (s + 1)‖ ≤ Real.log 3 + 2 * Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re]
    set a := ‖s - 1‖
    set b := ‖s + 1‖
    have ha : 1 ≤ a := by
      have := re_le_norm (s - 1); rw [sub_re, one_re] at this; linarith
    have hb : 1 ≤ b := by
      have := re_le_norm (s + 1); rw [add_re, one_re] at this; linarith
    have hab : b ≤ a + 2 := by
      have := norm_add_le (s - 1) 2; rw [show s - 1 + 2 = s + 1 by ring] at this
      simpa using this
    have hba : a ≤ b + 2 := by
      have := norm_sub_le (s + 1) 2; rw [show s + 1 - 2 = s - 1 by ring] at this
      simpa using this
    have h1 : Real.log b ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log a ≤ Real.log 3 + Real.log b := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [sub_im, log_im, log_im]
    have := abs_arg_le_pi (s - 1)
    have := abs_arg_le_pi (s + 1)
    rw [abs_le] at *
    constructor <;> linarith
theorem exists_log_zetaQ (hRH : RiemannHypothesis) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M halfPlane ∧
      (∀ s ∈ halfPlane, exp (M s) = zetaQ s) ∧
      ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C := by
  have hne1 : ∀ s ∈ halfPlane, s + 1 ≠ 0 := by
    intro s (hs : 1 / 2 < s.re) h
    have := congrArg re h; simp at this; linarith
  have hzd : DifferentiableOn ℂ zetaQ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn.div
      (differentiableOn_id.add_const 1) hne1
  have hz0 : ∀ s ∈ halfPlane, zetaQ s ≠ 0 := fun s hs =>
    div_ne_zero (riemannZeta₁_ne_zero_of_RH hRH hs) (hne1 s hs)
  have hopen : IsOpen halfPlane := isOpen_lt continuous_const continuous_re
  have hsc : IsSimplyConnected halfPlane := by
    have : ContractibleSpace halfPlane := (convex_halfSpace_re_gt (1 / 2 : ℝ)).contractibleSpace
      ⟨2, show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨M₀, hM₀c, hM₀e⟩ := exists_continuousOn_eqOn_exp_comp hsc hopen hzd.continuousOn
    (by rintro ⟨s, hs, h0⟩; exact hz0 s hs h0)
  have hM₀e' : ∀ s ∈ halfPlane, exp (M₀ s) = zetaQ s := fun s hs => hM₀e hs
  -- the Euler-product logarithm on `σ > 1`
  set V : Set ℂ := {s | 1 < s.re} with hV
  let G : ℂ → ℂ := fun s => log (s - 1) - log (s + 1) + LSeries logZetaCoeff s
  have hVH : V ⊆ halfPlane := fun s (hs : 1 < s.re) =>
    show 1 / 2 < s.re by linarith
  have hGc : ContinuousOn G V := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_LSeries_logZetaCoeff
    · exact (continuousOn_id.sub continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    · exact (continuousOn_id.add continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hGe : ∀ s ∈ V, exp (M₀ s) = exp (G s) := by
    intro s (hs : 1 < s.re)
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hs2 : s + 1 ≠ 0 := hne1 s (hVH hs)
    rw [hM₀e' s (hVH hs)]
    simp only [G, exp_add, exp_sub, exp_log hs1', exp_log hs2]
    rw [show LSeries logZetaCoeff s = LSeries (fun n : ℕ ↦ (Λ n / Real.log n : ℂ)) s from rfl,
      riemannZeta_eq_exp_LSeries hs, riemannZeta_eq_inv_sub_mul hs1, zetaQ]
    field_simp
  have h2V : (2 : ℂ) ∈ V := show (1 : ℝ) < (2 : ℂ).re by norm_num
  set c := M₀ 2 - G 2 with hc
  have hconst : ∀ s ∈ V, M₀ s - G s = c := fun s hs =>
    sub_eq_sub_of_exp_eq (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
      (hM₀c.mono hVH) hGc hGe hs h2V
  have hc1 : exp c = 1 := by
    rw [hc, exp_sub, hGe 2 h2V, div_self (exp_ne_zero _)]
  refine ⟨fun s => M₀ s - c, ?_, ?_, ?_⟩
  · exact (differentiableOn_of_exp_eq hopen hzd hM₀c hM₀e').sub_const c
  · intro s hs
    simp only [exp_sub, hc1, div_one, hM₀e' s hs]
  · refine ⟨Real.log 3 + 2 * Real.pi + ∑' n, ‖LSeries.term logZetaCoeff 2 n‖, ?_⟩
    intro s hs _
    have hsV : s ∈ V := show 1 < s.re by linarith
    have : M₀ s - c = G s := by rw [← hconst s hsV]; ring
    show ‖M₀ s - c‖ ≤ _
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_log_sub_log_le hs)
      (norm_LSeries_logZetaCoeff_le hs))
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/BorelCaratheodory.lean

/-!
# Step 6: Borel–Carathéodory gives `‖M s‖ ≪_δ log (|t| + 2)` on `σ ≥ 1/2 + δ`

`Re M = log |zetaQ| ≤ C log (|t| + 2)` by `norm_zeta_le_poly`; apply
`Complex.borelCaratheodory` on discs centred at `5/2 + it` of radius `2 - δ/2`.
-/

namespace Lindelof

open Complex Metric
/-- `zetaQ` is continuous on `Re s > -1`. -/
theorem continuousOn_zetaQ : ContinuousOn zetaQ {s : ℂ | -1 < s.re} := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (differentiable_riemannZeta₁.continuous.continuousAt).div (by fun_prop)
  intro h
  have := congrArg Complex.re h
  simp at this
  simp only [Set.mem_ofPred_eq] at hs
  linarith
/-- For `Re s ≥ 0` and `s ≠ 1`, `‖zetaQ s‖ ≤ ‖ζ s‖`. -/
theorem norm_zetaQ_le_norm_zeta {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s ≠ 1) :
    ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hadd : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp
  have hle : ‖s - 1‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have hpos : 0 < ‖s + 1‖ := norm_pos_iff.mpr hadd
  rw [zetaQ, h1, norm_div, norm_mul, div_le_iff₀ hpos]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s + 1‖ * ‖riemannZeta s‖ := by gcongr
    _ = _ := by ring
/-- Under RH, `‖zetaQ s‖ ≤ K (|t| + 2)` on `1/2 ≤ σ ≤ 5`. -/
theorem norm_zetaQ_le :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2) := by
  have hC (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs5 : s.re ≤ 5) (ht : 1 ≤ |s.im|) :
      ‖riemannZeta s‖ ≤ (14 : ℝ) * |s.im| := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
    have hnorm : ‖s‖ ≤ 5 + |s.im| := by
      have h := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hden : 1 ≤ ‖s - 1‖ := by
      have h := abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h
      exact ht.trans h
    have hinv := (div_le_one (by positivity : 0 < ‖s - 1‖)).2 hden
    linarith [OMA.OeisA070548.riemannZeta_norm_le_on_half_plane hs hs1]
  let C : ℝ := 14
  have hcpt : IsCompact (closedBall (3 : ℂ) (7 / 2)) := isCompact_closedBall _ _
  have hcont : ContinuousOn zetaQ (closedBall (3 : ℂ) (7 / 2)) := by
    refine continuousOn_zetaQ.mono fun z hz => ?_
    have h1 := abs_re_le_norm (z - 3)
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re, Set.mem_ofPred_eq] at h1 ⊢
    norm_num at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max 1 (max B C), le_max_left _ _, fun s hs1 hs5 => ?_⟩
  have hK : 0 ≤ max 1 (max B C) := le_trans zero_le_one (le_max_left _ _)
  have ht : 0 ≤ |s.im| := abs_nonneg _
  by_cases hsm : 1 ≤ |s.im|
  · have hne : s ≠ 1 := by rintro rfl; simp at hsm; linarith
    calc ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := norm_zetaQ_le_norm_zeta (by linarith) hne
      _ ≤ C * |s.im| := hC s hs1 hs5 hsm
      _ ≤ max 1 (max B C) * |s.im| := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
  · push Not at hsm
    have hmem : s ∈ closedBall (3 : ℂ) (7 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im]
      norm_num
      have : |s.re - 3| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    calc ‖zetaQ s‖ ≤ B := hB s hmem
      _ ≤ max 1 (max B C) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
/-- Under RH, `Re M ≤ log K + log (|t| + 2)` on `1/2 < σ ≤ 5`. -/
theorem re_le_of_exp_eq {M : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2))
    (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s) {s : ℂ} (hs : 1 / 2 < s.re) (hs5 : s.re ≤ 5) :
    (M s).re ≤ Real.log K + Real.log (|s.im| + 2) := by
  have h := hKb s hs.le hs5
  rw [← hexp s hs, Complex.norm_exp] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  rw [← Real.log_exp (M s).re]
  exact Real.log_le_log (Real.exp_pos _) h
theorem norm_log_zetaQ_le {M : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M halfPlane) (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s)
    (hbd : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖M s‖ ≤ C * Real.log (|s.im| + 2) := by
  intro δ hδ
  obtain ⟨K, hK1, hKb⟩ := norm_zetaQ_le
  obtain ⟨C₀, hC₀⟩ := hbd
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  set C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2), fun s hs hs2 => ?_⟩
  set t := s.im with ht
  set L := Real.log (|t| + 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg t])
  have hL0 : 0 < L := hlog2.trans_le hL2
  set c : ℂ := (5 / 2 : ℝ) + t * I with hc
  have hcre : c.re = 5 / 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  set R : ℝ := 2 - d / 2 with hR
  set Mx : ℝ := Real.log K + Real.log (|t| + 4) with hMx
  have hlog4 : 0 < Real.log (|t| + 4) := Real.log_pos (by linarith [abs_nonneg t])
  have hMx0 : 0 < Mx := by positivity
  set f : ℂ → ℂ := fun z => M (c + z) with hf
  -- the disc `c + ball 0 R` lies in the strip `1/2 + d/2 < σ < 9/2`
  have hball : ∀ z ∈ ball (0 : ℂ) R, 1 / 2 < (c + z).re ∧ (c + z).re ≤ 5 ∧
      |(c + z).im| ≤ |t| + 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    have h2 := (abs_im_le_norm z).trans hz.le
    simp only [add_re, add_im, hcre, hcim]
    refine ⟨by linarith, by linarith, ?_⟩
    calc |t + z.im| ≤ |t| + |z.im| := abs_add_le _ _
      _ ≤ |t| + 2 := by linarith
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : c + z ∈ halfPlane := (hball z hz).1
    have : DifferentiableAt ℂ M (c + z) :=
      hM.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hmem)
    exact (this.comp z (by fun_prop)).differentiableWithinAt
  have hfre : Set.MapsTo f (ball 0 R) {w | w.re ≤ Mx} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    have := re_le_of_exp_eq hK1 hKb hexp h1 h2
    simp only [Set.mem_ofPred_eq, hf, hMx]
    refine this.trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  -- the point
  set z₀ := s - c with hz₀
  have hz₀n : ‖z₀‖ ≤ 2 - d := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [hz₀, sub_re, sub_im, hcre, hcim, ht, sub_self, abs_zero, add_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have hz₀b : z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hMx0 hfd hfre hR0 hz₀b
  have hfz : f z₀ = M s := by simp [hf, hz₀]
  have hf0 : ‖f 0‖ ≤ C₁ := by
    simp only [hf, add_zero]
    exact (hC₀ c (by rw [hcre]; norm_num) (by rw [hcre]; norm_num)).trans (le_max_left _ _)
  rw [hfz] at hBC
  set r := ‖z₀‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hRr : d / 2 ≤ R - r := by rw [hR]; linarith
  have hRr0 : 0 < R - r := by linarith
  have key : ‖M s‖ ≤ (2 * Mx * 2 + C₁ * 4) / (d / 2) := by
    refine hBC.trans ?_
    rw [← add_div]
    calc (2 * Mx * r + ‖f 0‖ * (R + r)) / (R - r) ≤ (2 * Mx * 2 + C₁ * 4) / (R - r) := by
          gcongr
          · linarith
          · linarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hRr
  -- convert to `log (|t| + 2)`
  have hlt4 : Real.log (|t| + 4) ≤ L + L := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have hKL : Real.log K ≤ Real.log K / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hlogK
  have hCL : C₁ ≤ C₁ / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hC₁
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2) * L * (d / 2)
      = 4 * (Real.log K / Real.log 2 * L + 2 * L + C₁ / Real.log 2 * L) := by
    field_simp
    norm_num
  rw [this]
  linarith
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/ThreeLines.lean

/-!
# Step 7: Hadamard three-lines with logarithmic growth

If `F` is holomorphic on the closed strip `a ≤ σ ≤ b`, `‖F‖ ≤ A log (|t| + 2)` on the strip and
`‖F‖ ≤ B` on the right edge, then `‖F(σ + it)‖ ≤ C log (|t| + 2)^{(b-σ)/(b-a)}`.

Proof: `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` applied to
`F(s) exp((s - i t₀)²)`, which is bounded on the strip and concentrated at height `t₀`.
-/

namespace Lindelof

open Complex
/-- `log (|t| + 2)` times a Gaussian centred at `t₀` is at most `5 log (|t₀| + 2)`. -/
lemma log_mul_exp_neg_sq_le (t t₀ : ℝ) :
    Real.log (|t| + 2) * Real.exp (-(t - t₀) ^ 2) ≤ 5 * Real.log (|t₀| + 2) := by
  set u := |t - t₀| with hu
  set L := Real.log (|t₀| + 2) with hL
  have hu0 : 0 ≤ u := abs_nonneg _
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t₀])
  have hlog2 := Real.log_two_gt_d9
  have h1 : Real.log (|t| + 2) ≤ L + Real.log (u + 2) := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : |t| ≤ |t₀| + u := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith
    nlinarith [abs_nonneg t₀]
  have h2 : Real.log (u + 2) ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by positivity); linarith
  have h3 : Real.log (|t| + 2) ≤ L * (2 * u + 3) := by nlinarith
  have hsq : (t - t₀) ^ 2 = u ^ 2 := (sq_abs _).symm
  rw [hsq]
  have he : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : (2 * u + 3) * Real.exp (-u ^ 2) ≤ 5 := by
    have : 2 * u + 3 ≤ 5 * Real.exp (u ^ 2) := by nlinarith
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc Real.log (|t| + 2) * Real.exp (-u ^ 2) ≤ L * (2 * u + 3) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hpos.le
    _ = L * ((2 * u + 3) * Real.exp (-u ^ 2)) := by ring
    _ ≤ L * 5 := mul_le_mul_of_nonneg_left h4 hL0
    _ = 5 * L := by ring
lemma norm_exp_shift_sq (s : ℂ) (t₀ : ℝ) :
    ‖exp ((s - t₀ * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [pow_two]
theorem norm_le_log_rpow_of_strip {F : ℂ → ℂ} {a b A B : ℝ} (hab : a < b)
    (hF : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hA : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A * Real.log (|s.im| + 2))
    (hB : ∀ s : ℂ, s.re = b → ‖F s‖ ≤ B) :
    ∃ C : ℝ, ∀ σ t : ℝ, a ≤ σ → σ ≤ b →
      ‖F (σ + t * I)‖ ≤ C * Real.log (|t| + 2) ^ ((b - σ) / (b - a)) := by
  set A' := max A 1
  set B' := max B 1
  set K := max (a ^ 2) (b ^ 2)
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp (le_max_of_le_left (sq_nonneg a))
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  have hA' : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A' * Real.log (|s.im| + 2) := fun s h1 h2 =>
    (hA s h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlogpos _).le)
  have hsqK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → σ ^ 2 ≤ K := fun σ h1 h2 => by
    rcases le_total 0 σ with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  refine ⟨5 * A' * Real.exp K * (B' * Real.exp K), fun σ t₀ hσa hσb => ?_⟩
  set G : ℂ → ℂ := fun s => F s * exp ((s - t₀ * I) ^ 2) with hG
  set L := Real.log (|t₀| + 2)
  have hL : 0 < L := hlogpos t₀
  have hGd : DifferentiableOn ℂ G {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    hF.mul (by fun_prop)
  -- bound on the whole closed strip
  have hGbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ 5 * A' * Real.exp K * L := by
    intro s h1 h2
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hexp : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) =
        Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hk : Real.exp (s.re ^ 2) ≤ Real.exp K := Real.exp_le_exp.mpr (hsqK _ h1 h2)
    have hg := log_mul_exp_neg_sq_le s.im t₀
    calc ‖F s‖ * (Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2))
        ≤ A' * Real.log (|s.im| + 2) * (Real.exp K * Real.exp (-(s.im - t₀) ^ 2)) := by
          have hsA := hA' s h1 h2
          gcongr
          exact (norm_nonneg _).trans hsA
      _ = A' * Real.exp K * (Real.log (|s.im| + 2) * Real.exp (-(s.im - t₀) ^ 2)) := by ring
      _ ≤ A' * Real.exp K * (5 * L) := by gcongr
      _ = 5 * A' * Real.exp K * L := by ring
  have hright : ∀ s ∈ re ⁻¹' {b}, ‖G s‖ ≤ B' * Real.exp K := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hk : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by nlinarith [hsqK s.re (by linarith) (by linarith)])
    gcongr
    exact (hB s hs).trans (le_max_left _ _)
  have hstrip : ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip a b,
      a ≤ s.re ∧ s.re ≤ b := fun s hs => hs
  have hdc : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip a b) := by
    apply DifferentiableOn.diffContOnCl
    refine hGd.mono (closure_minimal ?_ ?_)
    · intro s hs; exact ⟨hs.1.le, hs.2.le⟩
    · exact (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_re continuous_const)
  have hbdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip a b) := by
    refine ⟨5 * A' * Real.exp K * L, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hGbd s (hstrip s hs).1 (hstrip s hs).2
  set z : ℂ := σ + t₀ * I
  have hzre : z.re = σ := by simp [z]
  have hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip a b := by
    show z.re ∈ Set.Icc a b; rw [hzre]; exact ⟨hσa, hσb⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab hz hdc hbdd
    (fun s hs => hGbd s (le_of_eq hs.symm) (by rw [show s.re = a from hs]; exact hab.le)) hright
  rw [hzre] at h3
  set θ := (σ - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hexpo : 1 - θ = (b - σ) / (b - a) := by
    simp only [θ]; field_simp; ring
  -- `‖F z‖ ≤ ‖G z‖`
  have hFG : ‖F z‖ ≤ ‖G z‖ := by
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have : z.im = t₀ := by simp [z]
    rw [this, sub_self]
    have : 1 ≤ Real.exp (z.re ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
    nlinarith [norm_nonneg (F z)]
  set P := 5 * A' * Real.exp K
  have hP1 : 1 ≤ P := by
    have : (1:ℝ) ≤ 5 * A' := by linarith
    simpa [P] using one_le_mul_of_one_le_of_one_le this hK1
  have hQ1 : 1 ≤ B' * Real.exp K := one_le_mul_of_one_le_of_one_le hB'1 hK1
  have hPpow : P ^ (1 - θ) ≤ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 (show 1 - θ ≤ 1 by linarith)
  have hQpow : (B' * Real.exp K) ^ θ ≤ B' * Real.exp K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hθ1
  have hP0 : 0 ≤ P := by linarith
  rw [Real.mul_rpow hP0 hL.le] at h3
  rw [← hexpo]
  have hLp : 0 ≤ L ^ (1 - θ) := Real.rpow_nonneg hL.le _
  calc ‖F z‖ ≤ ‖G z‖ := hFG
    _ ≤ P ^ (1 - θ) * L ^ (1 - θ) * (B' * Real.exp K) ^ θ := h3
    _ ≤ P * L ^ (1 - θ) * (B' * Real.exp K) := by
        gcongr
    _ = P * (B' * Real.exp K) * L ^ (1 - θ) := by ring
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Statement.lean

/-!
# Target statements (fixed once written; see the conjectures tracker, rule 3)

None of these statements has a formal-conjectures counterpart (checked against
google-deepmind/formal-conjectures `86a2f58`, 2026-11-24: no Mertens, Redheffer, Riesz or
Hardy–Littlewood entry), so they are fixed here.
* `mertens x = ∑_{n ≤ x} μ(n)`, the Mertens function.
* `MertensBound`: `M(x) = O(x^{1/2+ε})` for every `ε > 0` (Littlewood, C. R. Acad. Sci. Paris 154
  (1912) 263–266: this follows from RH; the converse also holds but is not in scope).
* `InvZetaBound`: `1/ζ(s) = O_{ε,δ}(|t|^ε)` uniformly on `Re s ≥ 1/2 + δ`, `|Im s| ≥ 1`
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2).
* `riesz`/`RieszBound`: the Riesz function `∑_{k ≥ 1} (-1)^{k+1} x^k / ((k-1)! ζ(2k))` is
  `O(x^{1/4+ε})` (M. Riesz, Acta Math. 40 (1916)).
* `hardyLittlewood`/`HardyLittlewoodBound`: `∑_n μ(n)/n · exp(-x/n²) = O(x^{-1/4+ε})`
  (Hardy–Littlewood, Acta Math. 41 (1916) 119–196).
* `redheffer`/`RedhefferBound`: Redheffer's matrix (`R_{ij} = 1` if `j = 1` or `i ∣ j`, else `0`),
  `det R_n = M(n)` (Redheffer 1977), hence `det R_n = O(n^{1/2+ε})`.
`RiemannHypothesis` is Mathlib's statement; it enters the main library only as a hypothesis.
-/

namespace Mertens

open Filter Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The Mertens function `M(x) = ∑_{1 ≤ n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μ n
/-- **Littlewood's bound**: `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
def MertensBound : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun x : ℝ => (mertens x : ℝ)) =O[atTop] fun x : ℝ => x ^ (1 / 2 + ε)

end Mertens

-- The following asymptotic estimate is from Lindelof/Main.lean in the Lindelof package.
namespace Lindelof

open Filter

theorem eventually_mul_log_rpow_le {α C c : ℝ} (hα : α < 1) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, C * Real.log (t + 2) ^ α ≤ c * Real.log (t + 2) := by
  have hlog : Tendsto (fun t : ℝ => Real.log (t + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have hdecay : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ |C| * x ^ (-(1 - α)) ≤ c := by
    refine (eventually_ge_atTop 1).and ?_
    have := (hdecay.const_mul |C|)
    simp only [mul_zero] at this
    exact (this.eventually (ge_mem_nhds hc))
  filter_upwards [hlog.eventually hev] with t ⟨h1, h2⟩
  set x := Real.log (t + 2)
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ α = x ^ (-(1 - α)) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  calc C * x ^ α ≤ |C| * x ^ α := by
        gcongr; exact le_abs_self C
    _ = (|C| * x ^ (-(1 - α))) * x := by rw [hsplit]; ring
    _ ≤ c * x := by gcongr
end Lindelof


-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/InvZeta.lean

/-!
# Step A: `1/ζ(s) ≪ |t|^ε` on `σ ≥ 1/2 + δ` under RH

lindelof-rh gives a holomorphic logarithm `M` of `zetaQ = ζ₁/(s+1)` on `σ > 1/2` with
`‖M(σ+it)‖ ≤ C log(|t|+2)^α`, `α < 1`, on `1/2 + δ ≤ σ ≤ 2` (Borel–Carathéodory, then
Hadamard three-lines). Then `1/ζ = (s-1)/((s+1) exp M)`, so `‖1/ζ‖ ≤ exp ‖M‖ ≤ C_ε (|t|+2)^ε`.
`invZ s = (s - 1)/ζ₁(s)` is the entire-on-`σ > 1/2` version of `1/ζ` (it is `0` at `s = 1`,
where Mathlib's `riemannZeta 1` is a junk value).
-/

namespace Mertens

open Complex Filter Lindelof
open scoped ArithmeticFunction.Moebius

/-- `(s - 1)/ζ₁(s)`, equal to `1/ζ(s)` for `s ≠ 1`. -/
noncomputable def invZ (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s
lemma invZ_eq {s : ℂ} (hs : s ≠ 1) : invZ s = (riemannZeta s)⁻¹ := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv, inv_inv]
  unfold invZ
  rw [div_eq_mul_inv]
theorem differentiableOn_invZ (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZ halfPlane := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => s - 1) halfPlane := by fun_prop
  have h2 : DifferentiableOn ℂ riemannZeta₁ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn
  exact h1.div h2 (fun s hs => riemannZeta₁_ne_zero_of_RH hRH hs)
lemma norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith
/-- `C L^α ≤ η L + K` for all `t`, where `L = log(|t| + 2)` and `0 ≤ α < 1`. -/
lemma exists_log_rpow_le {α C η : ℝ} (hα : α < 1) (hα0 : 0 ≤ α) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      C * Real.log (|t| + 2) ^ α ≤ η * Real.log (|t| + 2) + K := by
  obtain ⟨T, hT⟩ := (eventually_mul_log_rpow_le (C := C) hα hη).exists_forall_of_atTop
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  refine ⟨|C| * Real.log (|T| + 2) ^ α, by
    have := hlogpos T; positivity, fun t => ?_⟩
  have hK0 : 0 ≤ |C| * Real.log (|T| + 2) ^ α := by have := hlogpos T; positivity
  by_cases ht : T ≤ |t|
  · have := hT |t| ht
    linarith
  · push Not at ht
    have hL := hlogpos t
    have h1 : C * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|t| + 2) ^ α :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : Real.log (|t| + 2) ^ α ≤ Real.log (|T| + 2) ^ α := by
      apply Real.rpow_le_rpow hL.le _ hα0
      apply Real.log_le_log (by positivity)
      linarith [le_abs_self T]
    have h3 : |C| * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|T| + 2) ^ α :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    nlinarith
lemma rpow_le_one_add_rpow {L β α : ℝ} (hL : 0 < L) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    L ^ β ≤ 1 + L ^ α := by
  by_cases h : L ≤ 1
  · have := Real.rpow_le_one hL.le h hβ0
    have := Real.rpow_nonneg hL.le α
    linarith
  · push Not at h
    have := Real.rpow_le_rpow_of_exponent_le h.le hβα
    linarith
/-- **Step A**, strip version: under RH, for `0 < δ < 3/2` and `ε > 0`,
`‖invZ s‖ ≤ C (|t| + 2)^ε` on `1/2 + δ ≤ σ ≤ 2`, for all `t`. -/
theorem norm_invZ_le (hRH : RiemannHypothesis) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖invZ s‖ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨M, hMd, hexp, C₀, hC₀⟩ := exists_log_zetaQ hRH
  obtain ⟨C₂, hC₂⟩ := norm_log_zetaQ_le hMd hexp ⟨C₀, hC₀⟩ (δ / 2) (by positivity)
  set a : ℝ := 1 / 2 + δ / 2 with ha
  have hab : a < 2 := by linarith
  have hsub : {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs => by
    show 1 / 2 < s.re
    linarith [hs.1]
  obtain ⟨C₃, hC₃⟩ := norm_le_log_rpow_of_strip (B := C₀) hab (hMd.mono hsub)
    (fun s h1 h2 => hC₂ s h1 h2) (fun s h => hC₀ s (by linarith) (by linarith))
  set α : ℝ := (3 / 2 - δ) / (2 - a) with hα
  have h2a : 0 < 2 - a := by linarith
  have hα1 : α < 1 := by rw [hα, div_lt_one h2a]; linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) h2a.le
  obtain ⟨K, hK0, hK⟩ := exists_log_rpow_le (C := |C₃|) hα1 hα0 hε
  refine ⟨Real.exp (|C₃| + K), Real.exp_pos _, fun s h1 h2 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := re_add_im s
  have hM := hC₃ s.re s.im (by linarith) h2
  rw [hs] at hM
  set L := Real.log (|s.im| + 2) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith [abs_nonneg s.im])
  have hβ0 : 0 ≤ (2 - s.re) / (2 - a) := div_nonneg (by linarith) h2a.le
  have hβα : (2 - s.re) / (2 - a) ≤ α := div_le_div_of_nonneg_right (by linarith) h2a.le
  have hβ := rpow_le_one_add_rpow hL0 hβ0 hβα
  have hMb : ‖M s‖ ≤ |C₃| + ε * L + K := by
    have e1 : C₃ * L ^ ((2 - s.re) / (2 - a)) ≤ |C₃| * (1 + L ^ α) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.rpow_nonneg hL0.le _)).trans
        (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
    have e2 := hK s.im
    rw [← hLdef] at e2
    nlinarith
  have hsH : s ∈ halfPlane := show 1 / 2 < s.re by linarith
  have hplus : s + 1 ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hζ : riemannZeta₁ s = (s + 1) * exp (M s) := by
    rw [hexp s hsH, zetaQ, mul_div_cancel₀ _ hplus]
  have hnorm : ‖invZ s‖ ≤ Real.exp ‖M s‖ := by
    rw [invZ, hζ, norm_div, norm_mul, Complex.norm_exp]
    have hp : 0 < ‖s + 1‖ := norm_pos_iff.mpr hplus
    have hle := norm_sub_one_le_norm_add_one (s := s) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : Real.exp ‖M s‖ * Real.exp (M s).re ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := neg_abs_le (M s).re
      have := abs_re_le_norm (M s)
      linarith
    nlinarith [norm_nonneg (s - 1)]
  calc ‖invZ s‖ ≤ Real.exp ‖M s‖ := hnorm
    _ ≤ Real.exp (|C₃| + K + ε * L) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (|C₃| + K) * (|s.im| + 2) ^ ε := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]), hLdef, mul_comm ε]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Shift.lean

/-!
# Step B: moving a vertical line integral across a strip

If `f` is holomorphic on the closed strip `a ≤ σ ≤ b`, integrable on both edges, and tends to
`0` uniformly in `σ` as `|t| → ∞`, then `∫ f(a + it) dt = ∫ f(b + it) dt`.

Proof: Cauchy's theorem on the rectangle `[a, b] × [-T, T]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the horizontal sides are at most
`η (b - a)` and the vertical sides converge to the line integrals.
-/

namespace Mertens
open Complex MeasureTheory Filter Set Topology
open scoped Interval
theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable fun t : ℝ => f (a + t * I))
    (hb : Integrable fun t : ℝ => f (b + t * I))
    (hdec : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖f (σ + T * I)‖ ≤ η ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ η) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  set A := ∫ t : ℝ, f (a + t * I)
  set B := ∫ t : ℝ, f (b + t * I)
  set VA : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (a + t * I)
  set VB : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (b + t * I)
  set H : ℝ → ℂ := fun T =>
    (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x : ℝ in a..b, f (x + T * I)
  have hlimA : Tendsto VA atTop (𝓝 A) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlimB : Tendsto VB atTop (𝓝 B) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, H T + I • VB T - I • VA T = 0 := by
    intro T
    have hsub : [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).re, ((b : ℂ) + (T : ℂ) * I).re]] ×ℂ
        [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).im, ((b : ℂ) + (T : ℂ) * I).im]] ⊆
        {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
      intro s hs
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at hs
      rw [mem_reProdIm, uIcc_of_le hab] at hs
      exact hs.1
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f _ _ (hf.mono hsub)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    simpa [H, VA, VB] using h
  have hH : Tendsto H atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set η := e / (2 * (b - a) + 2) with hη
    have hη0 : 0 < η := by rw [hη]; apply div_pos he; linarith
    filter_upwards [hdec η hη0] with T hT
    rw [dist_zero_right]
    have h1 : ‖∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).2
    have h2 : ‖∫ x : ℝ in a..b, f (x + T * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).1
    have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
    calc ‖H T‖ ≤ η * |b - a| + η * |b - a| := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (b - a) * η := by rw [habs]; ring
      _ < e := by
        rw [hη, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have h1 : Tendsto (fun T => I • (VB T - VA T)) atTop (𝓝 (I • (B - A))) :=
    (hlimB.sub hlimA).const_smul I
  have h2 : (fun T => I • (VB T - VA T)) = fun T => -H T := by
    funext T
    have := hrect T
    rw [smul_sub]
    linear_combination this
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 (by simpa using hH.neg)
  have : B - A = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h I_ne_zero
    · exact h
  exact (sub_eq_zero.mp this).symm
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Perron.lean

/-!
# Step C: the Cesàro–Perron formula for `μ` on the line `σ₀ > 1/2`
erdos-985's `perron_weighted` gives, on the line `Re s = 2`,
`∑_{0<n<N} μ(n)(1 - n/N) = (1/2π) ∫ (1/ζ)(s) N^s / (s(s+1)) dt`. Under RH the integrand
`F_N(s) = invZ(s) N^s/(s(s+1))` is holomorphic on `σ > 1/2` and `O((1+|t|)^{-3/2})` uniformly on
`σ₀ ≤ σ ≤ 2` (Step A with `ε = 1/2`), so Step B moves the line to any `σ₀ ∈ (1/2, 2)`.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Lindelof
open scoped ArithmeticFunction.Moebius
/-- The Perron integrand `invZ(s) y^s / (s(s+1))`. -/
noncomputable def F (y : ℝ) (s : ℂ) : ℂ := invZ s * (y : ℂ) ^ s / (s * (s + 1))
lemma norm_ge_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    min s.re 1 * (1 + |s.im|) / 2 ≤ ‖s‖ := by
  have h1 : s.re ≤ ‖s‖ := le_trans (le_abs_self _) (abs_re_le_norm s)
  have h2 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hm1 : min s.re 1 ≤ 1 := min_le_right _ _
  have hm2 : min s.re 1 ≤ s.re := min_le_left _ _
  have hm0 : 0 < min s.re 1 := lt_min hs one_pos
  nlinarith [abs_nonneg s.im]
lemma norm_add_one_ge {s : ℂ} (hs : 0 ≤ s.re) : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
  have h := norm_ge_of_re_pos (s := s + 1) (by simp; linarith)
  have : min (s + 1).re 1 = 1 := min_eq_right (by simp; linarith)
  rw [this, one_mul, add_im, one_im, add_zero] at h
  exact h

lemma ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl; simp at hs

lemma add_one_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith
/-- `1/‖s(s+1)‖ ≤ (4/m) (1 + |t|)^{-2}` for `Re s ≥ m`, `0 < m ≤ 1`. -/
lemma inv_norm_mul_le {s : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hs : m ≤ s.re) :
    1 / (‖s‖ * ‖s + 1‖) ≤ 4 / m * (1 + |s.im|) ^ (-2 : ℝ) := by
  have h1 := norm_ge_of_re_pos (s := s) (by linarith)
  have h2 := norm_add_one_ge (s := s) (by linarith)
  have hmm : m ≤ min s.re 1 := le_min hs hm1
  have hu : 0 < 1 + |s.im| := by positivity
  have hprod : m * (1 + |s.im|) ^ 2 / 4 ≤ ‖s‖ * ‖s + 1‖ := by
    have : m * (1 + |s.im|) / 2 ≤ ‖s‖ :=
      le_trans (by gcongr) h1
    calc m * (1 + |s.im|) ^ 2 / 4 = (m * (1 + |s.im|) / 2) * ((1 + |s.im|) / 2) := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := by
        apply mul_le_mul this h2 (by positivity) (norm_nonneg _)
  have hpos : 0 < m * (1 + |s.im|) ^ 2 / 4 := by positivity
  rw [Real.rpow_neg hu.le, Real.rpow_two]
  calc 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / (m * (1 + |s.im|) ^ 2 / 4) :=
        one_div_le_one_div_of_le hpos hprod
    _ = 4 / m * ((1 + |s.im|) ^ 2)⁻¹ := by field_simp
/-- The strip `σ₀ ≤ σ ≤ 2` lies in `σ > 1/2`. -/
lemma strip_subset {σ₀ : ℝ} (h : 1 / 2 < σ₀) :
    {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs =>
  show 1 / 2 < s.re by linarith [hs.1]
theorem differentiableOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    DifferentiableOn ℂ (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  have hre : 0 < s.re := by linarith [hs.1]
  have h1 : DifferentiableWithinAt ℂ invZ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} s :=
    ((differentiableOn_invZ hRH).mono (strip_subset h)) s hs
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.2 hy.ne'))
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  have h4 : s * (s + 1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos hre) (add_one_ne_zero_of_re_pos hre)
  exact (h1.mul h2.differentiableWithinAt).div h3.differentiableWithinAt h4
/-- Uniform bound on the strip: `‖F_y(s)‖ ≤ K y^σ (1 + |t|)^{-3/2}`. -/
theorem norm_F_le (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ℝ), 0 < y → ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 →
      ‖F y s‖ ≤ K * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH (ε := 1 / 2) (δ := σ₀ - 1 / 2) (by norm_num)
    (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  refine ⟨C * 2 * (4 / m), by positivity, fun y hy s hs1 hs2 => ?_⟩
  have hre : 0 < s.re := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hinv := hC s (by linarith) hs2
  have hpow : (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    calc (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |s.im|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hden := inv_norm_mul_le hm0 hm1 (show m ≤ s.re from (min_le_left _ _).trans hs1)
  have hF : ‖F y s‖ = ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖)) := by
    rw [F, norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
    ring
  rw [hF]
  have hcomb : (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) =
      (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have hy' : 0 < y ^ s.re := Real.rpow_pos_of_pos hy _
  calc ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖))
      ≤ (C * (2 * (1 + |s.im|) ^ (1 / 2 : ℝ))) * y ^ s.re *
          (4 / m * (1 + |s.im|) ^ (-2 : ℝ)) := by
        gcongr
        exact hinv.trans (by gcongr)
    _ = C * 2 * (4 / m) * y ^ s.re *
          ((1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ)) := by ring
    _ = C * 2 * (4 / m) * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by rw [hcomb]
lemma continuous_line (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

lemma line_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp
lemma line_im (c t : ℝ) : ((c : ℂ) + t * I).im = t := by simp
/-- A function continuous on the line and bounded by `K (1+|t|)^{-r}`, `r > 1`, is integrable. -/
lemma integrable_of_le_rpow {g : ℝ → ℂ} (hg : Continuous g) {K r : ℝ} (hr : 1 < r)
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ (-r)) : Integrable g := by
  have hi : Integrable fun t : ℝ => K * (1 + |t|) ^ (-r) := by
    have := (Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow hr 0).const_mul K
    simpa using this
  exact hi.mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
theorem continuousOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    ContinuousOn (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} :=
  (differentiableOn_F hRH hy h).continuousOn

theorem continuous_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) : Continuous fun t : ℝ => F y ((c : ℂ) + t * I) :=
  (continuousOn_F hRH hy h).comp_continuous (continuous_line c) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact ⟨hc1, hc2⟩
theorem integrable_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) :
    Integrable fun t : ℝ => F y ((c : ℂ) + t * I) := by
  obtain ⟨K, -, hK⟩ := norm_F_le hRH h h2
  refine integrable_of_le_rpow (continuous_F_line hRH hy h hc1 hc2) (r := 3 / 2) (K := K * y ^ c)
    (by norm_num) fun t => ?_
  have := hK y hy ((c : ℂ) + t * I) (by rw [line_re]; exact hc1) (by rw [line_re]; exact hc2)
  rwa [line_re, line_im] at this
/-- **Step C, shift**: under RH the Perron integral on `Re s = 2` equals the one on `σ₀`. -/
theorem integral_F_shift (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h1 : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) :
    ∫ t : ℝ, F y ((σ₀ : ℂ) + t * I) = ∫ t : ℝ, F y ((2 : ℝ) + t * I) := by
  obtain ⟨K, hK0, hK⟩ := norm_F_le hRH h1 h2
  refine integral_vertical_eq_of_strip h2.le (differentiableOn_F hRH hy h1)
    (integrable_F_line hRH hy h1 h2 le_rfl h2.le)
    (integrable_F_line hRH hy h1 h2 h2.le le_rfl) ?_
  intro η hη
  set K' := K * max (y ^ σ₀) (y ^ (2 : ℝ)) with hK'
  have hK'0 : 0 < K' := by
    have : 0 < y ^ σ₀ := Real.rpow_pos_of_pos hy _
    positivity
  filter_upwards [eventually_ge_atTop (K' / η), eventually_ge_atTop (0 : ℝ)] with T hT hT0
  intro σ hσ1 hσ2
  have hyσ : y ^ σ ≤ max (y ^ σ₀) (y ^ (2 : ℝ)) := by
    rcases le_or_gt 1 y with hy1 | hy1
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hy1 hσ2)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hσ1)
  have hbound : ∀ u : ℝ, |u| = T → ‖F y ((σ : ℂ) + u * I)‖ ≤ η := by
    intro u hu
    have := hK y hy ((σ : ℂ) + u * I) (by rw [line_re]; exact hσ1) (by rw [line_re]; exact hσ2)
    rw [line_re, line_im, hu] at this
    have hT1 : (1 + T) ^ (-(3 / 2) : ℝ) ≤ (1 + T) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT2 : (1 + T) ^ (-1 : ℝ) = 1 / (1 + T) := by rw [Real.rpow_neg_one, one_div]
    have hT3 : K' * (1 / (1 + T)) ≤ η := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hη] at hT
      nlinarith
    calc ‖F y ((σ : ℂ) + u * I)‖ ≤ K * y ^ σ * (1 + T) ^ (-(3 / 2) : ℝ) := this
      _ ≤ K' * (1 + T) ^ (-1 : ℝ) := by
        rw [hK']
        apply mul_le_mul (mul_le_mul_of_nonneg_left hyσ hK0.le) hT1 (by positivity)
        positivity
      _ ≤ η := by rw [hT2]; exact hT3
  exact ⟨hbound T (abs_of_nonneg hT0), hbound (-T) (by rw [abs_neg, abs_of_nonneg hT0])⟩
lemma LSeries_moebius_eq_invZ {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = invZ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [invZ_eq hs1]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs
/-- **Step C**: the Cesàro–Perron formula for `μ` on the line `σ₀ ∈ (1/2, 2)`, under RH. -/
theorem cesaro_moebius_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, F N ((σ₀ : ℂ) + t * I) := by
  have hsum : Summable fun n : ℕ => ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 2))
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP := Erdos985.Analytic.PerronKernel.perron_weighted (fun n => (μ n : ℂ)) 2 (by norm_num)
    hsum N hN
  rw [hP, integral_F_shift hRH (by exact_mod_cast hN) h1 h2]
  congr 2
  funext t
  have hre : 1 < (((2 : ℝ) : ℂ) + t * I).re := by simp
  rw [LSeries_moebius_eq_invZ hre, F]
  push_cast
  ring
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Littlewood.lean

/-!
# Steps D–E: Littlewood's bound `M(x) = O(x^{1/2+ε})` under RH

Let `A(N) = ∑_{0<n<N} μ(n)(N - n)`. Then `M(N) = A(N+1) - A(N)` exactly (Step D), and by Step C

    M(N) = (1/2π) ∫ invZ(s) ((N+1)^{s+1} - N^{s+1}) / (s(s+1)) dt,   s = σ₀ + it.
Step E bounds the integrand pointwise. The difference `d = (N+1)^{s+1} - N^{s+1}` satisfies both
`‖d‖ ≤ 2 (N+1)^{σ+1}` and (mean value theorem) `‖d‖ ≤ ‖s+1‖ (N+1)^σ`, hence
`‖d‖ ≤ 2^θ (N+1)^{σ+θ} ‖s+1‖^{1-θ}` for `θ ∈ [0,1]`. With `‖invZ‖ ≪ (1+|t|)^ε` (Step A) the
integrand is `≪ (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`; `θ = 2ε` makes it integrable, and
`σ₀ = 1/2 + ε` gives `M(N) ≪ (N+1)^{1/2+3ε}`.
So no sharp-cutoff Perron formula is needed: the difference of two Cesàro means at consecutive
integers *is* the sharp sum, and the interpolation between the two bounds on `d` recovers the
convergence that the sharp kernel `y^s/s` lacks.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
open scoped ArithmeticFunction.Moebius

/-- `A(N) = ∑_{0<n<N} μ(n)(N - n) = ∑_{m<N} M(m)`. -/
noncomputable def cesA (N : ℕ) : ℂ := ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * ((N : ℂ) - n)
lemma cesA_eq_Icc (N : ℕ) : cesA N = ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * ((N : ℂ) - n) := by
  unfold cesA
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Ioo, Finset.mem_Icc, not_and, not_lt] at hn hn'
    have : n = N := by have := hn' (by omega); omega
    subst this
    simp
/-- **Step D**: `M(N) = A(N+1) - A(N)`. -/
theorem mertens_nat_eq (N : ℕ) : ((mertens N : ℤ) : ℂ) = cesA (N + 1) - cesA N := by
  have hI : Finset.Ioo 0 (N + 1) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [cesA, hI, cesA_eq_Icc, ← Finset.sum_sub_distrib, mertens, Nat.floor_natCast]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
theorem cesA_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    cesA N = (1 / (2 * Real.pi)) * ∫ t : ℝ, (N : ℂ) * F N ((σ₀ : ℂ) + t * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have : cesA N = (N : ℂ) * ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N) := by
    rw [cesA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  rw [this, cesaro_moebius_eq hRH h1 h2 N hN, integral_const_mul]
  ring
/-- `min`-interpolation: `z ≤ X`, `z ≤ Y` give `z ≤ X^θ Y^{1-θ}`. -/
lemma le_rpow_mul_rpow {z X Y θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hzX : z ≤ X) (hzY : z ≤ Y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : z ≤ X ^ θ * Y ^ (1 - θ) := by
  have hsplit : ∀ W : ℝ, 0 ≤ W → W = W ^ θ * W ^ (1 - θ) := fun W hW => by
    rw [← Real.rpow_add' hW (by norm_num), add_sub_cancel, Real.rpow_one]
  rcases le_total X Y with h | h
  · calc z ≤ X := hzX
      _ = X ^ θ * X ^ (1 - θ) := hsplit X hX
      _ ≤ X ^ θ * Y ^ (1 - θ) := by
        gcongr
  · calc z ≤ Y := hzY
      _ = Y ^ θ * Y ^ (1 - θ) := hsplit Y hY
      _ ≤ X ^ θ * Y ^ (1 - θ) := by gcongr
/-- `(N+1)·(N+1)^s - N·N^s`, bounded by the mean value theorem. -/
lemma norm_diff_le_mvt {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s + 1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : ∀ u ∈ Icc (N : ℝ) (N + 1), HasDerivWithinAt f ((s + 1) * (u : ℂ) ^ s) (Icc (N : ℝ) (N + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have := hasDerivAt_ofReal_cpow_const hu0 hs1
    rw [add_sub_cancel_right] at this
    exact this.hasDerivWithinAt
  have hb : ∀ u ∈ Ico (N : ℝ) (N + 1), ‖(s + 1) * (u : ℂ) ^ s‖ ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
    gcongr
    exact hu.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb ((N : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have hfeq : ∀ u : ℝ, 0 < u → f u = (u : ℂ) * (u : ℂ) ^ s := fun u hu => by
    simp only [f]
    rw [cpow_add _ _ (ofReal_ne_zero.2 hu.ne'), cpow_one, mul_comm]
  rw [hfeq _ (by linarith), hfeq _ hN0] at this
  push_cast at this ⊢
  linarith
lemma norm_diff_le_triv {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ 2 * ((N : ℝ) + 1) ^ (s.re + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ = ((N : ℝ) + 1) ^ (s.re + 1) := by
    rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_real, Real.norm_of_nonneg hN1.le,
      Real.rpow_add hN1, Real.rpow_one, mul_comm]
  have h2 : ‖(N : ℂ) * (N : ℂ) ^ s‖ ≤ ((N : ℝ) + 1) ^ (s.re + 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast h
      rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos hN0, Complex.norm_real, Real.norm_of_nonneg hN0.le]
      calc (N : ℝ) * (N : ℝ) ^ s.re = (N : ℝ) ^ (s.re + 1) := by
            rw [Real.rpow_add hN0, Real.rpow_one, mul_comm]
        _ ≤ ((N : ℝ) + 1) ^ (s.re + 1) :=
            Real.rpow_le_rpow hN0.le (by linarith) (by linarith)
  calc _ ≤ ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ + ‖(N : ℂ) * (N : ℂ) ^ s‖ :=
        norm_sub_le _ _
    _ ≤ _ := by rw [h1]; linarith
/-- **Step E**, pointwise: the difference integrand is `≤ K (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`. -/
theorem norm_diff_F_le (hRH : RiemannHypothesis) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) - (N : ℂ) * F N ((σ₀ : ℂ) + t * I)‖
        ≤ K * ((N : ℝ) + 1) ^ (σ₀ + θ) * (1 + |t|) ^ (ε - θ - 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH hε (δ := σ₀ - 1 / 2) (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  refine ⟨2 * C * 2 * 2 * (2 / m), by positivity, fun N hN t => ?_⟩
  set s : ℂ := (σ₀ : ℂ) + t * I with hsdef
  have hsre : s.re = σ₀ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hre0 : 0 < s.re := by linarith
  set u := 1 + |t| with hu
  have hu0 : 0 < u := by positivity
  set P : ℝ := (N : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  have ha : m * u / 2 ≤ ‖s‖ := by
    have := norm_ge_of_re_pos hre0
    rw [hsre, hsim] at this
    exact this
  have hb : u / 2 ≤ ‖s + 1‖ := by
    have := norm_add_one_ge hre0.le
    rwa [hsim] at this
  have ha0 : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hb
  -- the algebraic form of the difference
  set d : ℂ := ((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s with hd
  have hD : ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) s - (N : ℂ) * F N s = invZ s * d / (s * (s + 1)) := by
    simp only [F, hd]
    push_cast
    ring
  rw [hD, norm_div, norm_mul, norm_mul]
  -- bounds on the pieces
  have hinv : ‖invZ s‖ ≤ 2 * C * u ^ ε := by
    have := hC s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rw [hsim] at this
    refine this.trans ?_
    have : (|t| + 2) ^ ε ≤ 2 * u ^ ε := by
      calc (|t| + 2) ^ ε ≤ (2 * u) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hε.le
        _ = 2 ^ ε * u ^ ε := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ 2 * u ^ ε := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hε1
    nlinarith
  have hdX := norm_diff_le_triv hre0.le N
  have hdY := norm_diff_le_mvt hre0.le N hN
  rw [hsre] at hdX hdY
  have hdI := le_rpow_mul_rpow (by positivity) (by positivity) hdX hdY hθ0 hθ1
  have hPexp : P ^ ((σ₀ + 1) * θ) * P ^ (σ₀ * (1 - θ)) = P ^ (σ₀ + θ) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hθ1
  have hdI' : ‖d‖ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
    calc ‖d‖ ≤ (2 * P ^ (σ₀ + 1)) ^ θ * (‖s + 1‖ * P ^ σ₀) ^ (1 - θ) := hdI
      _ = 2 ^ θ * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← hPexp]
        ring
      _ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by gcongr
  have hbθ : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ ≤ 2 * u ^ (-θ) := by
    have e1 : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ = (‖s + 1‖ ^ θ)⁻¹ := by
      rw [Real.rpow_sub hb0, Real.rpow_one]
      have : 0 < ‖s + 1‖ ^ θ := Real.rpow_pos_of_pos hb0 θ
      field_simp
    have e2 : ((u / 2) ^ θ)⁻¹ = 2 ^ θ * u ^ (-θ) := by
      rw [Real.div_rpow hu0.le (by norm_num), Real.rpow_neg hu0.le]
      have : 0 < u ^ θ := Real.rpow_pos_of_pos hu0 θ
      have : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
      field_simp
    rw [e1]
    calc (‖s + 1‖ ^ θ)⁻¹ ≤ ((u / 2) ^ θ)⁻¹ := by
          apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
          exact Real.rpow_le_rpow (by positivity) hb hθ0
      _ = 2 ^ θ * u ^ (-θ) := e2
      _ ≤ 2 * u ^ (-θ) := by gcongr
  have ha' : 1 / ‖s‖ ≤ 2 / m * u ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    calc 1 / ‖s‖ ≤ 1 / (m * u / 2) := one_div_le_one_div_of_le (by positivity) ha
      _ = 2 / m * u⁻¹ := by field_simp
  have hinv0 : 0 ≤ 2 * C * u ^ ε := by positivity
  calc ‖invZ s‖ * ‖d‖ / (‖s‖ * ‖s + 1‖)
      = ‖invZ s‖ * ‖d‖ * (1 / ‖s‖) * (1 / ‖s + 1‖) := by field_simp
    _ ≤ (2 * C * u ^ ε) * (2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ))) * (1 / ‖s‖) *
          (1 / ‖s + 1‖) := by gcongr
    _ = (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (1 / ‖s‖) *
          (‖s + 1‖ ^ (1 - θ) / ‖s + 1‖) := by ring
    _ ≤ (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (2 / m * u ^ (-1 : ℝ)) *
          (2 * u ^ (-θ)) := by gcongr
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * (u ^ ε * u ^ (-1 : ℝ) * u ^ (-θ)) := by ring
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * u ^ (ε - θ - 1) := by
        rw [show ε - θ - 1 = ε + (-1) + (-θ) by ring, Real.rpow_add hu0, Real.rpow_add hu0]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Main.lean

/-!
# Step F: assembly of Littlewood's theorem `RH ⇒ M(x) = O(x^{1/2+ε})`
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
/-- Under RH, for `0 < ε ≤ 1/4`: `|M(N)| ≤ K (N+1)^{1/2+3ε}` for all `N ≥ 1`. -/
theorem abs_mertens_nat_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      |(mertens N : ℝ)| ≤ K * ((N : ℝ) + 1) ^ (1 / 2 + 3 * ε) := by
  set σ₀ : ℝ := 1 / 2 + ε with hσ₀
  have h1 : 1 / 2 < σ₀ := by linarith
  have h2 : σ₀ < 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_diff_F_le hRH hε (by linarith) (θ := 2 * ε) (by linarith)
    (by linarith) h1 h2
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + ε)) with hJ
  have hint : Integrable fun t : ℝ => (1 + |t|) ^ (-(1 + ε)) := by
    simpa using Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow
      (show (1 : ℝ) < 1 + ε by linarith) 0
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * K * J + 1, by positivity, fun N hN => ?_⟩
  have hpos : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < M := fun M hM => by exact_mod_cast hM
  have e := mertens_nat_eq N
  have hi1 : Integrable fun t : ℝ =>
      ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ (by omega)) h1 h2 le_rfl h2.le).const_mul _
  have hi2 : Integrable fun t : ℝ => (N : ℂ) * F N ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ hN) h1 h2 le_rfl h2.le).const_mul _
  rw [cesA_eq hRH h1 h2 (N + 1) (by omega), cesA_eq hRH h1 h2 N hN, ← mul_sub,
    ← integral_sub hi1 hi2] at e
  have hnorm : |(mertens N : ℝ)| = ‖((mertens N : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  set β : ℝ := 1 / 2 + 3 * ε
  have hβ : σ₀ + 2 * ε = β := by rw [hσ₀]; ring
  have hexp : ε - 2 * ε - 1 = -(1 + ε) := by ring
  have hbound : ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
      (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖ ≤ K * ((N : ℝ) + 1) ^ β * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun t => ?_)
    have := hK N hN t
    rwa [hβ, hexp] at this
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, e, norm_mul, hpi]
  have hP : 0 ≤ ((N : ℝ) + 1) ^ β := by positivity
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
        (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖
      ≤ 1 / (2 * Real.pi) * (K * ((N : ℝ) + 1) ^ β * J) := by gcongr
    _ = (1 / (2 * Real.pi) * K * J) * ((N : ℝ) + 1) ^ β := by ring
    _ ≤ (1 / (2 * Real.pi) * K * J + 1) * ((N : ℝ) + 1) ^ β := by nlinarith
/-- **Littlewood (1912)**: under RH, `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
theorem mertens_of_RH (hRH : RiemannHypothesis) : MertensBound := by
  intro ε' hε'
  set ε := min (ε' / 3) (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε3 : 3 * ε ≤ ε' := by have := min_le_left (ε' / 3) (1 / 4); linarith
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := abs_mertens_nat_le hRH hε0 hε4
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm : mertens x = mertens (N : ℝ) := by
    rw [mertens, mertens, Nat.floor_natCast]
  set β : ℝ := 1 / 2 + 3 * ε with hβdef
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), hm]
  have h1 := hK N hN
  have h2 : ((N : ℝ) + 1) ^ β ≤ (2 * x) ^ β :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h3 : (2 * x) ^ β = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx0.le
  have h4 : (2 : ℝ) ^ β ≤ 4 := by
    calc (2 : ℝ) ^ β ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hβdef]; linarith)
      _ = 4 := by norm_num
  have h5 : x ^ β ≤ x ^ (1 / 2 + ε') := Real.rpow_le_rpow_of_exponent_le hx (by rw [hβdef]; linarith)
  have hxβ : 0 ≤ x ^ β := by positivity
  calc |(mertens (N : ℝ) : ℝ)| ≤ K * ((N : ℝ) + 1) ^ β := h1
    _ ≤ K * (2 ^ β * x ^ β) := by rw [← h3]; gcongr
    _ ≤ K * (4 * x ^ (1 / 2 + ε')) := by gcongr
    _ = 4 * K * x ^ (1 / 2 + ε') := by ring
end Mertens

end
end

-- XiZero
section

/- Excerpt used for the existence of a nontrivial zeta zero.
   Credit @tmarkovich, Apache-2.0. The problem import was removed.
   The namespace now ends after the existence proof. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/oeis-a055615.lean#L11-L347
open Complex Set Filter MeasureTheory HurwitzZeta Topology

namespace OMA.Z55615

lemma fmod (t : ℝ) (ht : 0 < t) : ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif t = (r : ℂ) := by
  have hk : ∀ x : ℝ, 0 < x → 1 ≤ evenKernel 0 x := by
    intro x hx
    have h := hasSum_int_evenKernel 0 hx
    have := le_hasSum h 0 (fun j _ => (Real.exp_pos _).le)
    simpa using this
  rcases lt_trichotomy t 1 with h | rfl | h
  · refine ⟨evenKernel 0 t - t ^ (-(1 / 2) : ℝ), ?_, ?_⟩
    · rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero, Real.rpow_neg ht.le, one_div (t ^ _)]
      have := hk (1 / t) (by positivity)
      have h2 : (0 : ℝ) < (t ^ (1 / 2 : ℝ))⁻¹ := by positivity
      nlinarith
    · rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (by simp [h.le]), indicator_of_mem (by simp [ht, h])]
      simp [hurwitzEvenFEPair]
  · exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · refine ⟨evenKernel 0 t - 1, by linarith [hk t ht], ?_⟩
    rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (by simpa using h), indicator_of_notMem (by simp [h.le])]
    simp [hurwitzEvenFEPair]

noncomputable def K (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (x - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖

lemma conv (s : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (hurwitzEvenFEPair 0).f_modif t) (Ioi 0) :=
  ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s).1

lemma K_int (x : ℝ) : IntegrableOn (fun t : ℝ => t ^ (x - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((x : ℂ) - 1) • (hurwitzEvenFEPair 0).f_modif t‖) (Ioi 0) := (conv x).norm
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [norm_smul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

lemma L_le (s : ℂ) : ‖(hurwitzEvenFEPair 0).Λ₀ s‖ ≤ K s.re := by
  rw [WeakFEPair.Λ₀, mellin, K]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [norm_smul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

lemma L_real (x : ℝ) : (hurwitzEvenFEPair 0).Λ₀ (x : ℂ) = (K x : ℂ) := by
  rw [WeakFEPair.Λ₀, mellin, K, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  obtain ⟨r, hr, h⟩ := fmod t ht
  simp only [h]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, smul_eq_mul, ofReal_mul, ofReal_cpow (le_of_lt ht)]
  push_cast; rfl

lemma K_nonneg (x : ℝ) : 0 ≤ K x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)

lemma K_conv (a b x : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) : K x ≤ K a + K b := by
  rw [K, K, K, ← integral_add (K_int a) (K_int b)]
  refine setIntegral_mono_on (K_int x) ((K_int a).add (K_int b)) measurableSet_Ioi fun t ht => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ht' : (0 : ℝ) < t := ht
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith : a - 1 ≤ x - 1)
    linarith [Real.rpow_nonneg ht'.le (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : x - 1 ≤ b - 1)
    linarith [Real.rpow_nonneg ht'.le (a - 1)]

lemma L0_real (x : ℝ) : completedRiemannZeta₀ (x : ℂ) = ((K (x / 2) / 2 : ℝ) : ℂ) := by
  rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, L_real]
  push_cast; rfl

lemma L0_le (k : ℕ) (s : ℂ) (h1 : 1 - 2 * (k : ℝ) ≤ s.re) (h2 : s.re ≤ 2 * k) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ ((2 * k : ℝ) : ℂ)‖ := by
  have e1 : ‖completedRiemannZeta₀ s‖ ≤ K (s.re / 2) / 2 := by
    rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, norm_div, Complex.norm_ofNat]
    have := L_le (s / 2)
    rw [show (s / 2).re = s.re / 2 by simp] at this
    linarith
  have e2 := K_conv ((1 - 2 * (k : ℝ)) / 2) (2 * k / 2) (s.re / 2) (by linarith) (by linarith)
  have e3 : K ((1 - 2 * (k : ℝ)) / 2) = K (2 * k / 2) := by
    have a := L0_real (1 - 2 * (k : ℝ))
    have b := L0_real (2 * (k : ℝ))
    rw [show ((1 - 2 * (k : ℝ) : ℝ) : ℂ) = 1 - ((2 * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      completedRiemannZeta₀_one_sub, b] at a
    have := ofReal_injective a
    linarith
  rw [L0_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [K_nonneg (2 * (k : ℝ) / 2)])]
  linarith

lemma zeta_le (k : ℕ) (hk : 1 ≤ k) : ‖riemannZeta ((2 * k : ℕ) : ℂ)‖ ≤ 2 := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  have hb : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  refine (tsum_of_norm_bounded hb fun n => ?_).trans ?_
  · rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : 2 * k ≠ 0 := by omega
      simp [this]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ this (by omega)
  · nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma L0_even (k : ℕ) (hk : 1 ≤ k) : ‖completedRiemannZeta₀ ((2 * k : ℝ) : ℂ)‖ ≤ 4 * (k : ℝ) ^ k := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : ((2 * k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * (k : ℝ)) ≠ 0)
  have hGne : Gammaℝ ((2 * k : ℝ) : ℂ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [ofReal_re]; positivity)
  have hz : completedRiemannZeta ((2 * k : ℝ) : ℂ) = riemannZeta ((2 * k : ℝ) : ℂ) * Gammaℝ ((2 * k : ℝ) : ℂ) := by
    rw [riemannZeta_def_of_ne_zero hne, div_mul_cancel₀ _ hGne]
  have hG : ‖Gammaℝ ((2 * k : ℝ) : ℂ)‖ ≤ (k - 1).factorial := by
    rw [Gammaℝ_def, norm_mul]
    have e1 : ‖(Real.pi : ℂ) ^ (-((2 * k : ℝ) : ℂ) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp
      linarith
    have e2 : Complex.Gamma (((2 * k : ℝ) : ℂ) / 2) = ((k - 1).factorial : ℂ) := by
      rw [← Complex.Gamma_nat_eq_factorial]
      congr 1
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [e2, Complex.norm_natCast]
    have : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith
  have hzl := zeta_le k hk
  rw [show (((2 * k : ℕ) : ℂ)) = ((2 * k : ℝ) : ℂ) by push_cast; ring] at hzl
  have hfac : ((k - 1).factorial : ℝ) ≤ (k : ℝ) ^ k := by
    have : (k - 1).factorial ≤ k ^ k := (Nat.factorial_le (by omega)).trans (Nat.factorial_le_pow k)
    exact_mod_cast this
  have h1k : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hkr
  have e0 := completedRiemannZeta_eq ((2 * k : ℝ) : ℂ)
  have e0' : completedRiemannZeta₀ ((2 * k : ℝ) : ℂ) =
      riemannZeta ((2 * k : ℝ) : ℂ) * Gammaℝ ((2 * k : ℝ) : ℂ) + ((1 / (2 * k) + 1 / (1 - 2 * k) : ℝ) : ℂ) := by
    rw [← hz, e0]; push_cast; ring
  rw [e0']
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hab : |(1 / (2 * k) + 1 / (1 - 2 * k) : ℝ)| ≤ 2 := by
    have a1 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
    have a2 : (1 : ℝ) / (2 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have a3 : (1 : ℝ) / (1 - 2 * k) = -(1 / (2 * k - 1)) := by rw [← neg_sub, div_neg]
    have a4 : (0 : ℝ) ≤ 1 / (2 * k - 1) := div_nonneg zero_le_one (by linarith)
    have a5 : (1 : ℝ) / (2 * k - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [a3, abs_le]; constructor <;> linarith
  have : ‖riemannZeta ((2 * k : ℝ) : ℂ)‖ * ‖Gammaℝ ((2 * k : ℝ) : ℂ)‖ ≤ 2 * (k : ℝ) ^ k :=
    mul_le_mul hzl (hG.trans hfac) (norm_nonneg _) (by norm_num)
  linarith

noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xi_diff : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

lemma xi_eq (s : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp; ring

lemma xi_two : xi 2 = Real.pi / 3 := by
  rw [xi_eq 2 (by norm_num) (by norm_num)]
  have hG : Gammaℝ 2 ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hz : completedRiemannZeta 2 = riemannZeta 2 * Gammaℝ 2 := by
    rw [riemannZeta_def_of_ne_zero (by norm_num), div_mul_cancel₀ _ hG]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hz, riemannZeta_two, Gammaℝ_def, show (-2 / 2 : ℂ) = -1 by norm_num, show (2 / 2 : ℂ) = 1 by norm_num,
    Complex.Gamma_one, Complex.cpow_neg_one]
  field_simp; norm_num

lemma xi_bound (N : ℕ) (hN : 1 ≤ N) (z : ℂ) (hz : ‖z‖ ≤ N) : ‖xi (1 / 2 + z)‖ ≤ 40 * (N : ℝ) ^ (N + 2) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hr : (1 / 2 + z).re = 1 / 2 + z.re := by simp
  have h0 := L0_le N (1 / 2 + z) (by rw [hr]; linarith [hre.1]) (by rw [hr]; linarith [hre.2])
  have h1 := L0_even N hN
  have a1 : ‖(1 / 2 + z : ℂ)‖ ≤ 2 * N := by
    have := norm_add_le (1 / 2 : ℂ) z
    norm_num at this ⊢; linarith
  have a2 : ‖(1 / 2 + z - 1 : ℂ)‖ ≤ 2 * N := by
    have := norm_add_le (-(1 / 2) : ℂ) z
    rw [show (1 / 2 + z - 1 : ℂ) = -(1 / 2) + z by ring]
    norm_num at this ⊢; linarith
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ (N + 2) := one_le_pow₀ hNr
  rw [xi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_one]
  have : ‖(1 / 2 + z : ℂ)‖ * ‖(1 / 2 + z - 1 : ℂ)‖ * ‖completedRiemannZeta₀ (1 / 2 + z)‖ ≤
      2 * N * (2 * N) * (8 * (N : ℝ) ^ N) := by
    gcongr
    linarith
  have e : 2 * N * (2 * N) * (8 * (N : ℝ) ^ N) = 32 * (N : ℝ) ^ (N + 2) := by ring
  linarith

lemma xi_zero : ∃ s : ℂ, xi s = 0 := by
  by_contra hno
  push Not at hno
  set X : ℂ → ℂ := fun z => xi (1 / 2 + z) with hX
  have hXd : Differentiable ℂ X := xi_diff.comp (differentiable_id.const_add _)
  have hXn : ∀ z, X z ≠ 0 := fun z => hno _
  set L : ℂ → ℂ := fun z => deriv X z / X z with hL
  have hXd' : Differentiable ℂ (deriv X) := fun z => (hXd.analyticAt z).deriv.differentiableAt
  have hLd : Differentiable ℂ L := fun z => (hXd' z).div (hXd z) (hXn z)
  set c0 : ℝ := Real.log ‖X 0‖
  have key : ∀ z₀ : ℂ, ∀ N : ℕ, 1 ≤ N → ‖z₀‖ ≤ N / 4 →
      ‖deriv L z₀‖ ≤ 64 * (|c0| + 4 + (N + 2) * Real.log N) / (N : ℝ) ^ 2 := by
    intro z₀ N hN hz₀
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨h, h0, hh⟩ := (hLd.differentiableOn (s := Metric.ball 0 (N : ℝ))).isExactOn_ball.with_val_at 0 0
    have hexp : ∀ z ∈ Metric.ball (0 : ℂ) N, X z = X 0 * Complex.exp (h z) := by
      have hd : ∀ z ∈ Metric.ball (0 : ℂ) N, HasDerivAt (fun z => X z * Complex.exp (-h z)) 0 z := by
        intro z hz
        have := (hXd z).hasDerivAt.mul ((hh z hz).neg.cexp)
        refine this.congr_deriv ?_
        simp only [hL]
        have := hXn z
        field_simp; ring
      intro z hz
      have hc := (convex_ball (0 : ℂ) (N : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun z => X z * Complex.exp (-h z))
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          exact (hd w hw).hasFDerivAt.fderiv.trans (by ext; simp))
        hz (Metric.mem_ball_self (by linarith))
      simp only [h0, neg_zero, Complex.exp_zero, mul_one] at hc
      rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    set M : ℝ := |c0| + 4 + (N + 2) * Real.log N with hM
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNr
    have hMp : 0 < M := by positivity
    have hre : MapsTo h (Metric.ball 0 (N : ℝ)) {z | z.re ≤ M} := by
      intro z hz
      have hz' : ‖z‖ ≤ N := (mem_ball_zero_iff.mp hz).le
      have b := xi_bound N hN z hz'
      have e : ‖X z‖ = ‖X 0‖ * Real.exp (h z).re := by
        rw [hexp z hz, norm_mul, Complex.norm_exp]
      have hpos : 0 < ‖X 0‖ := norm_pos_iff.mpr (hXn 0)
      have e2 : Real.log ‖X z‖ = c0 + (h z).re := by
        rw [e, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have e3 : Real.log ‖X z‖ ≤ Real.log (40 * (N : ℝ) ^ (N + 2)) :=
        Real.log_le_log (norm_pos_iff.mpr (hXn z)) b
      have e4 : Real.log (40 * (N : ℝ) ^ (N + 2)) = Real.log 40 + (N + 2) * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have e5 : Real.log 40 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (40 : ℝ) ≤ 2.7 ^ 4 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      show (h z).re ≤ M
      have := neg_abs_le c0
      rw [hM]; linarith
    have hdiff : DifferentiableOn ℂ h (Metric.ball 0 (N : ℝ)) := fun z hz =>
      (hh z hz).differentiableAt.differentiableWithinAt
    have hbd : ∀ z : ℂ, ‖z‖ ≤ N / 2 → ‖h z‖ ≤ 2 * M := by
      intro z hz
      have hzb : z ∈ Metric.ball (0 : ℂ) (N : ℝ) := by rw [mem_ball_zero_iff]; linarith
      refine (Complex.borelCaratheodory_zero hMp hdiff hre (by linarith) hzb h0).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsub : Metric.closedBall z₀ ((N : ℝ) / 4) ⊆ Metric.ball 0 (N : ℝ) := by
      intro w hw
      rw [mem_closedBall_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - z₀) z₀
      rw [sub_add_cancel] at this; linarith
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z₀) (R := (N : ℝ) / 4) (C := 2 * M)
      (f := h) 2 (by linarith)
      ((hdiff.mono hsub).diffContOnCl_ball subset_rfl)
      (fun z hz => hbd z (by
        rw [mem_sphere_iff_norm] at hz
        have := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at this; linarith))
    have hz₀b : z₀ ∈ Metric.ball (0 : ℂ) (N : ℝ) := hsub (Metric.mem_closedBall_self (by linarith))
    have hd2 : iteratedDeriv 2 h z₀ = deriv L z₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀b] with w hw
      exact (hh w hw).deriv
    rw [hd2] at hcau
    refine hcau.trans (le_of_eq ?_)
    norm_num; field_simp; ring
  have hL0 : ∀ z, deriv L z = 0 := by
    intro z
    have hlim : Tendsto (fun N : ℕ => 64 * (|c0| + 4 + ((N : ℝ) + 2) * Real.log N) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      have t1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
      have t2 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      have t3 := ((t1.mul t1).const_mul (64 * (|c0| + 4))).add ((t2.const_mul 64).add ((t2.mul t1).const_mul 128))
      simp only [mul_zero, add_zero] at t3
      refine t3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp; ring
    have hle : ‖deriv L z‖ ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      obtain ⟨N0, hN0⟩ := exists_nat_ge (4 * ‖z‖)
      filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
      refine key z N ((le_max_right _ _).trans hN) ?_
      have : (N0 : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
      linarith
    exact norm_le_zero_iff.mp hle
  have hLc : ∀ z, L z = L 0 := fun z => is_const_of_deriv_eq_zero hLd hL0 z 0
  set b := L 0
  have hform : ∀ z, X z = X 0 * Complex.exp (b * z) := by
    have hd : ∀ z, HasDerivAt (fun z => X z * Complex.exp (-(b * z))) 0 z := by
      intro z
      have := (hXd z).hasDerivAt.mul (((hasDerivAt_id z).const_mul b).neg.cexp)
      refine this.congr_deriv ?_
      have hb : deriv X z = b * X z := by
        have := hLc z
        simp only [hL] at this
        rw [div_eq_iff (hXn z)] at this
        exact this
      simp only [hb, id]; ring
    intro z
    have hc := is_const_of_deriv_eq_zero (f := fun z => X z * Complex.exp (-(b * z)))
      (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hc
    rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have x1 : X (1 / 2) = 1 := by simp only [hX]; norm_num [xi]
  have x0 : X (-(1 / 2)) = 1 := by simp only [hX]; norm_num [xi]
  have x2 : X (3 / 2) = Real.pi / 3 := by simp only [hX]; rw [← xi_two]; norm_num
  rw [hform] at x1 x0 x2
  have hq : Complex.exp (b * (3 / 2)) = Complex.exp (b * (1 / 2)) * (Complex.exp (b * (1 / 2)) * Complex.exp (b * (1 / 2))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hq2 : Complex.exp (b * (1 / 2)) * Complex.exp (b * -(1 / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hX0 := hXn 0
  have hsq : Complex.exp (b * (1 / 2)) * Complex.exp (b * (1 / 2)) = 1 := by
    have : X 0 * Complex.exp (b * (1 / 2)) = X 0 * Complex.exp (b * -(1 / 2)) := x1.trans x0.symm
    have := mul_left_cancel₀ hX0 this
    rw [← this] at hq2; exact hq2
  rw [hq, hsq, mul_one, x1] at x2
  have : (3 : ℝ) = Real.pi := by
    have h3 : ((3 : ℝ) : ℂ) = (Real.pi : ℂ) := by
      push_cast; linear_combination 3 * x2
    exact_mod_cast h3
  linarith [Real.pi_gt_three]
end OMA.Z55615
end

-- ZetaBridge
section

/-! Close the zeta input without assuming the Riemann hypothesis.
    The critical-line implication is used only in its own branch. -/
namespace OMA.S_mo_369717
open OMA.Z55615 Filter

theorem xi_zero_to_zeta {s : ℂ} (h : xi s = 0) : riemannZeta s = 0 := by
  have a : s ≠ 0 := by rintro rfl; simp [xi] at h
  have b : s ≠ 1 := by rintro rfl; simp [xi] at h
  rw [xi_eq _ a b] at h
  have c := (mul_eq_zero.mp h).resolve_left (mul_ne_zero a (sub_ne_zero.mpr b))
  rw [riemannZeta_def_of_ne_zero a,c,zero_div]

theorem xi_zero_in_strip {s : ℂ} (h : xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  have up (z : ℂ) (hz : xi z = 0) : z.re < 1 := by
    by_contra! he
    exact riemannZeta_ne_zero_of_one_le_re he (xi_zero_to_zeta hz)
  have a := up (1-s) ((xi_symm s).trans h)
  rw [Complex.sub_re,Complex.one_re] at a
  exact ⟨by linarith,up _ h⟩

theorem xi_from_zeta {s : ℂ} (h : riemannZeta s = 0)
    (ha : s ≠ 0) (hb : s ≠ 1) (hg : Complex.Gammaℝ s ≠ 0) : xi s = 0 := by
  rw [riemannZeta_def_of_ne_zero ha] at h
  have e := (div_eq_zero_iff.mp h).resolve_right hg
  rw [xi_eq _ ha hb,e,mul_zero]

theorem zeros_realized : Zeros.Nonempty := by
  obtain ⟨s,hs⟩ := OMA.Z55615.xi_zero
  have e := xi_zero_in_strip hs
  exact ⟨s.re,s,xi_zero_to_zeta hs,e.1,e.2,rfl⟩

theorem zeros_symmetric : ∀ r ∈ Zeros, 1 - r ∈ Zeros := by
  rintro _ ⟨s,h,lo,up,rfl⟩
  have a : s ≠ 0 := by rintro rfl; simp at lo
  have b : s ≠ 1 := by rintro rfl; simp at up
  have c := xi_from_zeta h a b (Complex.Gammaℝ_ne_zero_of_re_pos lo)
  have e := (xi_symm s).trans c
  have f := xi_zero_in_strip e
  exact ⟨1-s,xi_zero_to_zeta e,f.1,f.2,by simp⟩

theorem strip_implies_rh (h : RHStrip) : _root_.RiemannHypothesis := by
  intro s hs ht h1
  have ha : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have hg : Complex.Gammaℝ s ≠ 0 := by
    intro he
    obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    cases n with
    | zero => exact ha (by simpa using hn)
    | succ n =>
      apply ht
      refine ⟨n,?_⟩
      rw [hn]
      push_cast
      ring
  have strip := xi_zero_in_strip (xi_from_zeta hs ha h1 hg)
  exact h _ ⟨s,hs,strip.1,strip.2,rfl⟩

theorem unconditionalZeta : ClassicalZeta := by
  refine ⟨zeros_realized,zeros_symmetric,?_⟩
  intro rh
  obtain ⟨C,hC⟩ := (Mertens.mertens_of_RH (strip_implies_rh rh) (1/8) (by norm_num)).bound
  have big := (tendsto_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).eventually
    (eventually_ge_atTop C)
  filter_upwards [hC,big,eventually_ge_atTop (1:ℝ)] with x hc hb hx
  have xp : 0 < x := by linarith
  change C ≤ x ^ (1/8:ℝ) at hb
  change ‖(mertens x:ℝ)‖ ≤ C * ‖x ^ (1/2 + 1/8:ℝ)‖ at hc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _)] at hc
  apply hc.trans
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x ^ (1/2+1/8:ℝ))).trans
  rw [←Real.rpow_add xp]
  norm_num

theorem endpointProved :
    ∃ p : ℝ, 0.496 ≤ p ∧ p < zeroSupremum ∧
      ∀ᶠ x : ℝ in atTop, |(mertens (Real.sqrt x):ℝ)| ≤ x ^ p :=
  endpoint unconditionalZeta

theorem twoInputs (m : MobiusDecay) (r : LongDyadic) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  threeInputs m unconditionalZeta r

end OMA.S_mo_369717
end

-- ReciprocalKernel
section

/- Excerpt for an independent check of the explicit reciprocal exponential sum estimate.
   Apache-2.0. The original problem import was dropped. The namespace is closed here
   with two exposed definitions for the audit and the transitive axioms printed. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/oeis-a239622.lean#L20-L718
-- Credit: @carterleffen

namespace A304916ExpSum

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators
open Finset Real Complex

-- ### Section 1: Additive character `e(x) = exp(2πi x)` and cotangent identity

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_eq_exp_mul (h : ℝ) (k d : ℕ) :
    Complex.exp (((h * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
      e (h * (k : ℝ) / (d : ℝ)) := by
  simp only [e]
  congr 1
  push_cast
  ring

private noncomputable def cotPi (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) / Real.sin (Real.pi * x)

private lemma cotPi_add_one (x : ℝ) : cotPi (x + 1) = cotPi x := by
  simp only [cotPi, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private lemma cotPi_add_int (x : ℝ) (k : ℤ) : cotPi (x + (k : ℝ)) = cotPi x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, cotPi_add_one]
    simpa using ih
  | pred n ih =>
    have h1 : cotPi (x - (n : ℝ) - 1 + 1) = cotPi (x - (n : ℝ) - 1) := cotPi_add_one _
    have h2 : x - (n : ℝ) - 1 + 1 = x - (n : ℝ) := by ring
    rw [h2] at h1
    push_cast
    rw [show x + (-(n : ℝ) - 1) = x - (n : ℝ) - 1 by ring, ← h1]
    simpa [sub_eq_add_neg] using ih

private lemma sin_pi_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
    (by nlinarith [Real.pi_pos])

private lemma sin_pi_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi]
  linarith

private lemma cotPi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    cotPi y ≤ cotPi x := by
  have hsx : 0 < Real.sin (Real.pi * x) := sin_pi_pos hx0 (lt_of_le_of_lt hxy hy1)
  have hsy : 0 < Real.sin (Real.pi * y) := sin_pi_pos (lt_of_lt_of_le hx0 hxy) hy1
  rw [cotPi, cotPi, div_le_div_iff₀ hsy hsx]
  have hsub : Real.sin (Real.pi * (y - x)) =
      Real.sin (Real.pi * y) * Real.cos (Real.pi * x) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) := by
    rw [mul_sub, Real.sin_sub]
  have hnn : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxy))
      (by nlinarith [Real.pi_pos])
  linarith

private lemma cotPi_one_sub (x : ℝ) : cotPi (1 - x) = -cotPi x := by
  simp only [cotPi, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma abs_cotPi_le {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hxlo : δ ≤ x) (hxhi : x ≤ 1 - δ) : |cotPi x| ≤ 1 / (2 * δ) := by
  have hlo : -cotPi δ ≤ cotPi x := by
    rw [← cotPi_one_sub]
    exact cotPi_antitone (lt_of_lt_of_le hδ0 hxlo) hxhi (by linarith)
  have hhi : cotPi x ≤ cotPi δ :=
    cotPi_antitone hδ0 hxlo (by linarith)
  have hsin : 2 * δ ≤ Real.sin (Real.pi * δ) := sin_pi_ge_two_mul hδ0.le hδ1
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := by linarith
  have hbound : cotPi δ ≤ 1 / (2 * δ) := by
    rw [cotPi, div_le_div_iff₀ hsin_pos (by positivity)]
    nlinarith [Real.cos_le_one (Real.pi * δ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma e_add_one_eq_neg_I_cotPi {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    e θ + 1 = -(Complex.I * ((cotPi θ : ℝ) : ℂ)) * (e θ - 1) := by
  have h2 : e θ = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    simp only [e]
    congr 1
    push_cast
    ring
  set z := Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)
  set w := Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I))
  have hzw : z * w = 1 := by
    simp only [z, w, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hz_add : z + w = 2 * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have hz_sub : z - w = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have he1 : e θ + 1 = z * (z + w) := by rw [h2, mul_add, hzw]
  have he2 : e θ - 1 = z * (z - w) := by rw [h2, mul_sub, hzw]
  rw [he1, he2, hz_add, hz_sub, cotPi, Complex.ofReal_div]
  have hsinC : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]
  ring_nf
  simp [Complex.I_sq]

private lemma e_pair_eq_cotPi {u : ℕ → ℝ} {n : ℕ}
    (hsin : Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0) :
    e (u (n + 1)) + e (u n) =
      -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) * (e (u (n + 1)) - e (u n)) := by
  have hstep : e (u (n + 1)) = e (u (n + 1) - u n) * e (u n) := by
    rw [← e_add, sub_add_cancel]
  rw [hstep]
  calc
    e (u (n + 1) - u n) * e (u n) + e (u n)
        = (e (u (n + 1) - u n) + 1) * e (u n) := by ring
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) - 1) * e (u n) := by rw [e_add_one_eq_neg_I_cotPi hsin]
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) * e (u n) - e (u n)) := by ring

-- ### Section 2: Summation by parts and Kusmin-Landau inequality

private lemma abel_sum_diff (c : ℕ → ℝ) (f : ℕ → ℂ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Ico a b, (c n : ℂ) * (f (n + 1) - f n) =
      (c (b - 1) : ℂ) * f b - (c a : ℂ) * f a -
        ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * f (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1 : a + (k + 1) + 1 - 1 = a + k + 1 := by omega
    have h2 : a + k + 1 - 1 = a + k := by omega
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k + 1), ih (by omega),
      show a + k + 1 + 1 - 1 = a + k + 1 by omega, h2,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k)]
    push_cast
    ring

private lemma sum_Ico_sub_telescope (c : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (c n - c (n + 1)) = c a - c b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k), ih (by omega)]
    ring

private lemma kusmin_landau {u : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℤ}
    (hrange : ∀ n ∈ Ico a b, (k : ℝ) + δ ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ (k : ℝ) + 1 - δ)
    (hmono : ∀ n ∈ Ico a (b - 1), u (n + 1) - u n ≤ u (n + 2) - u (n + 1)) :
    ‖∑ n ∈ Icc a b, e (u n)‖ ≤ 1 + 1 / δ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [e_norm]
    positivity
  · let c : ℕ → ℝ := fun n => cotPi (u (n + 1) - u n)
    have hshift : ∀ n ∈ Ico a b, δ ≤ (u (n + 1) - u n) - (k : ℝ) ∧
        (u (n + 1) - u n) - (k : ℝ) ≤ 1 - δ := by
      intro n hn
      have h := hrange n hn
      constructor <;> linarith
    have hc_eq : ∀ n ∈ Ico a b, c n = cotPi ((u (n + 1) - u n) - (k : ℝ)) := by
      intro n _
      dsimp only [c]
      rw [← cotPi_add_int ((u (n + 1) - u n) - (k : ℝ)) k, sub_add_cancel]
    have hsin : ∀ n ∈ Ico a b, Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0 := by
      intro n hn
      have hsh := hshift n hn
      have hpos : 0 < Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) :=
        sin_pi_pos (by linarith) (by linarith)
      intro hz
      have hper : Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) = 0 := by
        have hrew : Real.pi * ((u (n + 1) - u n) - (k : ℝ)) =
            Real.pi * (u (n + 1) - u n) + (-k : ℤ) * Real.pi := by push_cast; ring
        rw [hrew, Real.sin_add_int_mul_pi, hz]
        simp
      linarith
    have hc_bound : ∀ n ∈ Ico a b, |c n| ≤ 1 / (2 * δ) := by
      intro n hn
      rw [hc_eq n hn]
      exact abs_cotPi_le hδ0 hδ1 (hshift n hn).1 (hshift n hn).2
    have hc_anti : ∀ n ∈ Ico a (b - 1), c (n + 1) ≤ c n := by
      intro n hn
      have hn1 : n ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      have hn2 : n + 1 ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      rw [hc_eq n hn1, hc_eq (n + 1) hn2]
      have hm := hmono n hn
      exact cotPi_antitone (by linarith [(hshift n hn1).1]) (by linarith)
        (by linarith [(hshift (n + 1) hn2).2])
    have hdouble : (2 : ℂ) * ∑ n ∈ Icc a b, e (u n) =
        e (u a) + e (u b) + ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) := by
      have h1 : ∑ n ∈ Icc a b, e (u n) = (∑ n ∈ Ico a b, e (u n)) + e (u b) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have h2 : ∑ n ∈ Icc a b, e (u n) = e (u a) + ∑ n ∈ Ico a b, e (u (n + 1)) := by
        have hI : Icc a b = insert a (Ioc a b) := by
          ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        rw [hI, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ioc, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Ioc] at hx₁ hx₂; omega
        · intro y hy
          refine ⟨y + 1, ?_, by omega⟩
          simp only [mem_Ico, mem_Ioc] at hy ⊢; omega
        · intro x hx; simp only [mem_Ioc] at hx; congr 2; omega
      rw [Finset.sum_add_distrib]
      linear_combination h1 + h2
    have hpair : ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) =
        -Complex.I * ∑ n ∈ Ico a b, (c n : ℂ) * (e (u (n + 1)) - e (u n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [e_pair_eq_cotPi (hsin n hn)]
      dsimp only [c]
      ring
    rw [hpair, abel_sum_diff c (fun n => e (u n)) hlt] at hdouble
    have hnorm_double : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ ≤
        1 + 1 + (|c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n|) := by
      rw [hdouble]
      have htr1 := norm_add_le (e (u a) + e (u b))
        (-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))))
      have htr2 := norm_add_le (e (u a)) (e (u b))
      rw [e_norm, e_norm] at htr2
      have hnormI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
      have hpart : ‖-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1)))‖ ≤
          |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
        rw [norm_mul, hnormI, one_mul]
        calc
          ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
              ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖
              ≤ ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a)‖ +
                ‖∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ :=
            norm_sub_le _ _
          _ ≤ (‖(c (b - 1) : ℂ) * e (u b)‖ + ‖(c a : ℂ) * e (u a)‖) +
                ∑ n ∈ Ico a (b - 1), ‖((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sum_le _ _
          _ = |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, e_norm, mul_one]
      linarith
    have htele : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| = c a - c (b - 1) := by
      have hcongr : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| =
          ∑ n ∈ Ico a (b - 1), (c n - c (n + 1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle := hc_anti n hn
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [hcongr, sum_Ico_sub_telescope c (by omega)]
    have ha_mem : a ∈ Ico a b := by simp [hlt]
    have hb_mem : b - 1 ∈ Ico a b := by simp; omega
    have hca := hc_bound a ha_mem
    have hcb := hc_bound (b - 1) hb_mem
    have hca_le : c a ≤ 1 / (2 * δ) := (abs_le.mp hca).2
    have hcb_ge : -(1 / (2 * δ)) ≤ c (b - 1) := (abs_le.mp hcb).1
    have hnorm2 : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ = 2 * ‖∑ n ∈ Icc a b, e (u n)‖ := by
      rw [norm_mul]; simp
    have h4 : 4 * (1 / (2 * δ)) = 2 / δ := by ring
    have h2d : 2 * (1 / δ) = 2 / δ := by ring
    linarith

-- ### Section 3: Van der Corput second-difference test and reciprocal phase bound

private lemma diff_step_lower {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ}
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {x y : ℕ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y < b) :
    ((y - x : ℕ) : ℝ) * lam ≤ θ y - θ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x + k ∈ Ico a (b - 1) := by simp only [mem_Ico]; omega
    have h1 := hstep (x + k) hk
    have h2 := ih (by omega) (by omega)
    have hsub1 : x + (k + 1) - x = (x + k - x) + 1 := by omega
    rw [hsub1, show x + (k + 1) = x + k + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma card_filter_theta_le {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {lo hi : ℝ} (hlo : lo ≤ hi) (s : Finset ℕ) (hs : s ⊆ Ico a b)
    (hval : ∀ n ∈ s, lo ≤ θ n ∧ θ n ≤ hi) :
    (s.card : ℝ) ≤ (hi - lo) / lam + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  · let m := s.min' hne
    let M := s.max' hne
    have hm_mem : m ∈ s := s.min'_mem hne
    have hM_mem : M ∈ s := s.max'_mem hne
    have hm_Ico := mem_Ico.mp (hs hm_mem)
    have hM_Ico := mem_Ico.mp (hs hM_mem)
    have hmM : m ≤ M := s.min'_le M hM_mem
    have hsub : s ⊆ Icc m M := fun n hn =>
      mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hcard : s.card ≤ M - m + 1 := by
      calc s.card ≤ (Icc m M).card := Finset.card_le_card hsub
        _ = M - m + 1 := by rw [Nat.card_Icc]; omega
    have hdiff := diff_step_lower hstep hm_Ico.1 hmM hM_Ico.2
    have hbound : ((M - m : ℕ) : ℝ) * lam ≤ hi - lo := by
      linarith [(hval m hm_mem).1, (hval M hM_mem).2]
    have hdiv : ((M - m : ℕ) : ℝ) ≤ (hi - lo) / lam :=
      (le_div_iff₀ hlam).mpr hbound
    have hcardR : (s.card : ℝ) ≤ ((M - m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith

private lemma vdc_second_diff {u : ℕ → ℝ} {a b : ℕ} (hab : a < b) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ (u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) :
    ‖∑ n ∈ Ico a b, e (u n)‖ ≤
      (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
  let θ : ℕ → ℝ := fun n => u (n + 1) - u n
  have hθstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n := hstep
  have hθmono : ∀ {x y : ℕ}, a ≤ x → x ≤ y → y < b → θ x ≤ θ y := by
    intro x y hx hxy hy
    have h := diff_step_lower hθstep hx hxy hy
    have hnn : 0 ≤ ((y - x : ℕ) : ℝ) * lam := by positivity
    linarith
  let δ : ℝ := Real.sqrt lam
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hlam0
  have hδ1 : δ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_le_sqrt hlam1
  have hδsq : δ * δ = lam := Real.mul_self_sqrt hlam0.le
  have hdivδ : δ / lam = 1 / δ := by
    field_simp [hδ0.ne', hlam0.ne']
    linarith
  let K : Finset ℤ := Finset.Icc ⌊θ a⌋ ⌊θ (b - 1)⌋
  have hmaps : ∀ n ∈ Ico a b, ⌊θ n⌋ ∈ K := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Icc]
    exact ⟨Int.floor_mono (hθmono le_rfl hn.1 (by omega)),
      Int.floor_mono (hθmono (by omega) (by omega) (by omega))⟩
  have hpart : ∑ n ∈ Ico a b, e (u n) =
      ∑ k ∈ K, ∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hper_k : ∀ k ∈ K,
      ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ ≤ 5 / δ := by
    intro k _
    let Sk := (Ico a b).filter (fun n => ⌊θ n⌋ = k)
    let Sleft := Sk.filter (fun n => θ n < (k : ℝ) + δ)
    let Smid := Sk.filter (fun n => (k : ℝ) + δ ≤ θ n ∧ θ n ≤ (k : ℝ) + 1 - δ)
    let Sright := Sk.filter (fun n => (k : ℝ) + 1 - δ < θ n)
    have hsplit : ∑ n ∈ Sk, e (u n) =
        (∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n)) + (∑ n ∈ Sright, e (u n)) := by
      have hunion : Sk = (Sleft ∪ Smid) ∪ Sright := by
        ext n
        simp only [Sleft, Smid, Sright, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases h1 : θ n < (k : ℝ) + δ
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · by_cases h2 : θ n ≤ (k : ℝ) + 1 - δ
            · exact Or.inl (Or.inr ⟨hn, not_lt.mp h1, h2⟩)
            · exact Or.inr ⟨hn, not_le.mp h2⟩
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Sleft Smid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hd2 : Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith⟩
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hleft : ‖∑ n ∈ Sleft, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sleft, e (u n)‖
          ≤ ∑ n ∈ Sleft, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sleft.card : ℝ) := by simp [e_norm]
        _ ≤ (((k : ℝ) + δ) - (k : ℝ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sleft
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sleft, Sk, mem_filter] at hn
            exact ⟨by rw [← hn.1.2]; exact Int.floor_le (θ n), hn.2.le⟩
        _ = 1 / δ + 1 := by rw [add_sub_cancel_left, hdivδ]
    have hright : ‖∑ n ∈ Sright, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sright, e (u n)‖
          ≤ ∑ n ∈ Sright, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sright.card : ℝ) := by simp [e_norm]
        _ ≤ (((k : ℝ) + 1) - ((k : ℝ) + 1 - δ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sright
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sright, Sk, mem_filter] at hn
            have hlt : θ n < (k : ℝ) + 1 := by
              rw [← hn.1.2]; exact Int.lt_floor_add_one (θ n)
            exact ⟨hn.2.le, hlt.le⟩
        _ = 1 / δ + 1 := by rw [show (k : ℝ) + 1 - ((k : ℝ) + 1 - δ) = δ by ring, hdivδ]
    have hmid : ‖∑ n ∈ Smid, e (u n)‖ ≤ 2 + 1 / δ := by
      rcases Smid.eq_empty_or_nonempty with hempty | hne
      · rw [hempty, Finset.sum_empty, norm_zero]
        positivity
      · let p := Smid.min' hne
        let q := Smid.max' hne
        have hp_mem : p ∈ Smid := Smid.min'_mem hne
        have hq_mem : q ∈ Smid := Smid.max'_mem hne
        have hp_flt := mem_filter.mp hp_mem
        have hq_flt := mem_filter.mp hq_mem
        have hp_Ico := mem_Ico.mp (mem_filter.mp hp_flt.1).1
        have hq_Ico := mem_Ico.mp (mem_filter.mp hq_flt.1).1
        have hpq : p ≤ q := Smid.min'_le q hq_mem
        have hSmid_eq : Smid = Icc p q := by
          ext n
          constructor
          · intro hn
            exact mem_Icc.mpr ⟨Smid.min'_le n hn, Smid.le_max' n hn⟩
          · intro hn
            rw [mem_Icc] at hn
            have hn_Ico : n ∈ Ico a b := mem_Ico.mpr ⟨le_trans hp_Ico.1 hn.1, lt_of_le_of_lt hn.2 hq_Ico.2⟩
            have hθlo : (k : ℝ) + δ ≤ θ n :=
              le_trans hp_flt.2.1 (hθmono hp_Ico.1 hn.1 (lt_of_le_of_lt hn.2 hq_Ico.2))
            have hθhi : θ n ≤ (k : ℝ) + 1 - δ :=
              le_trans (hθmono (le_trans hp_Ico.1 hn.1) hn.2 hq_Ico.2) hq_flt.2.2
            have hfl : ⌊θ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            simp only [Smid, Sk, mem_filter]
            exact ⟨⟨hn_Ico, hfl⟩, hθlo, hθhi⟩
        rw [hSmid_eq]
        have hkl : ‖∑ n ∈ Icc p (q + 1), e (u n)‖ ≤ 1 + 1 / δ := by
          apply kusmin_landau (by omega : p ≤ q + 1) hδ0 hδ1 (k := k)
          · intro n hn
            rw [mem_Ico] at hn
            have hn_mem : n ∈ Smid := by rw [hSmid_eq, mem_Icc]; omega
            exact (mem_filter.mp hn_mem).2
          · intro n hn
            rw [mem_Ico] at hn
            exact hθmono (by omega) (by omega) (by omega)
        have hsplit1 : ∑ n ∈ Icc p (q + 1), e (u n) =
            (∑ n ∈ Icc p q, e (u n)) + e (u (q + 1)) := by
          rw [show Icc p (q + 1) = insert (q + 1) (Icc p q) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [Finset.sum_insert (by simp), add_comm]
        have htri : ‖∑ n ∈ Icc p q, e (u n)‖ ≤
            ‖∑ n ∈ Icc p (q + 1), e (u n)‖ + ‖e (u (q + 1))‖ := by
          have heq : ∑ n ∈ Icc p q, e (u n) =
              (∑ n ∈ Icc p (q + 1), e (u n)) - e (u (q + 1)) := by rw [hsplit1]; ring
          rw [heq]
          exact norm_sub_le _ _
        rw [e_norm] at htri
        linarith
    have h4le : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h5d : 1 / δ + 1 / δ + 1 / δ + 2 / δ = 5 / δ := by ring
    have htr_sk : ‖∑ n ∈ Sk, e (u n)‖ ≤
        ‖∑ n ∈ Sleft, e (u n)‖ + ‖∑ n ∈ Smid, e (u n)‖ + ‖∑ n ∈ Sright, e (u n)‖ := by
      rw [hsplit]
      have h1 := norm_add_le ((∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n))) (∑ n ∈ Sright, e (u n))
      have h2 := norm_add_le (∑ n ∈ Sleft, e (u n)) (∑ n ∈ Smid, e (u n))
      linarith
    linarith
  have hKcard : (K.card : ℝ) ≤ (θ (b - 1) - θ a) + 2 := by
    have hfl_le : ⌊θ a⌋ ≤ ⌊θ (b - 1)⌋ :=
      Int.floor_mono (hθmono le_rfl (by omega) (by omega))
    have hc : (K.card : ℤ) = ⌊θ (b - 1)⌋ + 1 - ⌊θ a⌋ := by
      dsimp only [K]
      rw [Int.card_Icc]
      omega
    have hcR : (K.card : ℝ) = (⌊θ (b - 1)⌋ : ℝ) + 1 - (⌊θ a⌋ : ℝ) := by exact_mod_cast hc
    have h1 : (⌊θ (b - 1)⌋ : ℝ) ≤ θ (b - 1) := Int.floor_le _
    have h2 : θ a - 1 < (⌊θ a⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hθb : θ (b - 1) = u b - u (b - 1) := by
    dsimp only [θ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  calc ‖∑ n ∈ Ico a b, e (u n)‖
      ≤ ∑ k ∈ K, ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ := by
        rw [hpart]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ K, (5 / δ) := Finset.sum_le_sum hper_k
    _ = (K.card : ℝ) * (5 / δ) := by simp
    _ ≤ ((θ (b - 1) - θ a) + 2) * (5 / δ) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
        rw [hθb]

private lemma reciprocal_second_diff (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (α / ((n + 2 : ℕ) : ℝ) - α / ((n + 1 : ℕ) : ℝ)) -
      (α / ((n + 1 : ℕ) : ℝ) - α / (n : ℝ)) =
      2 * α / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hn1, hn2]
  ring

private lemma reciprocal_exp_sum_bound {α : ℝ} (hα : 0 < α) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, e (α / (n : ℝ))‖ ≤
      5 * Real.sqrt (α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2) / (a : ℝ) ^ 2 +
        11 * Real.sqrt ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / (2 * α)) := by
  set B3 : ℝ := (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
  have hB3_ge : (b : ℝ) ^ 3 ≤ B3 := by
    dsimp [B3]; nlinarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, e_norm]
    have hprod : (5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2) *
        (11 * Real.sqrt (B3 / (2 * α))) =
        55 * (B3 / (2 * (a : ℝ) ^ 2)) := by
      have hsq : Real.sqrt (α * B3 / 2) * Real.sqrt (B3 / (2 * α)) = B3 / 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : α * B3 / 2 * (B3 / (2 * α)) = (B3 / 2) ^ 2 := by field_simp [hα.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      calc
        (5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2) * (11 * Real.sqrt (B3 / (2 * α)))
            = 55 * (Real.sqrt (α * B3 / 2) * Real.sqrt (B3 / (2 * α))) / (a : ℝ) ^ 2 := by ring
        _ = 55 * (B3 / 2) / (a : ℝ) ^ 2 := by rw [hsq]
        _ = 55 * (B3 / (2 * (a : ℝ) ^ 2)) := by ring
    have hB3a : (a : ℝ) ^ 2 ≤ B3 := by dsimp [B3]; nlinarith
    have hge1 : (1 : ℝ) ≤ 55 * (B3 / (2 * (a : ℝ) ^ 2)) := by
      have h1 : (1 : ℝ) ≤ B3 / (a : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hB3a
      have h2 : B3 / (2 * (a : ℝ) ^ 2) = (B3 / (a : ℝ) ^ 2) / 2 := by ring
      linarith
    have hsum_ge : 1 ≤ 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 +
        11 * Real.sqrt (B3 / (2 * α)) := by
      set x := 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2
      set y := 11 * Real.sqrt (B3 / (2 * α))
      have hx : 0 ≤ x := by positivity
      have hy : 0 ≤ y := by positivity
      nlinarith [sq_nonneg (x - y)]
    simpa only [B3, mul_assoc] using hsum_ge
  · set lam : ℝ := 2 * α / B3
    have hlam0 : 0 < lam := by positivity
    by_cases hbig : 1 / 4 < lam
    · have htriv : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤ (b : ℝ) := by
        calc ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖
            ≤ ∑ n ∈ Icc a b, ‖e (α / (n : ℝ))‖ := norm_sum_le _ _
          _ = ((Icc a b).card : ℝ) := by simp [e_norm]
          _ ≤ (b : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show b + 1 - a ≤ b by omega)
      have hα_ge : B3 / 8 < α := by
        dsimp [lam] at hbig
        rw [div_lt_div_iff₀ (by norm_num) hB3_pos] at hbig
        linarith
      have hsq : B3 / 4 ≤ Real.sqrt (α * B3 / 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      have hmain : (b : ℝ) ≤ 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hab2 : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by nlinarith
        have hba : (b : ℝ) * (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by nlinarith
        nlinarith
      have h2nd : 0 ≤ 11 * Real.sqrt (B3 / (2 * α)) := by positivity
      have hres : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 + 11 * Real.sqrt (B3 / (2 * α)) := by
        linarith
      simpa only [B3, mul_assoc] using hres
    · push Not at hbig
      have hstep : ∀ n ∈ Ico a (b - 1),
          lam ≤ (α / ((n + 2 : ℕ) : ℝ) - α / ((n + 1 : ℕ) : ℝ)) -
            (α / ((n + 1 : ℕ) : ℝ) - α / (n : ℝ)) := by
        intro n hn
        rw [mem_Ico] at hn
        rw [reciprocal_second_diff α n (by omega)]
        dsimp only [lam, B3]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show n ≤ b by omega)
        have hden : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
            (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) := by
          have h1 : (n : ℝ) ≤ (b : ℝ) := hnb
          have h2 : (n : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith
          have h3 : (n : ℝ) + 2 ≤ (b : ℝ) + 2 := by linarith
          gcongr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hvdc := vdc_second_diff (u := fun n => α / (n : ℝ)) hlt hlam0 hbig hstep
      have hsplit : ∑ n ∈ Icc a b, e (α / (n : ℝ)) =
          (∑ n ∈ Ico a b, e (α / (n : ℝ))) + e (α / (b : ℝ)) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have htri : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          ‖∑ n ∈ Ico a b, e (α / (n : ℝ))‖ + 1 := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [e_norm])
      have hvar : (α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ)) -
          (α / ((a + 1 : ℕ) : ℝ) - α / (a : ℝ)) ≤ α / (a : ℝ) ^ 2 := by
        have hb1 : (b - 1 : ℕ) < b := by omega
        have hb1pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
        have hfirst : α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ) ≤ 0 := by
          have : α / (b : ℝ) ≤ α / ((b - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hα.le hb1pos (by exact_mod_cast hb1.le)
          linarith
        have hsecond : α / (a : ℝ) - α / ((a + 1 : ℕ) : ℝ) ≤ α / (a : ℝ) ^ 2 := by
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
          have heq : α / (a : ℝ) - α / ((a + 1 : ℕ) : ℝ) = α / ((a : ℝ) * ((a : ℝ) + 1)) := by
            push_cast; field_simp [ha0, ha1]; ring
          rw [heq]
          exact div_le_div_of_nonneg_left hα.le (by positivity) (by nlinarith)
        linarith
      have hsqrt_inv : 1 / Real.sqrt lam = Real.sqrt (B3 / (2 * α)) := by
        dsimp only [lam]
        rw [Real.sqrt_div (by positivity), one_div_div, ← Real.sqrt_div (by positivity)]
      have h1le : (1 : ℝ) ≤ 1 / Real.sqrt lam := by
        rw [one_le_div (Real.sqrt_pos.mpr hlam0)]
        have : Real.sqrt lam ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hbig
        have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num
        linarith
      have hterm1 : (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) =
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by
        rw [show (5 : ℝ) / Real.sqrt lam = 5 * (1 / Real.sqrt lam) by ring, hsqrt_inv]
        have hsq : α * Real.sqrt (B3 / (2 * α)) = Real.sqrt (α * B3 / 2) := by
          calc α * Real.sqrt (B3 / (2 * α))
              = Real.sqrt (α ^ 2) * Real.sqrt (B3 / (2 * α)) := by rw [Real.sqrt_sq hα.le]
            _ = Real.sqrt (α ^ 2 * (B3 / (2 * α))) := (Real.sqrt_mul (sq_nonneg α) _).symm
            _ = Real.sqrt (α * B3 / 2) := by congr 1; field_simp [hα.ne']
        calc
          α / (a : ℝ) ^ 2 * (5 * Real.sqrt (B3 / (2 * α)))
              = 5 * (α * Real.sqrt (B3 / (2 * α))) / (a : ℝ) ^ 2 := by ring
          _ = 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by rw [hsq]
      have hres : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 + 11 * Real.sqrt (B3 / (2 * α)) := by
        have hmul : (((α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ)) -
            (α / ((a + 1 : ℕ) : ℝ) - α / (a : ℝ))) + 2) * (5 / Real.sqrt lam) ≤
            (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h10 : (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) =
            (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) + 10 * (1 / Real.sqrt lam) := by ring
        have hexp : (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) + 1 ≤
            (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) + 11 * (1 / Real.sqrt lam) := by
          linarith
        rw [hterm1, hsqrt_inv] at hexp
        linarith
      simpa only [B3, mul_assoc] using hres

lemma reciprocal_exp_sum_subinterval {α : ℝ} (hα : 0 < α) {A B a b : ℕ}
    (hA : 1 ≤ A) (ha : A ≤ a) (hb : b ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, e (α / (n : ℝ))‖ ≤
      5 * Real.sqrt (α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) / (A : ℝ) ^ 2 +
        11 * Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * α)) := by
  by_cases hab : a ≤ b
  · have h := reciprocal_exp_sum_bound hα (le_trans hA ha) hab
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have haR : (A : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb
    have hB3 : (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) ≤
        (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) := by gcongr
    have h1 : 5 * Real.sqrt (α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2) / (a : ℝ) ^ 2 ≤
        5 * Real.sqrt (α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) / (A : ℝ) ^ 2 := by
      have hnum : α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2 ≤
          α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2 := by
        have : α * ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)) ≤
            α * ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hB3 hα.le
        linarith
      have hsq := Real.sqrt_le_sqrt hnum
      have hsq2 : (A : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by gcongr
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hsq2
    have h2 : 11 * Real.sqrt ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / (2 * α)) ≤
        11 * Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * α)) := by
      have hnum := div_le_div_of_nonneg_right hB3 (by positivity : (0 : ℝ) ≤ 2 * α)
      linarith [Real.sqrt_le_sqrt hnum]
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

end A304916ExpSum
end

-- ReciprocalAudit
section

/-!
The auditable numerical part of the short-block argument, independently
derived from an explicit reciprocal-sum inequality instead of a derivative test
with an unspecified constant. The sum may be cut to any integer subinterval.
-/
namespace OMA.S_mo_369717
open Finset A304916ExpSum
noncomputable section

theorem expandedFrequency {x D h : ℝ} (hx : 1 ≤ x) (hd : x ^ (0.48:ℝ) ≤ D)
    (hu : D ≤ Real.sqrt x) (hh : 1 ≤ h) (hk : h ≤ x ^ (0.012:ℝ)) :
    D^2 ≤ h*x ∧ h*x ≤ D^2 * D ^ (0.109:ℝ) := by
  have xp : 0 < x := by linarith
  have dp := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.48)).trans hd
  constructor
  · exact ((Real.le_sqrt (by linarith) xp.le).mp hu).trans (le_mul_of_one_le_left xp.le hh)
  · calc
      h*x ≤ x ^ (0.012:ℝ) * x := mul_le_mul_of_nonneg_right hk xp.le
      _ = x ^ (1.012:ℝ) := by rw [show (1.012:ℝ) = 0.012 + 1 by norm_num,Real.rpow_add xp,Real.rpow_one]
      _ ≤ x ^ ((0.48:ℝ) * 2.109) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ ≤ D ^ (2.109:ℝ) := by
        rw [Real.rpow_mul xp.le]
        exact Real.rpow_le_rpow (by positivity) hd (by norm_num)
      _ = _ := by
        rw [show (2.109:ℝ) = 2+0.109 by norm_num,Real.rpow_add (by linarith : 0 < D),Real.rpow_two]

theorem reciprocalBox {M a b : ℕ} {α P : ℝ}
    (hm : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M)
    (hp : 1 ≤ P) (lo : (M:ℝ)^2/4 ≤ α) (hi : α ≤ 64*(M:ℝ)^2*P^2) :
    ‖∑ n ∈ Icc a b, e (α / (n:ℝ))‖ ≤ 248 * P * Real.sqrt M := by
  have mr : (1:ℝ) ≤ M := by exact_mod_cast hm
  have mp : (0:ℝ) < M := by linarith
  have pp : 0 < P := by linarith
  have ap : 0 < α := by nlinarith
  have core := reciprocal_exp_sum_subinterval ap hm ha hb
  push_cast at core
  have ub : 2*(M:ℝ)*(2*M+1)*(2*M+2)/2 ≤ 16*(M:ℝ)^3 := by
    have l : 2*(M:ℝ)+1 ≤ 4*M := by linarith
    have u : 2*(M:ℝ)+2 ≤ 4*M := by linarith
    calc
      _ ≤ 2*(M:ℝ)*(4*M)*(4*M)/2 := by gcongr
      _ = _ := by ring
  have e1 : Real.sqrt (α*(2*(M:ℝ))*(2*M+1)*(2*M+2)/2) ≤
      32*P*Real.sqrt M*(M:ℝ)^2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ = α * (2*(M:ℝ)*(2*M+1)*(2*M+2)/2) := by ring
      _ ≤ 64*(M:ℝ)^2*P^2 * (16*(M:ℝ)^3) :=
        mul_le_mul hi ub (by positivity) (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt mp.le]; ring
  have e2 : Real.sqrt (2*(M:ℝ)*(2*M+1)*(2*M+2)/(2*α)) ≤ 8*Real.sqrt M := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt mp.le,div_le_iff₀ (by positivity : 0 < 2*α)]
    nlinarith only [ub, mul_le_mul_of_nonneg_right lo mp.le]
  have e3 := (div_le_iff₀ (show 0 < (M:ℝ)^2 by positivity)).mpr
    (show 5 * Real.sqrt (α*(2*(M:ℝ))*(2*M+1)*(2*M+2)/2) ≤
      160*P*Real.sqrt M*(M:ℝ)^2 by linarith only [e1])
  apply core.trans
  linarith only [e2,e3,le_mul_of_one_le_left (Real.sqrt_nonneg (M:ℝ)) hp]

theorem gapRange {D M K z u v : ℝ} (hd : 1 ≤ D) (hm : 0 < M) (hk : 0 < K)
    (s : D ≤ 8*(M*K)) (t : M*K ≤ D)
    (hz : D^2 ≤ z) (hz' : z ≤ D^2 * D ^ (0.109:ℝ))
    (hu : K ≤ u) (hv : v ≤ 2*K) (gap : 1 ≤ v-u) (gap' : v-u ≤ D ^ (0.1:ℝ)) :
    M^2/4 ≤ z/u-z/v ∧ z/u-z/v ≤ 64*M^2*(D ^ (0.105:ℝ))^2 := by
  have dp : 0 < D := by linarith
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have eq : z/u-z/v = z*(v-u)/(u*v) := by field_simp
  rw [eq,le_div_iff₀ (by positivity : 0 < u*v),div_le_iff₀ (by positivity : 0 < u*v)]
  constructor
  · calc
      _ ≤ M^2/4 * ((2*K)*(2*K)) := by gcongr <;> linarith
      _ = (M*K)^2 := by ring
      _ ≤ z := (pow_le_pow_left₀ (by positivity) t 2).trans hz
      _ ≤ _ := le_mul_of_one_le_right ((sq_nonneg _).trans hz) gap
  · calc
      _ ≤ (D^2 * D ^ (0.109:ℝ)) * D ^ (0.1:ℝ) :=
        mul_le_mul hz' gap' (by linarith) (by positivity)
      _ = D^2 * D ^ (0.209:ℝ) := by rw [mul_assoc,←Real.rpow_add dp]; norm_num
      _ ≤ (8*(M*K))^2 * D ^ (0.21:ℝ) := by
        exact mul_le_mul (pow_le_pow_left₀ dp.le s 2)
          (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity) (by positivity)
      _ = 64*M^2*(D ^ (0.105:ℝ))^2 * (K*K) := by
        rw [sq (D ^ (0.105:ℝ)),←Real.rpow_add dp, show (0.105:ℝ)+0.105 = 0.21 by norm_num]
        ring
      _ ≤ _ := by gcongr <;> linarith


theorem roomForBlock {D M : ℝ} (hd : (2:ℝ)^200 ≤ D)
    (hm : 0 < M) (hs : D ≤ 8 * M^2) :
    D ^ (0.1:ℝ) * (248 * D ^ (0.105:ℝ) * Real.sqrt M) ≤ M := by
  have dp : 0 < D := by linarith
  have lc : 8 * (248:ℝ)^4 ≤ D ^ (0.18:ℝ) := by
    calc
      _ ≤ (2:ℝ)^36 := by norm_num
      _ = ((2:ℝ)^200) ^ (0.18:ℝ) := by
        rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
        rw [←Real.rpow_natCast _ 36]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hd (by norm_num)
  have fourth : (248 * D ^ (0.205:ℝ))^4 ≤ M^2 := by
    have u := mul_le_mul_of_nonneg_right lc (show 0 ≤ D ^ (0.82:ℝ) by positivity)
    rw [←Real.rpow_add dp,show (0.18:ℝ) + 0.82 = 1 by norm_num,Real.rpow_one] at u
    rw [mul_pow,←Real.rpow_natCast (D ^ (0.205:ℝ)) 4,←Real.rpow_mul dp.le,
      show (0.205:ℝ) * ↑(4:ℕ) = 0.82 by norm_num]
    linarith only [u,hs]
  have square := le_of_sq_le_sq (show ((248 * D ^ (0.205:ℝ))^2)^2 ≤ M^2 by
    rwa [←pow_mul]) hm.le
  have cap := le_of_sq_le_sq (square.trans (Real.sq_sqrt hm.le).ge) (Real.sqrt_nonneg M)
  calc
    _ = (248 * D ^ (0.205:ℝ)) * Real.sqrt M := by
      rw [show (0.205:ℝ) = 0.1+0.105 by norm_num,Real.rpow_add dp]; ring
    _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_right cap (Real.sqrt_nonneg M)
    _ = _ := Real.mul_self_sqrt hm.le

theorem rowCost {D K z u v : ℝ} {M a b : ℕ} (hd : (2:ℝ)^200 ≤ D)
    (hm : 1 ≤ M) (hk : 0 < K) (hk' : K ≤ M)
    (s : D ≤ 8*((M:ℝ)*K)) (t : (M:ℝ)*K ≤ D)
    (hz : D^2 ≤ z) (hz' : z ≤ D^2 * D ^ (0.109:ℝ))
    (hu : K ≤ u) (hv : v ≤ 2*K) (gap : 1 ≤ v-u) (gap' : v-u ≤ D ^ (0.1:ℝ))
    (ha : M ≤ a) (hb : b ≤ 2*M) :
    D ^ (0.1:ℝ) * ‖∑ m ∈ Icc a b, e ((z/u-z/v)/(m:ℝ))‖ ≤ M := by
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have d : 1 ≤ D := by linarith
  have g := gapRange d mp hk s t hz hz' hu hv gap gap'
  have q := reciprocalBox hm ha hb (Real.one_le_rpow d (by norm_num : (0:ℝ) ≤ 0.105)) g.1 g.2
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ D ^ (0.1:ℝ))).trans
  exact roomForBlock hd mp (by nlinarith)

def mask (z : ℝ) (l r : ℕ → ℕ) (m n : ℕ) : ℂ :=
  if l n ≤ m ∧ m ≤ r n then e ((z/n)/m) else 0

theorem phaseDiff (x y : ℝ) : e x * star (e y) = e (x-y) := by
  change e x * (starRingEnd ℂ) (e y) = _
  unfold e
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem maskPair (z : ℝ) (l r : ℕ → ℕ) (M n k : ℕ) :
    (∑ m ∈ Ioc M (2*M), mask z l r m n * star (mask z l r m k)) =
      ∑ m ∈ Icc (max (M+1) (max (l n) (l k))) (min (2*M) (min (r n) (r k))),
        e ((z/n - z/k)/m) := by
  have setEq : Icc (max (M+1) (max (l n) (l k))) (min (2*M) (min (r n) (r k))) =
      (Ioc M (2*M)).filter (fun m => (l n ≤ m ∧ m ≤ r n) ∧ (l k ≤ m ∧ m ≤ r k)) := by
    ext m
    rw [mem_Icc,mem_filter,mem_Ioc]
    omega
  rw [setEq,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hn : l n ≤ m ∧ m ≤ r n
  · by_cases hk : l k ≤ m ∧ m ≤ r k
    · simp only [mask,hn,hk,if_true,and_self,phaseDiff,sub_div]
    · simp [mask,hk]
  · simp [mask,hn]

theorem intervalBlock {D K z W : ℝ} {M : ℕ} (hd : (2:ℝ)^200 ≤ D)
    (hm : 1 ≤ M) (hk : 0 < K) (hk' : K ≤ M)
    (s : D ≤ 8*((M:ℝ)*K)) (t : (M:ℝ)*K ≤ D)
    (hz : D^2 ≤ z) (hz' : z ≤ D^2 * D ^ (0.109:ℝ))
    (T : Finset ℕ) (l r : ℕ → ℕ)
    (ht : (T.card:ℝ) ≤ D ^ (0.1:ℝ))
    (box : ∀ n ∈ T, K ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*K)
    (width : ∀ n ∈ T, ∀ k ∈ T, (k:ℝ)-n ≤ D ^ (0.1:ℝ))
    (a b : ℕ → ℂ) (aa : ∀ m ∈ Ioc M (2*M), ‖a m‖ ≤ W) (bb : ∀ n ∈ T, ‖b n‖ ≤ W) :
    ‖∑ m ∈ Ioc M (2*M), a m * ∑ n ∈ T, b n * mask z l r m n‖ ≤
      2 * W^2 * M * Real.sqrt (D ^ (0.1:ℝ)) := by
  let S := Ioc M (2*M)
  let E := (M:ℝ) / D ^ (0.1:ℝ)
  let A := fun n k => ∑ m ∈ S, mask z l r m n * star (mask z l r m k)
  have dp : 0 < D := by linarith
  have bp : 0 < D ^ (0.1:ℝ) := by positivity
  have ord (n : ℕ) (hn : n ∈ T) (k : ℕ) (hkT : k ∈ T) (lt : n < k) :
      ‖A n k‖ ≤ E := by
    have sep : (1:ℝ) ≤ k - (n:ℝ) := by
      have aux : (n:ℝ)+1 ≤ k := by exact_mod_cast lt
      linarith
    unfold A S E
    rw [maskPair,le_div_iff₀ bp,mul_comm _ (D ^ (0.1:ℝ))]
    exact rowCost hd hm hk hk' s t hz hz' (box n hn).1 (box k hkT).2 sep
      (width _ hn _ hkT) (by omega) (min_le_left _ _)
  have off : ∀ n ∈ T, ∀ k ∈ T, n ≠ k → ‖A n k‖ ≤ E := by
    intro n hn k hkT hne
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact ord n hn k hkT h'
    · have exch : A n k = star (A k n) := by
        unfold A
        rw [star_sum]
        apply sum_congr rfl
        intro m _
        rw [star_mul,star_star]
      rw [exch,norm_star]
      exact ord k hkT n hn h'
  have diag (n : ℕ) (_ : n ∈ T) : ‖A n n‖ ≤ (S.card:ℝ) := by
    apply (norm_sum_le _ _).trans
    have eq : (∑ _m ∈ S, (1:ℝ)) = (S.card:ℝ) := by simp
    rw [←eq]
    apply sum_le_sum
    intro m _
    rw [norm_mul,norm_star]
    unfold mask
    split
    · simp only [e,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
    · simp
  have card : (S.card:ℝ) ≤ M := by
    rw [Nat.card_Ioc]
    exact_mod_cast (show 2*M - M ≤ M by omega)
  have prod : D ^ (0.1:ℝ) * E ≤ M := by
    unfold E
    exact le_of_eq (by field_simp)
  exact shortBlock S T (mask z l r) a b (show 0 ≤ E by unfold E; positivity)
    ht card prod aa bb diag off

end
end OMA.S_mo_369717
end

-- TypeI
section

/-! Type I bounds, the unweighted cosine estimate, and an exact remaining target. -/
namespace OMA.S_mo_369717
open Finset Filter A304916ExpSum ArithmeticFunction
noncomputable section
open scoped Classical

theorem typeIRow {D m : ℕ} {z : ℝ} (hm : 1 ≤ m) (ml : m ≤ D)
    (ms : (m:ℝ) ≤ (D:ℝ) ^ (0.25:ℝ))
    (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ)) :
    ‖∑ n ∈ Ioc (D/m/2) (D/m), e ((z/m)/n)‖ ≤ 248 * (D:ℝ)^(0.68:ℝ) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have mr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hm.trans ml
  have dp : (0:ℝ) < D := by linarith
  let A := D/m/2+1
  have amin : 1 ≤ A := Nat.succ_pos _
  have bm : 1 ≤ D/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have ab : A ≤ D/m := by unfold A; omega
  have bd : D/m ≤ 2*A := by unfold A; omega
  have ad : A ≤ D := ab.trans (Nat.div_le_self _ _)
  have l : (A:ℝ) * m ≤ D := by exact_mod_cast (Nat.le_div_iff_mul_le hm).mp ab
  have u : (D:ℝ) ≤ 2*(A:ℝ)*m := by
    have q : D < (D/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    have s : D/m+1 ≤ 2*A := by unfold A; omega
    exact_mod_cast q.le.trans (Nat.mul_le_mul_right _ s)
  have lo : (A:ℝ)^2/4 ≤ z/m := by
    rw [le_div_iff₀ mp]
    calc
      _ ≤ (A:ℝ)^2 * (m:ℝ)^2 := by
        rw [div_mul_eq_mul_div]
        nlinarith only [mul_le_mul_of_nonneg_left
          (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith) (sq_nonneg (A:ℝ)), mul_nonneg (sq_nonneg (A:ℝ)) mp.le]
      _ ≤ (D:ℝ)^2 := by rw [←mul_pow]; gcongr
      _ ≤ z := hz
  have hi : z/m ≤ 64*(A:ℝ)^2*((D:ℝ)^(0.18:ℝ))^2 := by
    have p : (m:ℝ) * (D:ℝ)^(0.109:ℝ) ≤ ((D:ℝ)^(0.18:ℝ))^2 := by
      apply (mul_le_mul_of_nonneg_right ms (by positivity : 0 ≤ (D:ℝ)^(0.109:ℝ))).trans
      rw [sq, ← Real.rpow_add dp, ← Real.rpow_add dp]
      exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
    rw [div_le_iff₀ mp]
    apply hz'.trans
    calc
      _ ≤ (2*(A:ℝ)*m)^2 * (D:ℝ)^(0.109:ℝ) := by gcongr
      _ = 4*(A:ℝ)^2*((m:ℝ)*(D:ℝ)^(0.109:ℝ))*m := by ring
      _ ≤ _ := by gcongr; norm_num
  have setEq : Ioc (D/m/2) (D/m) = Icc A (D/m) := by
    ext n
    rw [mem_Ioc,mem_Icc]
    unfold A
    omega
  rw [setEq]
  apply (reciprocalBox amin le_rfl bd (Real.one_le_rpow hd (by norm_num)) lo hi).trans
  calc
    _ ≤ 248 * (D:ℝ)^(0.18:ℝ) * Real.sqrt D := by gcongr
    _ = _ := by
      rw [mul_assoc, Real.sqrt_eq_rpow, ←Real.rpow_add dp]
      norm_num

theorem typeISum {D : ℕ} {z W : ℝ} (hd : 1 ≤ D) (hw : 0 ≤ W)
    (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ))
    (a : ℕ → ℂ) (ha : ∀ m ∈ Icc 1 ⌊(D:ℝ)^(0.25:ℝ)⌋₊, ‖a m‖ ≤ W) :
    ‖∑ m ∈ Icc 1 ⌊(D:ℝ)^(0.25:ℝ)⌋₊, a m * ∑ n ∈ Ioc (D/m/2) (D/m),
      e ((z/m)/n)‖ ≤ 248 * W * (D:ℝ)^(0.93:ℝ) := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have dp : (0:ℝ) < D := by linarith
  let U := ⌊(D:ℝ)^(0.25:ℝ)⌋₊
  have up : (U:ℝ) ≤ (D:ℝ)^(0.25:ℝ) := Nat.floor_le (by positivity)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Icc 1 U, W * (248 * (D:ℝ)^(0.68:ℝ)) := by
      apply sum_le_sum
      intro m hm
      have t := mem_Icc.mp hm
      have mb := le_trans (show (m:ℝ) ≤ U by exact_mod_cast t.2) up
      have ml : (m:ℝ) ≤ D := mb.trans (Real.rpow_le_self_of_one_le hd' (by norm_num))
      rw [norm_mul]
      exact mul_le_mul (ha _ hm) (typeIRow t.1 (by exact_mod_cast ml) mb hz hz') (norm_nonneg _) hw
    _ = (U:ℝ) * (W * (248 * (D:ℝ)^(0.68:ℝ))) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ (D:ℝ)^(0.25:ℝ) * (W * (248 * (D:ℝ)^(0.68:ℝ))) := by gcongr
    _ = _ := by
      rw [show (0.93:ℝ) = 0.25+0.68 by norm_num,Real.rpow_add dp]
      ring


theorem cosRow {x : ℝ} {D h : ℕ} (hx : 1 ≤ x) (hd : x ^ (0.48:ℝ) ≤ D)
    (hu : (D:ℝ) ≤ Real.sqrt x) (hh : 1 ≤ h) (hk : (h:ℝ) ≤ x ^ (0.012:ℝ)) :
    |segment (cosPart x h) D| ≤ 248 * (D:ℝ)^(0.68:ℝ) := by
  have d := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 0.48)).trans hd
  have v := expandedFrequency hx hd hu (show (1:ℝ) ≤ h by exact_mod_cast hh) hk
  have r := typeIRow (m:=1) (D:=D) le_rfl (by exact_mod_cast d)
    (by simpa using Real.one_le_rpow d (show (0:ℝ) ≤ 0.25 by norm_num)) v.1 v.2
  simp only [Nat.div_one,Nat.cast_one,div_one] at r
  have eq : segment (cosPart x h) D =
      (∑ n ∈ Ioc (D/2) D, e ((h*x)/n)).re := by
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro n _
    unfold cosPart cosineWave e
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  rw [eq]
  exact (Complex.abs_re_le_norm _).trans r

def WeightedDyadic : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ h ∈ Icc 1 ⌊x ^ (0.012:ℝ)⌋₊,
    ∀ n ≤ ⌊Real.sqrt x⌋₊, x ^ (0.48:ℝ) < (n:ℝ) →
      |segment (sinPart x h) n| ≤ (n:ℝ) ^ (0.96:ℝ)

theorem longOfWeighted (w : WeightedDyadic) : LongDyadic := by
  have large := ((tendsto_rpow_atTop (show (0:ℝ) < 0.28 by norm_num)).comp
    (tendsto_rpow_atTop (show (0:ℝ) < 0.48 by norm_num))).eventually
      (eventually_ge_atTop 248)
  filter_upwards [w,large,eventually_ge_atTop (1:ℝ)] with x hw hl hx
  intro h hh n hn lo
  refine ⟨hw h hh n hn lo,?_⟩
  have np : 0 < (n:ℝ) := lt_trans (by positivity) lo
  have hk := (show (h:ℝ) ≤ ⌊x ^ (0.012:ℝ)⌋₊ by exact_mod_cast (mem_Icc.mp hh).2).trans
    (Nat.floor_le (by positivity))
  have hu := (show (n:ℝ) ≤ ⌊Real.sqrt x⌋₊ by exact_mod_cast hn).trans
    (Nat.floor_le (by positivity))
  apply (cosRow hx lo.le hu (mem_Icc.mp hh).1 hk).trans
  change 248 ≤ (x ^ (0.48:ℝ)) ^ (0.28:ℝ) at hl
  have e := hl.trans (Real.rpow_le_rpow (by positivity) lo.le (by norm_num))
  rw [show (0.96:ℝ) = 0.28+0.68 by norm_num,Real.rpow_add np]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem remaining (m : MobiusDecay) (w : WeightedDyadic) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  twoInputs m (longOfWeighted w)


end
end OMA.S_mo_369717
end

-- Separation
section

/-! Exact divisor pairing for the two pieces of the Möbius sum. -/
namespace OMA.S_mo_369717
open Finset Filter A304916ExpSum ArithmeticFunction
noncomputable section
open scoped Classical

def lowMu (U : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ≤ U then moebius d else 0, by simp⟩

def highMu (U : ℕ) := moebius - lowMu U

def twist (L D : ℕ) (f : ArithmeticFunction ℤ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Ioc L D, (f d : ℂ) * F d

theorem expandProduct (L D : ℕ) (f g : ArithmeticFunction ℤ) (F : ℕ → ℂ) :
    twist L D (f*g) F =
      ∑ m ∈ Icc 1 D, ∑ n ∈ Ioc (L/m) (D/m), (f m:ℂ) * (g n:ℂ) * F (m*n) := by
  let T (m : ℕ) := Ioc (L/m) (D/m)
  let B (j : ℕ) := j.divisorsAntidiagonal
  let val (u : (j : ℕ) × (ℕ × ℕ)) := (f u.2.1:ℂ) * (g u.2.2:ℂ) * F u.1
  have mid : (∑ u ∈ (Ioc L D).sigma B, val u) = twist L D (f*g) F := by
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro j _
    change (∑ p ∈ j.divisorsAntidiagonal, (f p.1:ℂ) * (g p.2:ℂ) * F j) = _
    rw [← sum_mul,ArithmeticFunction.mul_apply]
    simp only [Int.cast_sum,Int.cast_mul]
  have lk {m n : ℕ} (hm : 1 ≤ m) : n ∈ T m ↔ L < m*n ∧ m*n ≤ D := by
    rw [show T m = Ioc (L/m) (D/m) by rfl,mem_Ioc,Nat.div_lt_iff_lt_mul hm,
      Nat.le_div_iff_mul_le hm,mul_comm n m]
  rw [←mid,Finset.sum_sigma' (Icc 1 D) T (fun m n => (f m:ℂ)*(g n:ℂ)*F (m*n))]
  symm
  refine Finset.sum_bij (fun v _ => ⟨v.1 * v.2,(v.1,v.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc] at h
    obtain ⟨lo,hi⟩ := (lk h.1.1).mp h.2
    simp only [mem_sigma,mem_Ioc,B,Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨lo,hi⟩,trivial,by omega⟩
  · rintro ⟨d,k⟩ _ ⟨a,b⟩ _ he
    simp at he
    obtain ⟨_,rfl,rfl⟩ := he
    rfl
  · rintro ⟨j,d,k⟩ h
    simp only [mem_sigma,mem_Ioc,B,Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨lo,hi⟩,rfl,-⟩ := h
    have pd : 1 ≤ d := Nat.pos_of_ne_zero (by intro e; simp [e] at lo)
    have pk : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at lo)
    refine ⟨⟨d,k⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc]
    exact ⟨⟨pd,(Nat.le_mul_of_pos_right _ pk).trans hi⟩,(lk pd).mpr ⟨lo,hi⟩⟩
  · intro v _
    rfl

def phase (z : ℝ) (d : ℕ) : ℂ := e (z/d)
def row (D : ℕ) (z : ℝ) (m : ℕ) : ℂ :=
  ∑ n ∈ Ioc (D/m/2) (D/m), e ((z/m)/n)

theorem typeIExpand (D U : ℕ) (z : ℝ) :
    twist (D/2) D (lowMu U * lowMu U * (↑zeta : ArithmeticFunction ℤ)) (phase z) =
      ∑ i ∈ Icc 1 D, ∑ j ∈ Ioc (0/i) (D/i),
        (lowMu U i:ℂ) * (lowMu U j:ℂ) * row D z (i*j) := by
  rw [← expandProduct 0 D (lowMu U) (lowMu U) (row D z), expandProduct]
  have eq : Ioc 0 D = Icc 1 D := by ext; simp [Nat.succ_le_iff]
  unfold twist
  rw [eq]
  apply sum_congr rfl
  intro m _
  unfold row
  rw [mul_sum, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 m]
  apply sum_congr rfl
  intro n hn
  have h : n ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)
  change _ * (((zeta n:ℕ):ℤ):ℂ) * phase z (m*n) = _
  simp [phase,zeta_apply,h,div_div]

theorem lowBound (U n : ℕ) : ‖(lowMu U n:ℂ)‖ ≤ 1 := by
  change ‖((if n ≤ U then moebius n else 0 : ℤ):ℂ)‖ ≤ 1
  split
  · rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one (n:=n)
  · simp

theorem restrictSupport (D U : ℕ) (F : ℕ → ℂ) (bound : ∀ i, U < i → F i = 0) :
    ∑ i ∈ Icc 1 D, F i = ∑ i ∈ Icc 1 (min D U), F i := by
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _))
  intro i hi hi'
  apply bound
  simp only [mem_Icc] at hi hi'
  omega

theorem actualTypeI {D U : ℕ} {z : ℝ} (hd : 1 ≤ D)
    (hU : (U:ℝ)^2 ≤ (D:ℝ)^(0.25:ℝ))
    (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ)) :
    ‖twist (D/2) D (lowMu U * lowMu U * (↑zeta : ArithmeticFunction ℤ)) (phase z)‖ ≤
      248 * (D:ℝ)^(0.93:ℝ) := by
  have dp : (1:ℝ) ≤ D := by exact_mod_cast hd
  let val (i j : ℕ) := (lowMu U i:ℂ) * (lowMu U j:ℂ) * row D z (i*j)
  have zero (i : ℕ) (hi : U < i) : lowMu U i = 0 := if_neg (not_le.mpr hi)
  rw [typeIExpand]
  have eq (i : ℕ) : Ioc (0/i) (D/i) = Icc 1 (D/i) := by ext; simp [Nat.succ_le_iff]
  simp_rw [eq]
  change ‖∑ i ∈ Icc 1 D, ∑ j ∈ Icc 1 (D/i), val i j‖ ≤ _
  rw [restrictSupport D U _ (by intro i hi; simp [val,zero i hi])]
  have cap (i : ℕ) (hi : i ∈ Icc 1 (min D U)) :
      ‖∑ j ∈ Icc 1 (D/i), val i j‖ ≤ U * (248 * (D:ℝ)^(0.68:ℝ)) := by
    rw [restrictSupport (D/i) U _ (by intro j hj; simp [val,zero j hj])]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Icc 1 (min (D/i) U), 248 * (D:ℝ)^(0.68:ℝ) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ip,ih⟩ := mem_Icc.mp hi
        obtain ⟨jp,jh⟩ := mem_Icc.mp hj
        have ml := (Nat.le_div_iff_mul_le ip).mp (jh.trans (min_le_left _ _))
        rw [mul_comm] at ml
        have ms : ((i*j:ℕ):ℝ) ≤ (U:ℝ)^2 := by
          rw [Nat.cast_mul,sq]
          exact_mod_cast Nat.mul_le_mul (ih.trans (min_le_right _ _)) (jh.trans (min_le_right _ _))
        unfold val
        rw [norm_mul,norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _)
          (mul_le_one₀ (lowBound U i) (norm_nonneg _) (lowBound U j))).trans
        exact typeIRow (Nat.mul_pos ip jp) ml (ms.trans hU) hz hz'
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (D/i) U) (by positivity)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum cap).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ ≤ (U:ℝ) * (U * (248 * (D:ℝ)^(0.68:ℝ))) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right D U) (by positivity)
    _ = (U:ℝ)^2 * (248 * (D:ℝ)^(0.68:ℝ)) := by ring
    _ ≤ (D:ℝ)^(0.25:ℝ) * (248 * (D:ℝ)^(0.68:ℝ)) := by gcongr
    _ = _ := by
      rw [show (0.93:ℝ) = 0.25+0.68 by norm_num,Real.rpow_add (by linarith : 0 < (D:ℝ))]
      ring

def typeII (D U : ℕ) (z : ℝ) :=
  twist (D/2) D (highMu U * (highMu U * (↑zeta : ArithmeticFunction ℤ))) (phase z)

theorem exactTypeII (D U : ℕ) (z : ℝ) :
    typeII D U z =
      ∑ m ∈ Icc 1 D, ∑ n ∈ Ioc (D/2/m) (D/m), (highMu U m:ℂ) *
        ((highMu U * (↑zeta : ArithmeticFunction ℤ)) n:ℂ) * e (z/((m:ℝ)*n)) := by
  unfold typeII
  rw [expandProduct]
  simp only [phase,Nat.cast_mul]

theorem highSupport {U n : ℕ} (h : n ≤ U) :
    highMu U n = 0 ∧ (highMu U * (↑zeta : ArithmeticFunction ℤ)) n = 0 := by
  have a (m : ℕ) (t : m ≤ U) : highMu U m = 0 := by
    change moebius m - (if m ≤ U then moebius m else 0) = 0
    rw [if_pos t,sub_self]
  refine ⟨a n h,?_⟩
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  simp only [Nat.mem_divisorsAntidiagonal] at hij
  obtain ⟨rfl,nz⟩ := hij
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro he; simp [he] at nz)
  simp [a i ((Nat.le_mul_of_pos_right _ jp).trans h)]

theorem separate {D U : ℕ} (z : ℝ) (hu : U ≤ D/2) :
    twist (D/2) D moebius (phase z) =
    typeII D U z - twist (D/2) D (lowMu U * lowMu U * (↑zeta : ArithmeticFunction ℤ)) (phase z) := by
  unfold typeII twist
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have low : lowMu U d = 0 := if_neg (not_le.mpr (hu.trans_lt (mem_Ioc.mp hd).1))
  have eq := congrArg (fun f : ArithmeticFunction ℤ => f d) (mobiusSplit (lowMu U))
  change moebius d = lowMu U d + lowMu U d -
    (lowMu U * lowMu U * (↑zeta : ArithmeticFunction ℤ)) d +
    (highMu U * (highMu U * (↑zeta : ArithmeticFunction ℤ))) d at eq
  rw [eq,low]
  push_cast
  ring

theorem sineTwist (x : ℝ) (h D : ℕ) :
    segment (sinPart x h) D = (twist (D/2) D moebius (phase (h*x))).im := by
  unfold twist segment
  rw [Complex.im_sum]
  apply sum_congr rfl
  intro d _
  unfold sinPart sineWave phase e
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero]
  congr 2
  ring

def cutoff (D : ℕ) := ⌊(D:ℝ)^(0.125:ℝ)⌋₊
def TypeIIEstimate : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ z : ℝ, (D:ℝ)^2 ≤ z → z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ) →
    ‖typeII D (cutoff D) z‖ ≤ (D:ℝ)^(0.955:ℝ)

theorem afterSplit (t : TypeIIEstimate) : WeightedDyadic := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp t
  have size := tendsto_rpow_atTop (show (0:ℝ) < 0.48 by norm_num)
  have large := ((tendsto_rpow_atTop (show (0:ℝ) < 0.005 by norm_num)).comp size).eventually
    (eventually_ge_atTop 249)
  filter_upwards [large,size.eventually (eventually_ge_atTop (N:ℝ)),
    size.eventually (eventually_ge_atTop 4),eventually_ge_atTop (1:ℝ)] with x hl hn hx hx'
  intro h hh D hd lo
  change 4 ≤ x ^ (0.48:ℝ) at hx
  have dp : (4:ℝ) ≤ D := hx.trans lo.le
  have dp' : (1:ℝ) ≤ D := by linarith
  have pos : (0:ℝ) < D := by linarith
  have hk := (show (h:ℝ) ≤ ⌊x ^ (0.012:ℝ)⌋₊ by exact_mod_cast (mem_Icc.mp hh).2).trans
    (Nat.floor_le (by positivity))
  have hu := (show (D:ℝ) ≤ ⌊Real.sqrt x⌋₊ by exact_mod_cast hd).trans
    (Nat.floor_le (by positivity))
  obtain ⟨hz,hz'⟩ := expandedFrequency hx' lo.le hu
    (show (1:ℝ) ≤ h by exact_mod_cast (mem_Icc.mp hh).1) hk
  have cb : (cutoff D:ℝ) ≤ (D:ℝ)^(0.125:ℝ) := Nat.floor_le (by positivity)
  have cs : (cutoff D:ℝ)^2 ≤ (D:ℝ)^(0.25:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) cb 2).trans
    rw [sq,←Real.rpow_add pos]
    norm_num
  have cu : cutoff D ≤ D/2 := by
    have s := cs.trans (Real.rpow_le_self_of_one_le dp' (by norm_num))
    have m : (cutoff D:ℝ)*2 ≤ D := by nlinarith [sq_nonneg ((cutoff D:ℝ)-2)]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by exact_mod_cast m)
  have i := actualTypeI (D:=D) (by exact_mod_cast dp') cs hz hz'
  change (N:ℝ) ≤ x ^ (0.48:ℝ) at hn
  have ii := hN D (by exact_mod_cast hn.trans lo.le) _ hz hz'
  change 249 ≤ (x ^ (0.48:ℝ)) ^ (0.005:ℝ) at hl
  have big := hl.trans (Real.rpow_le_rpow (by positivity) lo.le (by norm_num))
  rw [sineTwist,separate _ cu]
  apply (Complex.abs_im_le_norm _).trans
  apply (norm_sub_le _ _).trans
  apply (add_le_add ii i).trans
  have le := Real.rpow_le_rpow_of_exponent_le dp' (show (0.93:ℝ) ≤ 0.955 by norm_num)
  rw [show (0.96:ℝ) = 0.005+0.955 by norm_num, Real.rpow_add pos]
  linarith only [le,mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (D:ℝ)^(0.955:ℝ))]

theorem auditedReduction (m : MobiusDecay) (t : TypeIIEstimate) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  remaining m (afterSplit t)


end
end OMA.S_mo_369717
end

-- DivisorBound
section
-- DivisorGrowth from oeis-a168243, site contributions by @shalunov and @jsnider3.
/- Apache 2.0. Extracted divisor estimate. Problem import removed. See the source link below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3287f42a1499d92fd674d37136230aecf8133c2/proofs/oeis-a168243.lean#L2029-L2098
/-! ## DivisorGrowth -/
section


open Finset

namespace A168243

/-- The divisor count grows more slowly than every positive power. -/
theorem divisor_count_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  let a : ℝ := (2 : ℝ)^ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hε
  let D := 1 + 1 / (a-1)
  have hden : 0 < a-1 := sub_pos.mpr ha
  have hD : 1 ≤ D := by dsimp [D]; linarith [one_div_pos.mpr hden]
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 : ℝ)^(1/ε))
  refine ⟨D^N, pow_pos (zero_lt_one.trans_le hD) _, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n; simp [Real.zero_rpow hε.ne']
  have small (k : ℕ) : (k:ℝ)+1 ≤ D * a^k := by
    have hb := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) k
    have hone : 1 ≤ a^k := one_le_pow₀ ha.le
    dsimp [D]
    field_simp [hden.ne']
    nlinarith
  have large (p : ℕ) (hp : N ≤ p) : (2 : ℝ) ≤ (p : ℝ)^ε := by
    have hP : (2:ℝ)^(1/ε) ≤ (p:ℝ) := hN.le.trans (by exact_mod_cast hp)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) hP hε.le
    simpa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), hε.ne'] using h
  let factor := fun p : ℕ => ((p:ℝ)^ε) ^ n.factorization p
  have hf (p : ℕ) : 0 ≤ factor p := pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ)+1) ≤ (if p < N then D else 1) * factor p := by
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hx : p < N
    · rw [if_pos hx]
      exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^ε) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _) (zero_le_one.trans hD))
    · rw [if_neg hx, one_mul]
      have h2 := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 2) (n.factorization p)
      norm_num at h2
      exact (by linarith : (n.factorization p:ℝ)+1 ≤ (2:ℝ)^n.factorization p).trans
        (pow_le_pow_left₀ (by norm_num) (large p (by omega)) _)
  have hcard : (n.primeFactors.filter (· < N)).card ≤ N := by
    simpa using Finset.card_le_card (show n.primeFactors.filter (· < N) ⊆ Finset.range N from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hextra : (∏ p ∈ n.primeFactors, (if p < N then D else 1)) ≤ D^N := by
    rw [← Finset.prod_filter]; simp only [Finset.prod_const]
    exact pow_le_pow_right₀ hD hcard
  have hprod : (∏ p ∈ n.primeFactors, factor p) = (n:ℝ)^ε := by
    have hid (p : ℕ) : factor p = ((p:ℝ)^n.factorization p)^ε := by
      dsimp [factor]
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm ε,
        Real.rpow_natCast_mul (by positivity)]
    simp_rw [hid]
    rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
    have hh := congrArg (fun x : ℕ => (x:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
    push_cast at hh
    rw [← hh]
  rw [Nat.card_divisors hn, Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < N then D else 1) * factor p := Finset.prod_le_prod (by intros; positivity) hlocal
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := by rw [hprod]; exact mul_le_mul_of_nonneg_right hextra (Real.rpow_nonneg (by positivity) _)

end A168243
end
end

-- Boxes
section

namespace OMA.S_mo_369717
open Finset Filter A304916ExpSum ArithmeticFunction
noncomputable section
open scoped Classical

def tile (D : ℕ) (z : ℝ) (a b : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if D/2 < m*n ∧ m*n ≤ D then a m * b n * e (z/((m:ℝ)*n)) else 0

def boxSum (D : ℕ) (z : ℝ) (a b : ℕ → ℂ) (M K : ℕ) : ℂ :=
  ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc K (2*K), tile D z a b m n

theorem tileMasked {n : ℕ} (hn : 0 < n) (D : ℕ) (z : ℝ) (a b : ℕ → ℂ) (m : ℕ) :
    tile D z a b m n = a m * (b n * mask z (fun k => D/2/k+1) (fun k => D/k) m n) := by
  simp only [tile,mask,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hn,Nat.le_div_iff_mul_le hn,
    div_div, mul_comm (n:ℝ) (m:ℝ)]
  split <;> simp [mul_assoc]

theorem chunks (f : ℕ → ℂ) (K H : ℕ) (hp : 1 ≤ H) (C : ℝ) (hc : 0 ≤ C)
    (piece : ∀ i j, K ≤ i → i ≤ j → j ≤ 2*K → j ≤ i+H → ‖∑ n ∈ Ioc i j, f n‖ ≤ C) :
    ‖∑ n ∈ Ioc K (2*K), f n‖ ≤ ((K:ℝ)/H+1)*C := by
  have aux (r : ℕ) : ∀ j, K ≤ j → j ≤ 2*K → j ≤ K+r*H →
      ‖∑ n ∈ Ioc K j, f n‖ ≤ (r:ℝ)*C := by
    induction r with
    | zero =>
      intro j hj _ lt
      simp at lt
      rw [le_antisymm lt hj]
      simp
    | succ r ih =>
      intro j hj jk lt
      rw [Nat.succ_mul] at lt
      let i := min j (K+r*H)
      have ki : K ≤ i := by unfold i; omega
      have ij : i ≤ j := min_le_left _ _
      rw [← sum_Ioc_consecutive f ki ij,Nat.cast_succ,add_mul,one_mul]
      exact (norm_add_le _ _).trans (add_le_add (ih i ki (ij.trans jk) (min_le_right _ _))
        (piece i j ki ij jk (by unfold i; omega)))
  have t : K < (K/H+1)*H := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  apply (aux (K/H+1) (2*K) (by omega) le_rfl (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ hc
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < H)]
  exact_mod_cast Nat.div_mul_le_self K H

def validCoeff (D : ℕ) (W : ℝ) (a : ℕ → ℂ) :=
  (∀ n, n ≤ cutoff D → a n = 0) ∧ (∀ n, ‖a n‖ ≤ W)

theorem boxDirect {D M K : ℕ} {z W : ℝ} {a b : ℕ → ℂ}
    (hd : (2:ℝ)^200 ≤ D) (hm : 1 ≤ M) (hk : 1 ≤ K) (ord : K ≤ M)
    (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ))
    (aa : validCoeff D W a) (bb : validCoeff D W b) :
    ‖boxSum D z a b M K‖ ≤ 8*W^2*(D:ℝ)^(0.95:ℝ) := by
  have dp : (1:ℝ) ≤ D := by linarith
  have pos : (0:ℝ) < D := by linarith
  by_cases nz : ∃ m ∈ Ioc M (2*M), ∃ n ∈ Ioc K (2*K), tile D z a b m n ≠ 0
  case neg =>
    push Not at nz
    unfold boxSum
    rw [sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => nz i hi j hj)),norm_zero]
    positivity
  obtain ⟨m,hm',n,hn',ne⟩ := nz
  obtain ⟨ml,mu⟩ := mem_Ioc.mp hm'
  obtain ⟨nl,nu⟩ := mem_Ioc.mp hn'
  have ok : D/2 < m*n ∧ m*n ≤ D := by
    by_contra bad
    exact ne (by simp [tile,bad])
  have nk : cutoff D < n := by
    by_contra! bad
    exact ne (by simp [tile,bb.1 n bad])
  have small : (D:ℝ) ≤ 8*((M:ℝ)*K) := by
    have v := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp ok.1
    have w := Nat.mul_le_mul mu nu
    have : D ≤ 8*(M*K) := by nlinarith
    exact_mod_cast this
  have big : (M:ℝ)*K ≤ D := by exact_mod_cast (Nat.mul_le_mul ml.le nl.le).trans ok.2
  let B := (D:ℝ)^(0.1:ℝ)
  let H := ⌊B⌋₊
  have one : 1 ≤ B := Real.one_le_rpow dp (by norm_num)
  have bp : 0 < B := by linarith
  have hp : 1 ≤ H := Nat.le_floor (by simpa)
  have hr : (1:ℝ) ≤ H := by exact_mod_cast hp
  have hB : (H:ℝ) ≤ B := Nat.floor_le bp.le
  have kB : B ≤ 2*K := by
    have r : (D:ℝ)^(0.125:ℝ) < n := (Nat.lt_floor_add_one _).trans_le
      (show (cutoff D:ℝ)+1 ≤ n by exact_mod_cast nk)
    exact (Real.rpow_le_rpow_of_exponent_le dp (by norm_num : (0.1:ℝ) ≤ 0.125)).trans
      (r.le.trans (by exact_mod_cast nu))
  have fB : B ≤ 2*H := by linarith [show B < (H:ℝ)+1 from Nat.lt_floor_add_one B]
  have count : ((K:ℝ)/H+1)*B ≤ 4*K := by
    have v : (K:ℝ)/H*B ≤ 2*K := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<H)]
      nlinarith [mul_le_mul_of_nonneg_left fB (Nat.cast_nonneg (α:=ℝ) K)]
    linarith
  let f (n : ℕ) := ∑ m ∈ Ioc M (2*M), tile D z a b m n
  let C := 2*W^2*M*Real.sqrt B
  have localBound (i j : ℕ) (ki : K ≤ i) (_ : i ≤ j) (jk : j ≤ 2*K) (w : j ≤ i+H) :
      ‖∑ n ∈ Ioc i j, f n‖ ≤ C := by
    unfold f
    rw [sum_comm]
    have eq (m : ℕ) (n : ℕ) (hn : n ∈ Ioc i j) := tileMasked
      (show 0 < n from lt_of_le_of_lt (show 0 ≤ K by omega) (ki.trans_lt (mem_Ioc.mp hn).1)) D z a b m
    simp_rw [show ∀ m, (∑ n ∈ Ioc i j, tile D z a b m n) =
        a m * ∑ n ∈ Ioc i j, b n * mask z (fun k => D/2/k+1) (fun k => D/k) m n from
      fun m => by rw [mul_sum]; exact sum_congr rfl (eq m)]
    refine intervalBlock (K:=(K:ℝ)) (D:=(D:ℝ)) hd hm (by exact_mod_cast hk)
      (by exact_mod_cast ord) small big hz hz' _ _ _ ?_ ?_ ?_ a b (fun m _ => aa.2 m) (fun n _ => bb.2 n)
    · rw [Nat.card_Ioc]
      exact le_trans (by exact_mod_cast (show j-i ≤ H by omega)) hB
    · intro r hr'
      rw [mem_Ioc] at hr'
      exact ⟨by exact_mod_cast (show K ≤ r by omega),by exact_mod_cast (show r ≤ 2*K by omega)⟩
    · intro u hu v hv
      rw [mem_Ioc] at hu hv
      apply le_trans _ hB
      rw [sub_le_iff_le_add]
      exact_mod_cast (show v ≤ H+u by omega)
  unfold boxSum
  rw [sum_comm]
  apply (chunks f K H hp C (by unfold C; positivity) localBound).trans
  have sq : 0 < Real.sqrt B := Real.sqrt_pos.mpr bp
  apply (mul_le_mul_iff_left₀ sq).mp
  unfold C
  calc
    _ = 2*W^2*M*(((K:ℝ)/H+1)*B) := by
      linear_combination 2*W^2*M*((K:ℝ)/H+1) * Real.sq_sqrt bp.le
    _ ≤ 2*W^2*M*(4*K) := by gcongr
    _ = 8*W^2*((M:ℝ)*K) := by ring
    _ ≤ 8*W^2*D := by gcongr
    _ = _ := by
      have e : (D:ℝ)^(0.95:ℝ)*Real.sqrt B = D := by
        unfold B
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul pos.le, ←Real.rpow_add pos]
        norm_num
      rw [mul_assoc (8*W^2),e]

theorem boxBoth {D M K : ℕ} {z W : ℝ} {a b : ℕ → ℂ}
    (hd : (2:ℝ)^200 ≤ D) (hm : 1 ≤ M) (hk : 1 ≤ K)
    (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ))
    (aa : validCoeff D W a) (bb : validCoeff D W b) :
    ‖boxSum D z a b M K‖ ≤ 8*W^2*(D:ℝ)^(0.95:ℝ) := by
  rcases le_total K M with t|t
  · exact boxDirect hd hm hk t hz hz' aa bb
  have eq : boxSum D z a b M K = boxSum D z b a K M := by
    unfold boxSum
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    unfold tile
    rw [mul_comm m n,mul_comm (m:ℝ) (n:ℝ),mul_comm (a m) (b n)]
  rw [eq]
  exact boxDirect hd hk hm t hz hz' bb aa

theorem byPowers (f : ℕ → ℂ) (j : ℕ) (R : ℝ)
    (hr : ∀ i : ℕ, ‖∑ k ∈ Ioc (2^i) (2*2^i), f k‖ ≤ R) :
    ‖∑ k ∈ Ioc 1 (2^j), f k‖ ≤ j*R := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (by positivity)
    rw [pow_succ',←sum_Ioc_consecutive f le (by omega),Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (hr j))

theorem byGrid {D : ℕ} {z W : ℝ} {a b : ℕ → ℂ}
    (hd : (2:ℝ)^200 ≤ D) (hz : (D:ℝ)^2 ≤ z) (hz' : z ≤ (D:ℝ)^2 * (D:ℝ)^(0.109:ℝ))
    (aa : validCoeff D W a) (bb : validCoeff D W b) (j : ℕ) :
    ‖∑ m ∈ Ioc 1 (2^j), ∑ n ∈ Ioc 1 (2^j), tile D z a b m n‖ ≤
      j*(j*(8*W^2*(D:ℝ)^(0.95:ℝ))) := by
  apply byPowers
  intro i
  rw [sum_comm]
  apply byPowers
  intro k
  rw [sum_comm]
  exact boxBoth hd (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) hz hz' aa bb

end
end OMA.S_mo_369717
end

-- Weighted
section

namespace OMA.S_mo_369717
open Finset Filter A304916ExpSum ArithmeticFunction
noncomputable section
open scoped Classical

def coef (D : ℕ) (f : ArithmeticFunction ℤ) (m : ℕ) : ℂ :=
  if m ≤ D then (f m:ℂ) else 0

def first (D : ℕ) := coef D (highMu (cutoff D))
def second (D : ℕ) := coef D (highMu (cutoff D) * (↑zeta : ArithmeticFunction ℤ))

theorem embed {D N : ℕ} (hd : 1 ≤ D) (hn : D ≤ N) (z : ℝ) :
    typeII D (cutoff D) z = ∑ m ∈ Ioc 1 N, ∑ n ∈ Ioc 1 N, tile D z (first D) (second D) m n := by
  have hp : 1 ≤ cutoff D := Nat.le_floor (by
    simpa using Real.one_le_rpow (show (1:ℝ) ≤ D by exact_mod_cast hd) (show (0:ℝ) ≤ 0.125 by norm_num))
  have fa : first D 1 = 0 := by simp [first,coef,(highSupport hp).1]
  have fb : second D 1 = 0 := by simp [second,coef,(highSupport hp).2]
  have extend (f : ℕ → ℂ) (h : f 1 = 0) :
      ∑ i ∈ Icc 1 N, f i = ∑ i ∈ Ioc 1 N, f i := by
    symm
    apply sum_subset (fun i hi => mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩)
    intro i hi hi'
    rw [mem_Icc] at hi
    rw [mem_Ioc] at hi'
    rwa [show i = 1 by omega]
  have eq : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, tile D z (first D) (second D) m n) =
      ∑ m ∈ Ioc 1 N, ∑ n ∈ Ioc 1 N, tile D z (first D) (second D) m n := by
    rw [extend _ (by simp [tile,fa])]
    exact sum_congr rfl fun m _ => extend _ (by simp [tile,fb])
  rw [←eq,exactTypeII]
  symm
  rw [restrictSupport N D _ (by intro i hi; simp [tile,first,coef,not_le.mpr hi]),min_eq_right hn]
  apply sum_congr rfl
  intro m hm
  obtain ⟨pm,md⟩ := mem_Icc.mp hm
  symm
  have sub : Ioc (D/2/m) (D/m) ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lo,up.trans ((Nat.div_le_self _ _).trans hn)⟩
  have key (n : ℕ) : n ∈ Ioc (D/2/m) (D/m) ↔ D/2 < m*n ∧ m*n ≤ D := by
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul pm,Nat.le_div_iff_mul_le pm,mul_comm m n]
  apply sum_subset_zero_on_sdiff sub
  · intro n hn'
    have bad := mt (key n).mpr (mem_sdiff.mp hn').2
    simp [tile,bad]
  · intro n h
    have nd := (mem_Ioc.mp h).2.trans (Nat.div_le_self _ _)
    simp [tile,(key n).mp h,first,second,coef,nd,md]

theorem highNorm (U n : ℕ) : ‖(highMu U n:ℂ)‖ ≤ 1 := by
  by_cases hn : n ≤ U
  · simp [(highSupport hn).1]
  change ‖((moebius n - (if n ≤ U then moebius n else 0):ℤ):ℂ)‖ ≤ 1
  rw [if_neg hn,sub_zero,Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n:=n)

theorem divisorNorm (U n : ℕ) :
    ‖((highMu U * (↑zeta : ArithmeticFunction ℤ)) n:ℂ)‖ ≤ (n.divisors.card:ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  change ‖((∑ p ∈ n.divisorsAntidiagonal, highMu U p.1 * ((zeta p.2:ℕ):ℤ) : ℤ):ℂ)‖ ≤ _
  rw [Nat.sum_divisorsAntidiagonal (fun i j => highMu U i * ((zeta j:ℕ):ℤ)), Int.cast_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ n.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [Int.cast_mul,Int.cast_natCast,zeta_apply]
      split
      · simp
      · simpa using highNorm U i
    _ = _ := by simp

theorem coeffBound : ∀ᶠ D : ℕ in atTop, validCoeff D ((D:ℝ)^(0.001:ℝ)) (first D) ∧
    validCoeff D ((D:ℝ)^(0.001:ℝ)) (second D) := by
  obtain ⟨C,cp,cb⟩ := A168243.divisor_count_bound (show (0:ℝ) < 0.0005 by norm_num)
  have big := ((tendsto_rpow_atTop (show (0:ℝ) < 0.0005 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  filter_upwards [big,eventually_ge_atTop (1:ℕ)] with D large hd
  change C ≤ (D:ℝ)^(0.0005:ℝ) at large
  have dr : (1:ℝ) ≤ D := by exact_mod_cast hd
  have dp : (0:ℝ) < D := by linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro n h
    simp [first,coef,(highSupport h).1]
  · intro n
    unfold first coef
    split
    · exact (highNorm _ _).trans (Real.one_le_rpow dr (by norm_num))
    · rw [norm_zero]; positivity
  · intro n h
    simp [second,coef,(highSupport h).2]
  · intro n
    unfold second coef
    split
    next hn =>
      apply ((divisorNorm _ _).trans (cb n)).trans
      have le := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)) (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 0.0005)
      apply (mul_le_mul large le (by positivity) (by positivity)).trans
      rw [←Real.rpow_add dp]
      norm_num
    · rw [norm_zero]; positivity

theorem gridCount : ∀ᶠ D : ℕ in atTop, ∃ j : ℕ, D ≤ 2^j ∧ (j:ℝ) ≤ (D:ℝ)^(0.001:ℝ) := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have big := ((tendsto_rpow_atTop (show (0:ℝ) < 0.0005 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2000 / Real.log 2 + 1))
  filter_upwards [big,eventually_ge_atTop (1:ℕ)] with D large hd
  change 2000 / Real.log 2 + 1 ≤ (D:ℝ)^(0.0005:ℝ) at large
  have dr : (1:ℝ) ≤ D := by exact_mod_cast hd
  have dp : (0:ℝ) < D := by linarith
  let j := ⌈Real.log D / Real.log 2⌉₊
  refine ⟨j,?_,?_⟩
  · have e := (div_le_iff₀ l).mp (Nat.le_ceil (Real.log D / Real.log 2))
    have r : (D:ℝ) ≤ (2:ℝ)^j := by
      rw [← Real.log_le_log_iff dp (by positivity),Real.log_pow]
      exact e
    exact_mod_cast r
  · have ce : (j:ℝ) < Real.log D / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg dr) l.le)
    have ll := Real.log_le_sub_one_of_pos (by positivity : 0 < (D:ℝ)^(0.0005:ℝ))
    rw [Real.log_rpow dp] at ll
    have lg : Real.log D ≤ 2000 * (D:ℝ)^(0.0005:ℝ) := by linarith
    have one := Real.one_le_rpow dr (by norm_num : (0:ℝ) ≤ 0.0005)
    apply ce.le.trans
    calc
      _ ≤ 2000 * (D:ℝ)^(0.0005:ℝ)/Real.log 2 + (D:ℝ)^(0.0005:ℝ) :=
        add_le_add (div_le_div_of_nonneg_right lg l.le) one
      _ = (2000 / Real.log 2 + 1) * (D:ℝ)^(0.0005:ℝ) := by ring
      _ ≤ (D:ℝ)^(0.0005:ℝ)*(D:ℝ)^(0.0005:ℝ) := by gcongr
      _ = _ := by rw [←Real.rpow_add dp]; norm_num

theorem reciprocalProved : TypeIIEstimate := by
  have huge := (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((2:ℝ)^200))
  have big := ((tendsto_rpow_atTop (show (0:ℝ) < 0.001 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)
  filter_upwards [huge,big,gridCount,coeffBound,eventually_ge_atTop (1:ℕ)] with D hd hb gg cc one
  intro z hz hz'
  change (2:ℝ)^200 ≤ D at hd
  change 8 ≤ (D:ℝ)^(0.001:ℝ) at hb
  obtain ⟨j,hj,jb⟩ := gg
  rw [embed one hj]
  apply (byGrid hd hz hz' cc.1 cc.2 j).trans
  have pos : (0:ℝ) < D := by exact_mod_cast one
  let R := (D:ℝ)^(0.001:ℝ)
  calc
    _ ≤ R*(R*(R*R^2*(D:ℝ)^(0.95:ℝ))) := by unfold R; gcongr
    _ = _ := by
      unfold R
      rw [sq,← Real.rpow_add pos,← Real.rpow_add pos,← Real.rpow_add pos,
        ← Real.rpow_add pos,← Real.rpow_add pos]
      norm_num

theorem weightedProved : WeightedDyadic := afterSplit reciprocalProved
theorem allWavesProved : LongDyadic := longOfWeighted weightedProved
theorem sawProved : ∀ᶠ x : ℝ in atTop, ∀ i ≤ ⌊Real.sqrt x⌋₊,
    |pre (saw x) i| ≤ x ^ (0.495:ℝ) := smoothSaw allWavesProved

theorem lastInput (m : MobiusDecay) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  auditedReduction m reciprocalProved


end
end OMA.S_mo_369717
end

-- MertensBridge
section

/-! Recover the sum of μ(n)/n from an ordinary Mertens estimate by a finite hyperbola identity. -/
namespace OMA.S_mo_369717
open Finset Filter ArithmeticFunction
noncomputable section
open scoped Classical

theorem floorBy (X : ℝ) (hx : 0 ≤ X) {m : ℕ} (hm : 1 ≤ m) : ⌊X⌋₊/m = ⌊X/m⌋₊ := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have testFloor (n : ℕ) (x : ℝ) (h : 0 ≤ x) : n ≤ ⌊x⌋₊ ↔ (n:ℝ) ≤ x :=
    ⟨fun h' => (Nat.cast_le.mpr h').trans (Nat.floor_le h),Nat.le_floor⟩
  apply le_antisymm
  · rw [testFloor _ _ (div_nonneg hx mp.le),le_div_iff₀ mp,←Nat.cast_mul,←testFloor _ _ hx]
    exact Nat.div_mul_le_self _ _
  · rw [Nat.le_div_iff_mul_le hm,testFloor _ _ hx,Nat.cast_mul,←le_div_iff₀ mp]
    exact Nat.floor_le (div_nonneg hx mp.le)

theorem hyper (X : ℝ) (hx : 0 ≤ X) (f g : ArithmeticFunction ℤ) :
    (∑ d ∈ Icc 1 ⌊X⌋₊, ((f*g) d:ℝ)) =
      ∑ m ∈ Icc 1 ⌊X⌋₊, (f m:ℝ) * ∑ n ∈ Icc 1 ⌊X/m⌋₊, (g n:ℝ) := by
  have t := congrArg Complex.re (expandProduct 0 ⌊X⌋₊ f g (fun _ => 1))
  have eq (n : ℕ) : Ioc 0 n = Icc 1 n := by ext; simp [Nat.succ_le_iff]
  simp only [twist,eq,Complex.re_sum,mul_one,Complex.intCast_re,Complex.mul_re,Complex.intCast_im,
    zero_mul,sub_zero,Nat.zero_div] at t
  apply t.trans
  apply sum_congr rfl
  intro m hm
  rw [floorBy X hx (mem_Icc.mp hm).1, mul_sum]

theorem hyperbola (y : ℝ) (hy : 1 ≤ y) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (moebius d:ℝ) * (⌊y^2/d⌋₊:ℝ)) +
      (∑ k ∈ Icc 1 ⌊y⌋₊, ((mertens (y^2/k):ℝ) - (mertens y:ℝ))) = 1 := by
  let U := ⌊y⌋₊
  let N := ⌊y^2⌋₊
  let Z : ArithmeticFunction ℤ := ↑zeta
  have gy : y ≤ y^2 := by nlinarith
  have un : U ≤ N := Nat.floor_mono gy
  have all : lowMu U * Z + Z * highMu U = 1 := by
    rw [mul_comm Z,←add_mul]
    unfold highMu
    rw [add_sub_cancel,show Z = (↑zeta : ArithmeticFunction ℤ) from rfl,moebius_mul_coe_zeta]
  have h (d : ℕ) (hd : 1 ≤ d) : (Z d:ℝ) = 1 := by
    change (((zeta d:ℕ):ℤ):ℝ) = 1
    simp [zeta_apply, Nat.ne_of_gt hd]
  have low : (∑ d ∈ Icc 1 N, ((lowMu U * Z) d:ℝ)) =
      ∑ d ∈ Icc 1 U, (moebius d:ℝ) * (⌊y^2/d⌋₊:ℝ) := by
    rw [hyper (y^2) (sq_nonneg _)]
    symm
    apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl un)
    · intro i hi
      simp only [Finset.mem_sdiff,mem_Icc] at hi
      have le : ¬ i ≤ U := by omega
      rw [show lowMu U i = 0 from if_neg le]
      simp
    · intro i hi
      rw [show lowMu U i = moebius i from if_pos (mem_Icc.mp hi).2]
      have e : (∑ n ∈ Icc 1 ⌊y^2/i⌋₊, (Z n:ℝ)) = ∑ _n ∈ Icc 1 ⌊y^2/i⌋₊, (1:ℝ) :=
        sum_congr rfl fun n hn => h n (mem_Icc.mp hn).1
      simp [e]
  have high : (∑ d ∈ Icc 1 N, ((Z * highMu U) d:ℝ)) =
      ∑ k ∈ Icc 1 U, ((mertens (y^2/k):ℝ) - (mertens y:ℝ)) := by
    rw [hyper (y^2) (sq_nonneg _)]
    symm
    apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl un)
    · intro i hi
      simp only [Finset.mem_sdiff,mem_Icc] at hi
      have lt : U < i := by omega
      have ip : (0:ℝ) < i := by exact_mod_cast hi.1.1
      have yi : y ≤ i := (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast lt)
      have le : ⌊y^2/i⌋₊ ≤ U := Nat.floor_mono ((div_le_iff₀ ip).mpr (by nlinarith))
      rw [sum_eq_zero (fun n hn => by
        rw [(highSupport ((mem_Icc.mp hn).2.trans le)).1,Int.cast_zero]),mul_zero]
    · intro i hi
      obtain ⟨il,iu⟩ := mem_Icc.mp hi
      have ip : (0:ℝ) < i := by exact_mod_cast il
      have yi : (i:ℝ) ≤ y := (Nat.cast_le.mpr iu).trans (Nat.floor_le (by linarith))
      have le : U ≤ ⌊y^2/i⌋₊ := Nat.floor_mono ((le_div_iff₀ ip).mpr (by nlinarith))
      have rel : (∑ n ∈ Icc 1 ⌊y^2/i⌋₊, (lowMu U n:ℝ)) = (mertens y:ℝ) := by
        rw [mertens,Int.cast_sum]
        symm
        apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl le)
        · intro n hn
          simp only [Finset.mem_sdiff,mem_Icc] at hn
          rw [show lowMu U n = 0 from if_neg (by omega), Int.cast_zero]
        · intro n hn
          rw [show lowMu U n = moebius n from if_pos (mem_Icc.mp hn).2]
      rw [h i il,one_mul,←rel,mertens,Int.cast_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      exact (Int.cast_sub (R:=ℝ) (moebius n) (lowMu U n)).symm
  rw [←low,←high,←sum_add_distrib]
  have e (d : ℕ) : ((lowMu U * Z) d:ℝ) + ((Z * highMu U) d:ℝ) = if d=1 then 1 else 0 := by
    rw [←Int.cast_add]
    change (( (lowMu U * Z + Z * highMu U) d):ℝ) = _
    rw [all, ArithmeticFunction.one_apply]
    split <;> simp [*]
  have nn : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  simp_rw [e]
  simp [nn]

theorem mSmallFromTail {y B : ℝ} (hy : 1 ≤ y) (hb : 0 < B) (by' : B ≤ y)
    (mt : ∀ u ≥ y, |(mertens u:ℝ)| ≤ u/B) :
    |mSmall y| ≤ (4+2*Real.log y)/B := by
  have yp : 0 < y := by linarith
  let S := Icc 1 ⌊y⌋₊
  let G (d : ℕ) := (moebius d:ℝ) * (⌊y^2/d⌋₊:ℝ)
  let T (k : ℕ) := (mertens (y^2/k):ℝ) - (mertens y:ℝ)
  have eq : y^2 * mSmall y =
      (∑ d ∈ S, (moebius d:ℝ) * (y^2/d - ⌊y^2/d⌋₊)) + (1 - ∑ k ∈ S, T k) := by
    have hyp : ∑ d ∈ S, G d = 1 - ∑ k ∈ S, T k := eq_sub_of_add_eq (hyperbola y hy)
    rw [←hyp,←sum_add_distrib,mSmall,mPref,mul_sum]
    apply sum_congr rfl
    intro d _
    unfold G
    ring
  have small : |∑ d ∈ S, (moebius d:ℝ) * (y^2/d - ⌊y^2/d⌋₊)| ≤ y := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ S, (1:ℝ) := by
        apply sum_le_sum
        intro d _
        rw [abs_mul]
        apply mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n:=d))) (abs_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
        linarith [Nat.lt_floor_add_one (y^2/(d:ℝ))]
      _ ≤ y := by simp [S,Nat.floor_le yp.le]
  have tail : |∑ k ∈ S, T k| ≤ (2*y^2/B)*(1+Real.log y) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hlog y hy) (by positivity : 0 ≤ 2*y^2/B))
    rw [hh,mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨kp,ky⟩ := mem_Icc.mp hk
    have kr : (0:ℝ) < k := by exact_mod_cast kp
    have kl := (Nat.cast_le.mpr ky).trans (Nat.floor_le yp.le)
    have lb : y ≤ y^2/k := (le_div_iff₀ kr).mpr (by nlinarith)
    apply (abs_sub _ _).trans
    apply (add_le_add (mt _ lb) ((mt y le_rfl).trans (div_le_div_of_nonneg_right lb hb.le))).trans
    exact le_of_eq (by ring)
  have q : y^2 * |mSmall y| ≤ y + (1 + 2*y^2/B*(1+Real.log y)) := by
    have eq' := congrArg abs eq
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)] at eq'
    rw [eq']
    apply (abs_add_le _ _).trans
    apply add_le_add small
    apply (abs_sub _ _).trans
    simpa only [abs_one] using add_le_add (le_refl (1:ℝ)) tail
  apply (mul_le_mul_iff_right₀ (show 0 < y^2 by positivity)).mp
  apply q.trans
  have yb : (y+1)*B ≤ 2*y^2 := by nlinarith
  field_simp
  linarith only [yb]

def ClassicalMertens : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ y : ℝ in atTop, |(mertens y:ℝ)| ≤ y / budget a y

theorem decayOfMertens (m : ClassicalMertens) : MobiusDecay := by
  obtain ⟨a,ap,am⟩ := m
  obtain ⟨Y,hY⟩ := eventually_atTop.mp am
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop (1:ℝ),
    rootLarge.eventually (eventually_ge_atTop (max a 1)),
    rootLarge.eventually (polyDom (show 0 < a/2 by positivity))] with y hy hy' h hp
  have yp : 0 < y := by linarith
  have r : rootLog y ^ 2 = Real.log y := Real.sq_sqrt (Real.log_nonneg hy')
  have ry : 1 ≤ rootLog y := (le_max_right _ _).trans h
  have bp : 0 < budget a y := Real.exp_pos _
  have byy : budget a y ≤ y := by
    rw [budget, ←Real.log_le_log_iff (Real.exp_pos _) yp,Real.log_exp]
    have ar := (le_max_left _ _).trans h
    nlinarith
  have tail (u : ℝ) (hu : y ≤ u) : |(mertens u:ℝ)| ≤ u / budget a y := by
    apply (hY _ (hy.trans hu)).trans
    apply div_le_div_of_nonneg_left (by linarith) bp
    unfold budget rootLog
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log yp hu)) ap.le
  let B := budget (a/4) y
  have b : 0 < B := Real.exp_pos _
  have bd : B^2 = Real.exp (a/2*rootLog y) := by
    unfold B budget
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have full : budget a y = B^2 * B^2 := by
    rw [bd,←Real.exp_add,budget]
    congr 1
    ring
  have rate : 4+2*Real.log y ≤ B^2 := by
    rw [bd]
    apply le_trans _ hp
    have z : 1 ≤ rootLog y ^ 2 := one_le_pow₀ ry
    nlinarith [sq_nonneg (rootLog y ^ 2 - 1)]
  have goal : (4+2*Real.log y) / budget a y ≤ 1/B^2 := by
    rw [full,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right rate (by positivity)
  refine ⟨(mSmallFromTail hy' bp byy tail).trans goal,?_⟩
  rw [abs_div,abs_of_pos yp]
  apply (div_le_div_of_nonneg_right (tail y le_rfl) yp.le).trans
  apply le_trans _ goal
  have e : y / budget a y / y = 1 / budget a y := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [Real.log_nonneg hy']) bp.le

theorem classicalOfRH (rh : _root_.RiemannHypothesis) : ClassicalMertens := by
  have h : RHStrip := by
    rintro _ ⟨s,hs,pos,up,rfl⟩
    apply rh s hs
    · rintro ⟨n,he⟩
      rw [he] at pos
      simp at pos
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro e
      simp [e] at up
  have t := unconditionalZeta.2.2 h
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [t,rootLarge.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (1:ℝ)] with y hy h4 one
  have yp : 0 < y := by linarith
  apply hy.trans
  rw [le_div_iff₀ (show 0 < budget 1 y from Real.exp_pos _), budget,
    Real.rpow_def_of_pos yp,←Real.exp_add,←Real.log_le_log_iff (Real.exp_pos _) yp,Real.log_exp]
  have sq : rootLog y ^ 2 = Real.log y := Real.sq_sqrt (Real.log_nonneg one)
  change 4 ≤ rootLog y at h4
  nlinarith

theorem ofMertens (m : ClassicalMertens) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  lastInput (decayOfMertens m)

theorem ofRH (rh : _root_.RiemannHypothesis) :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  ofMertens (classicalOfRH rh)


end
end OMA.S_mo_369717
end

-- Region
section
-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/74d1a4ce3c20ae5159275afe32093af8bc461cf1/proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R5.H2.lean
-- Changed imports, excerpted the zero-free and logarithmic derivative sections.

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Licensed under Apache-2.0. See LICENSE and NOTICE.
-- Adapted for R5 from lefttosolve2/open-math-agents at cdebf15c1181655de010ca6aef6ea326b82de276
--   PartitionParity.bellaiche_nicolas.odd_explicit.R4.H2.R1.H2.lean

-- 当前目标为 PartitionParity.bellaiche_nicolas.odd_explicit.R5.H2。
-- Credit: @ordinarybob

/-! Explicit zero-free regions modulo 8 and explicit Prime Number Theorem lower bound
`π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`. -/

namespace ZFRMod8

open Complex Real Filter Finset Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 1. Dirichlet characters modulo 4 and 8 -/

def χm4 : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]

private def χ8Int (a : ZMod 8) : ℤ :=
  match a.val with
  | 1 => 1
  | 3 => -1
  | 5 => -1
  | 7 => 1
  | _ => 0

private def χm8Int (a : ZMod 8) : ℤ :=
  match a.val with
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | _ => 0

private lemma χ8Int_mul (a b : ZMod 8) : χ8Int (a * b) = χ8Int a * χ8Int b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma χm8Int_mul (a b : ZMod 8) : χm8Int (a * b) = χm8Int a * χm8Int b := by
  fin_cases a <;> fin_cases b <;> decide

def χ8 : DirichletCharacter ℂ 8 where
  toFun a := (χ8Int a : ℂ)
  map_one' := by rw [show χ8Int 1 = 1 by decide]; norm_cast
  map_mul' a b := by rw [χ8Int_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have hnotcop : ¬ Nat.Coprime a.val 8 := fun hc =>
      ha (by rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime a.val 8).mpr hc)
    have h0 : χ8Int a = 0 := by
      fin_cases a <;> first | decide | (exfalso; apply hnotcop; decide)
    simp [h0]

def χm8 : DirichletCharacter ℂ 8 where
  toFun a := (χm8Int a : ℂ)
  map_one' := by rw [show χm8Int 1 = 1 by decide]; norm_cast
  map_mul' a b := by rw [χm8Int_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have hnotcop : ¬ Nat.Coprime a.val 8 := fun hc =>
      ha (by rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime a.val 8).mpr hc)
    have h0 : χm8Int a = 0 := by
      fin_cases a <;> first | decide | (exfalso; apply hnotcop; decide)
    simp [h0]

lemma χm4_ne_one : χm4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = 1 at h3
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at h3
  norm_num at h3

lemma χ8_ne_one : χ8 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 8 => f (3 : ZMod 8)) h
  have hu : IsUnit (3 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change ((χ8Int (3 : ZMod 8) : ℤ) : ℂ) = 1 at h3
  rw [show χ8Int (3 : ZMod 8) = -1 by decide] at h3
  norm_num at h3

lemma χm8_ne_one : χm8 ≠ 1 := by
  intro h
  have h5 := congrArg (fun f : DirichletCharacter ℂ 8 => f (5 : ZMod 8)) h
  have hu : IsUnit (5 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  rw [MulChar.one_apply hu] at h5
  change ((χm8Int (5 : ZMod 8) : ℤ) : ℂ) = 1 at h5
  rw [show χm8Int (5 : ZMod 8) = -1 by decide] at h5
  norm_num at h5

lemma χm4_nat_apply (n : ℕ) :
    χm4 (n : ZMod 4) = match n % 4 with | 1 => 1 | 3 => -1 | _ => 0 := by
  change (ZMod.χ₄ (n : ZMod 4) : ℂ) = _
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [ZMod.χ₄_nat_eq_if_mod_four, h2]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num

lemma χ8_nat_apply (n : ℕ) :
    χ8 (n : ZMod 8) = match n % 8 with | 1 => 1 | 3 => -1 | 5 => -1 | 7 => 1 | _ => 0 := by
  change (χ8Int (n : ZMod 8) : ℂ) = _
  unfold χ8Int
  rw [ZMod.val_natCast]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma χm8_nat_apply (n : ℕ) :
    χm8 (n : ZMod 8) = match n % 8 with | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0 := by
  change (χm8Int (n : ZMod 8) : ℂ) = _
  unfold χm8Int
  rw [ZMod.val_natCast]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma χm4_sq : χm4 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) * ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 4).val 4 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 4).val 4).mp (by simp)
  have hint : ∀ b : ZMod 4, Nat.Coprime b.val 4 → ZMod.χ₄ b * ZMod.χ₄ b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma χ8_sq : χ8 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((χ8Int (a : ZMod 8) : ℤ) : ℂ) * ((χ8Int (a : ZMod 8) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 8).val 8 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 8).val 8).mp (by simp)
  have hint : ∀ b : ZMod 8, Nat.Coprime b.val 8 → χ8Int b * χ8Int b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma χm8_sq : χm8 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((χm8Int (a : ZMod 8) : ℤ) : ℂ) * ((χm8Int (a : ZMod 8) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 8).val 8 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 8).val 8).mp (by simp)
  have hint : ∀ b : ZMod 8, Nat.Coprime b.val 8 → χm8Int b * χm8Int b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma indicator_mod8_five (n : ℕ) :
    (if n % 8 = 5 then (1 : ℂ) else 0) =
      (1 / 4 : ℂ) * ((if n % 2 = 1 then (1 : ℂ) else 0) +
        χm4 (n : ZMod 4) - χ8 (n : ZMod 8) - χm8 (n : ZMod 8)) := by
  rw [χm4_nat_apply, χ8_nat_apply, χm8_nat_apply]
  have h4 : n % 4 = (n % 8) % 4 := by omega
  have h2 : n % 2 = (n % 8) % 2 := by omega
  rw [h4, h2]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

/- ### 2. Partial sum bounds for `χm4`, `χ8`, `χm8` -/

def charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

lemma charPartialSum_χm4_re (n : ℕ) :
    charPartialSum χm4 n = match n % 4 with | 1 => 1 | 2 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm4_nat_apply]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (n % 4) <;> norm_num

lemma charPartialSum_χ8_re (n : ℕ) :
    charPartialSum χ8 n = match n % 8 with | 1 => 1 | 2 => 1 | 5 => -1 | 6 => -1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χ8_nat_apply]
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h1]
    interval_cases (n % 8) <;> norm_num

lemma charPartialSum_χm8_re (n : ℕ) :
    charPartialSum χm8 n =
      match n % 8 with | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm8_nat_apply]
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h1]
    interval_cases (n % 8) <;> norm_num

lemma norm_charPartialSum_χm4_le (n : ℕ) : ‖charPartialSum χm4 n‖ ≤ 2 := by
  rw [charPartialSum_χm4_re]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num

lemma norm_charPartialSum_χ8_le (n : ℕ) : ‖charPartialSum χ8 n‖ ≤ 2 := by
  rw [charPartialSum_χ8_re]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma norm_charPartialSum_χm8_le (n : ℕ) : ‖charPartialSum χm8 n‖ ≤ 2 := by
  rw [charPartialSum_χm8_re]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

/- ### 3. Elementary `cpow` difference and `n^(-3/2)` sum bounds -/

lemma norm_ofReal_cpow_eq_rpow {u : ℝ} (hu : 0 < u) (z : ℂ) :
    ‖(u : ℂ) ^ z‖ = u ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]

lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * (b - a) * a ^ (-s.re - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
    simpa [Function.comp_def] using h1.comp_ofReal
  have hcont : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (-s - 1) (Or.inr (by linarith [hu_pos]))))
  have hint : IntervalIntegrable (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = -(∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)) := by
    rw [hftc]; ring
  rw [hsub, norm_neg]
  have hbd : ∀ u ∈ Set.uIoc a b, ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_eq_rpow hu_pos]
    simp only [sub_re, neg_re, one_re]
    have hpow : u ^ (-s.re - 1) ≤ a ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith [hs])
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg s)
  calc ‖∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)‖
      ≤ (‖s‖ * a ^ (-s.re - 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = ‖s‖ * (b - a) * a ^ (-s.re - 1) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
  exact h.comp_injective Nat.succ_injective

lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_add_one_rpow (by norm_num)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < k + 1 := by linarith
    have hs1 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hs2 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1_pos
    have hlt : Real.sqrt k < Real.sqrt (k + 1) := Real.sqrt_lt_sqrt hk_pos.le (by linarith)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1_pos.le, one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : 1 / Real.sqrt k - 1 / Real.sqrt (k + 1) =
        1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : Real.sqrt (k + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
      have hsum_pos : 0 < Real.sqrt (k + 1) + Real.sqrt k := by positivity
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      nlinarith only [hsq]
    rw [hdiff]
    rw [show 2 * (1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k))) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      have : Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) := by gcongr
      rwa [Real.mul_self_sqrt hk1_pos.le] at this
    nlinarith only [hmul, hlt, hs1, hs2, hk1_pos]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]
        simp
      rw [hsplit]
      have htele : ∑ k ∈ Finset.Ico 1 (N + 2), 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsum_tele : ∀ M : ℕ, 1 ≤ M →
            ∑ k ∈ Finset.Ico 1 M, (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt M := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ih =>
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
            · simp
            · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; push_cast; ring
        simpa using hsum_tele (N + 2) (by omega)
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← htele]
        refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      have hnn : 0 ≤ 1 / Real.sqrt (N + 2) := by positivity
      simp only [Real.sqrt_one, div_one] at hle
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (Eventually.of_forall hpart)

/- ### 4. Abel continuation and bounds for `DirichletCharacter.LFunction χ` -/

def LAbel {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

lemma norm_LAbel_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  rw [norm_mul]
  have h1 := hB (n + 1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have h2 := norm_cpow_sub_le hpos hle hs
  have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h2
  have hc1 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by simp
  have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
  rw [hc1, hc2] at h2
  calc ‖charPartialSum χ (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
      ≤ B * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
    _ = B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma LAbel_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_LAbel_term_le χ hB hB0 hs n
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma LAbel_differentiableOn {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) :
    DifferentiableOn ℂ (LAbel χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; linarith
  have hsub : ball s0 r ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
    have h1 : s0.re - s.re ≤ |s.re - s0.re| := by linarith [neg_le_abs (s.re - s0.re)]
    simp only [Set.mem_ofPred_eq]; linarith
  have hdiff_on_ball : DifferentiableOn ℂ (LAbel χ) (ball s0 r) := by
    have hM : Summable (fun n : ℕ => (B * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).differentiableOn
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableOn
    · have hs_re : r < s.re := by
        rw [mem_ball_iff_norm] at hs
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
        linarith [neg_le_abs (s.re - s0.re)]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        rw [mem_ball_iff_norm] at hs
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hterm := norm_LAbel_term_le χ hB hB0 (lt_trans hr_pos hs_re) n
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
          ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ B * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  exact (hdiff_on_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

lemma LAbel_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 1 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumL : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod N)) s n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsumA := LAbel_summable χ hB hB0 (by linarith)
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
          charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp [charPartialSum, LSeries.term]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hterm : LSeries.term (fun n : ℕ => χ (n : ZMod N)) s (M + 1) =
          χ ((M + 1 : ℕ) : ZMod N) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [LSeries.term, div_eq_mul_inv, Complex.cpow_neg]
      have hps : charPartialSum χ (M + 1) = charPartialSum χ M + χ ((M + 1 : ℕ) : ZMod N) := by
        simp [charPartialSum, Finset.sum_range_succ]
      rw [hterm, hps]
      ring
  have htail : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun M : ℕ => B * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul B
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hpow
    rw [norm_mul, show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
        norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
    simp only [neg_re]
    gcongr
    exact hB M
  have ht1 := hsumA.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
        charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod N)) s - 0)) :=
    (hsumL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
  rw [sub_zero] at ht2
  exact tendsto_nhds_unique ht1 (by simpa only [hpart] using ht2)

lemma LAbel_eq_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have han1 : AnalyticOnNhd ℂ (LAbel χ) {z : ℂ | 0 < z.re} :=
    (LAbel_differentiableOn χ hB hB0).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  have hev : LAbel χ =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction χ := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact LAbel_eq_LFunction_of_one_lt_re χ hB hB0 hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected
    (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

lemma norm_LFunction_le_of_half_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {B : ℝ} (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * B * ‖s‖ := by
  rw [← LAbel_eq_LFunction χ hχ hB hB0 (by linarith)]
  unfold LAbel
  have hsum := LAbel_summable χ hB hB0 (by linarith)
  have hsum_bd : Summable (fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  calc ‖∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
            ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := norm_LAbel_term_le χ hB hB0 (by linarith) n
          _ ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hB0 (norm_nonneg s))
    _ = (B * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (B * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
    _ = 3 * B * ‖s‖ := by ring

/- ### 5. Explicit lower bounds at `s = 1` and on `ball 1 (1 / 60)` -/

private lemma re_natCast_inv (k : ℕ) : (((k : ℂ)⁻¹).re) = (k : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

lemma LFunction_one_re_ge_χm4 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm4 1).re := by
  rw [← LAbel_eq_LFunction χm4 χm4_ne_one norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm4 norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm4 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm4 (n + 1)).im = 0 := by
      rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm4_re]; norm_num
  linarith

lemma LFunction_one_re_ge_χm8 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm8 1).re := by
  rw [← LAbel_eq_LFunction χm8 χm8_ne_one norm_charPartialSum_χm8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm8 norm_charPartialSum_χm8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm8 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm8 (n + 1)).im = 0 := by
      rw [charPartialSum_χm8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm8_re]; norm_num
  linarith

lemma LFunction_one_re_ge_χ8 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ8 1).re := by
  rw [← LAbel_eq_LFunction χ8 χ8_ne_one norm_charPartialSum_χ8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χ8 norm_charPartialSum_χ8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  set f : ℕ → ℝ := fun n =>
    (charPartialSum χ8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) with hf_def
  have hre_term : ∀ n : ℕ,
      (charPartialSum χ8 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re = f n := by
    intro n
    have him : (charPartialSum χ8 (n + 1)).im = 0 := by
      rw [charPartialSum_χ8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, hf_def]
    dsimp only; rw [one_div, one_div]
  simp_rw [hre_term]
  have hsumR : Summable f := (Complex.reCLM.summable hsum).congr hre_term
  have hblock : ∀ k : ℕ,
      0 ≤ ∑ j ∈ Finset.range 8, f (8 * k + j) := by
    intro k
    have hval : ∑ j ∈ Finset.range 8, f (8 * k + j) =
        (1 / ((8 * k + 1 : ℕ) : ℝ) - 1 / ((8 * k + 3 : ℕ) : ℝ)) -
        (1 / ((8 * k + 5 : ℕ) : ℝ) - 1 / ((8 * k + 7 : ℕ) : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf_def]
      have hmod : ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ), (8 * k + j + 1) % 8 = (j + 1) % 8 := by
        intro j _; omega
      rw [charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re,
          charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re]
      have m0 : (8 * k + 0 + 1) % 8 = 1 := by omega
      have m1 : (8 * k + 1 + 1) % 8 = 2 := by omega
      have m2 : (8 * k + 2 + 1) % 8 = 3 := by omega
      have m3 : (8 * k + 3 + 1) % 8 = 4 := by omega
      have m4 : (8 * k + 4 + 1) % 8 = 5 := by omega
      have m5 : (8 * k + 5 + 1) % 8 = 6 := by omega
      have m6 : (8 * k + 6 + 1) % 8 = 7 := by omega
      have m7 : (8 * k + 7 + 1) % 8 = 0 := by omega
      rw [m0, m1, m2, m3, m4, m5, m6, m7]
      norm_num
      ring
    rw [hval]
    set m : ℝ := 8 * (k : ℝ)
    have hm : 0 ≤ m := by positivity
    push_cast
    rw [show (1 / (m + 1) - 1 / (m + 3)) - (1 / (m + 5) - 1 / (m + 7)) =
        2 / ((m + 1) * (m + 3)) - 2 / ((m + 5) * (m + 7)) by field_simp; ring]
    have h1 : 0 < (m + 1) * (m + 3) := by positivity
    have h2 : (m + 1) * (m + 3) ≤ (m + 5) * (m + 7) := by nlinarith
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) h1 h2
    linarith
  have hpart : ∀ M : ℕ, (3 / 5 : ℝ) ≤ ∑ n ∈ Finset.range (8 * (M + 1)), f n := by
    intro M
    induction M with
    | zero =>
      have h0 : ∑ n ∈ Finset.range 8, f n = 64 / 105 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf_def,
          charPartialSum_χ8_re]
        norm_num
      linarith
    | succ M ih =>
      have hsplit : ∑ n ∈ Finset.range (8 * (M + 2)), f n =
          (∑ n ∈ Finset.range (8 * (M + 1)), f n) + ∑ j ∈ Finset.range 8, f (8 * (M + 1) + j) := by
        rw [show 8 * (M + 2) = 8 * (M + 1) + 8 by omega, Finset.sum_range_add]
      rw [hsplit]
      linarith [hblock (M + 1)]
  have htend : Tendsto (fun M : ℕ => 8 * (M + 1)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)
  exact ge_of_tendsto (hsumR.hasSum.tendsto_sum_nat.comp htend) (Eventually.of_forall hpart)

lemma norm_LFunction_near_one_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2) (h1 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 120) :
    (1 / 10 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hderiv_bd : ∀ z ∈ closedBall (1 : ℂ) (1 / 4),
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 48 := by
    intro z hz
    have hbd_sph : ∀ w ∈ sphere z (1 / 4), ‖DirichletCharacter.LFunction χ w‖ ≤ 12 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      rw [mem_closedBall_iff_norm] at hz
      have hw_dist : ‖w - 1‖ ≤ 1 / 2 := by
        calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 4 := by linarith
          _ = 1 / 2 := by norm_num
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hw_norm : ‖w‖ ≤ 3 / 2 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 2 + 1 := by simp; linarith
          _ = 3 / 2 := by norm_num
      have hl := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hw_re
      nlinarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      hdiff.diffContOnCl hbd_sph
    linarith
  have hs_mem : s ∈ closedBall (1 : ℂ) (1 / 4) := by
    rw [mem_closedBall_iff_norm]; linarith [hs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff.differentiableAt) hderiv_bd (convex_closedBall (1 : ℂ) (1 / 4))
    (mem_closedBall_self (by norm_num)) hs_mem
  have h1_norm : (3 / 5 : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    h1.trans (Complex.re_le_norm _)
  have hsub := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev] at hsub
  linarith [hs, hmvt, h1_norm, hsub]

/- ### 6. Elementary continuation and bounds for `Z(s) = (s - 1) * ζ(s)` -/

def ZTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 2 : ℕ) : ℂ) ^ (-s) + ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

def ZFn (s : ℂ) : ℂ := s + ∑' n : ℕ, ZTerm n s

lemma norm_ZTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [ZTerm]
  · have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hint_cpow : ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s) =
        (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
      have hderiv : ∀ u ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hd1 : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) (u : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
        have hd2 := (hd1.comp_ofReal).div_const (1 - s)
        simpa [mul_div_cancel_left₀ _ h1s_ne, show (1 : ℂ) - s - 1 = -s by ring] using hd2
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [hftc, ← sub_div]
      simp
    have hZ_eq : ZTerm n s = (s - 1) *
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
      have hconst : ∫ _u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℂ) ^ (-s) =
          ((n + 2 : ℕ) : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const]
        have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_smul]
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
          hconst, hint_cpow, mul_sub]
      unfold ZTerm
      have hneg : s - 1 = -(1 - s) := by ring
      rw [hneg]
      field_simp [h1s_ne]
      ring
    rw [hZ_eq, norm_mul]
    have hbd : ∀ u ∈ Set.uIoc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        ‖((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu_pos : 0 < u := lt_trans ha hu.1
      rw [norm_sub_rev]
      have hcp := norm_cpow_sub_le hu_pos hu.2 hs
      have hdiff : ((n + 2 : ℕ) : ℝ) - u ≤ 1 := by push_cast at hu ⊢; linarith [hu.1]
      have hpow : u ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
      rw [hc2] at hcp
      calc ‖(u : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖s‖ * (((n + 2 : ℕ) : ℝ) - u) * u ^ (-s.re - 1) := hcp
        _ ≤ ‖s‖ * 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by gcongr
        _ = ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by push_cast; norm_num
    rw [hlen, mul_one] at hint_bd
    calc ‖s - 1‖ * ‖∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
            (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ‖s - 1‖ * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
      _ = ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma ZTerm_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => ZTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_ZTerm_le n hs
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma ZFn_one : ZFn 1 = 1 := by
  simp [ZFn, ZTerm]

lemma ZFn_differentiableOn : DifferentiableOn ℂ ZFn {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; dsimp only [r]; linarith
  have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' n : ℕ, ZTerm n s) (ball s0 r) := by
    have hM : Summable (fun n : ℕ =>
        ((‖s0 - 1‖ + r) * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · unfold ZTerm
      have h1 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact ((((differentiable_id.sub (differentiable_const 1)).mul h1).add h2).sub h3).differentiableOn
    · rw [mem_ball_iff_norm] at hs
      have hs_re : r < s.re := by
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [sub_re] using Complex.abs_re_le_norm (s - s0)
        dsimp only [r] at hs ⊢
        linarith [neg_le_abs (s.re - s0.re), hs]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hs1_norm : ‖s - 1‖ ≤ ‖s0 - 1‖ + r := by
        calc ‖s - 1‖ = ‖(s - s0) + (s0 - 1)‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0 - 1‖ := norm_add_le _ _
          _ ≤ r + ‖s0 - 1‖ := by linarith
          _ = ‖s0 - 1‖ + r := by ring
      have hterm := norm_ZTerm_le n (lt_trans hr_pos hs_re)
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ (‖s0 - 1‖ + r) * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  have h1 : DifferentiableAt ℂ (fun s => ∑' n : ℕ, ZTerm n s) s0 :=
    hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  exact (differentiableAt_id.add h1).differentiableWithinAt

lemma ZFn_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ZFn s = (s - 1) * riemannZeta s := by
  have hgt : ∀ z : ℂ, 1 < z.re → ZFn z = (z - 1) * riemannZeta z := by
    intro z hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have hsumZ : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ z) := by
      have h := (LSeriesSummable_one_iff (s := z)).mpr hz
      have h1 := h.comp_injective Nat.succ_injective
      refine h1.congr fun n => ?_
      simp [LSeries.term]
    have hpart : ∀ M : ℕ,
        z + ∑ n ∈ Finset.range M, ZTerm n z =
          (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
            ((M + 1 : ℕ) : ℂ) ^ (1 - z) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        rw [Finset.sum_range_succ (n := M + 1), mul_add]
        simp only [ZTerm, one_div, Complex.cpow_neg]
        ring
    have htail : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h0.congr fun M => ?_
      rw [show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
          norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
      simp only [sub_re, one_re, neg_sub]
    have ht1 : Tendsto (fun M : ℕ => z + ∑ n ∈ Finset.range M, ZTerm n z) atTop (𝓝 (ZFn z)) :=
      ((ZTerm_summable (by linarith)).hasSum.tendsto_sum_nat).const_add z
    have ht2 : Tendsto (fun M : ℕ =>
        (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
          ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop
        (𝓝 ((z - 1) * (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ z) + 0)) :=
      ((hsumZ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (z - 1)).add htail
    rw [add_zero] at ht2
    simp only [← hpart] at ht2
    simp only [Nat.cast_add, Nat.cast_one] at ht2
    exact tendsto_nhds_unique ht1 ht2
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hconn : IsPreconnected U := by
    have hseg : ∀ (x y : ℂ) (f : ℝ → ℂ), Continuous f → f 0 = x → f 1 = y →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ U) → JoinedIn U x y := by
      intro x y f hf h0 h1 hmem
      exact ⟨⟨⟨fun t : unitInterval => f t, hf.comp continuous_subtype_val⟩, h0, h1⟩,
        fun t => hmem t t.2⟩
    have hpath : ∀ z ∈ U, JoinedIn U z 2 := by
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U z (z + I) := by
          refine hseg z (z + I) (fun t : ℝ => z + (t : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero]
            exact hz.1
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero, one_im, him] at him'
            have ht0 : t = 0 := by linarith
            rw [ht0, ofReal_zero, zero_mul, add_zero] at heq
            exact hz.2 heq
        have h2 : JoinedIn U (z + I) (2 + I) := by
          refine hseg (z + I) (2 + I) (fun t : ℝ => (1 - t : ℝ) • (z + I) + t • (2 + I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_im, im_ofNat, one_im, him] at him'
            linarith
        have h3 : JoinedIn U (2 + I) 2 := by
          refine hseg (2 + I) 2 (fun t : ℝ => (2 : ℂ) + ((1 - t : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U z (2 + (z.im : ℂ) * I) := by
          refine hseg z (2 + (z.im : ℂ) * I)
            (fun t : ℝ => (1 - t : ℝ) • z + t • (2 + (z.im : ℂ) * I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, mul_zero, I_im, mul_one, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_re, I_im, mul_one, mul_zero, im_ofNat, zero_add, one_im] at him'
            have : z.im = 0 := by linarith
            exact him this
        have h2 : JoinedIn U (2 + (z.im : ℂ) * I) 2 := by
          refine hseg (2 + (z.im : ℂ) * I) 2
            (fun t : ℝ => (2 : ℂ) + (((1 - t) * z.im : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact h1.trans h2
    have hpc : IsPathConnected U := ⟨2, ⟨by simp, by norm_num⟩, fun z hz => (hpath z hz).symm⟩
    exact hpc.isConnected.isPreconnected
  have han1 : AnalyticOnNhd ℂ ZFn U :=
    (ZFn_differentiableOn.mono Set.sdiff_subset).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have hev : ZFn =ᶠ[𝓝 (2 : ℂ)] (fun z => (z - 1) * riemannZeta z) := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact hgt z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn ⟨by simp, by norm_num⟩ hev ⟨hs, hs1⟩

lemma norm_ZFn_sub_one_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s - 1‖ ≤ ‖s - 1‖ * (1 + 3 * ‖s‖) := by
  have heq : ZFn s - 1 = (s - 1) + ∑' n : ℕ, ZTerm n s := by unfold ZFn; ring
  rw [heq]
  have hsum := ZTerm_summable (by linarith : 0 < s.re)
  have hsum_bd : Summable (fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  have hts : ‖∑' n : ℕ, ZTerm n s‖ ≤ 3 * ‖s - 1‖ * ‖s‖ := by
    calc ‖∑' n : ℕ, ZTerm n s‖ ≤ ∑' n : ℕ, ‖ZTerm n s‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
          have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
          calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
                norm_ZTerm_le n (by linarith)
            _ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖s - 1‖ * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (‖s - 1‖ * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
      _ = 3 * ‖s - 1‖ * ‖s‖ := by ring
  calc ‖(s - 1) + ∑' n : ℕ, ZTerm n s‖ ≤ ‖s - 1‖ + ‖∑' n : ℕ, ZTerm n s‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ + 3 * ‖s - 1‖ * ‖s‖ := by linarith
    _ = ‖s - 1‖ * (1 + 3 * ‖s‖) := by ring

lemma norm_ZFn_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s‖ ≤ 4 * (‖s‖ + 1) ^ 2 := by
  have h1 := norm_ZFn_sub_one_le hs
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  have h3 : ‖ZFn s‖ ≤ 1 + ‖ZFn s - 1‖ := by
    calc ‖ZFn s‖ = ‖(1 : ℂ) + (ZFn s - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖ZFn s - 1‖ := norm_add_le _ _
      _ = 1 + ‖ZFn s - 1‖ := by simp
  nlinarith [norm_nonneg s, norm_nonneg (s - 1)]

lemma norm_ZFn_near_one_ge {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
  have hre : 1 / 2 ≤ s.re := by
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    simp only [sub_re, one_re] at h1
    linarith [neg_le_abs (s.re - 1)]
  have hsn : ‖s‖ ≤ 11 / 10 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 10 + 1 := by simp; linarith
      _ = 11 / 10 := by norm_num
  have hsub := norm_ZFn_sub_one_le hre
  have hlt : ‖ZFn s - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  have htri := norm_sub_norm_le (1 : ℂ) (ZFn s)
  rw [norm_one, norm_sub_rev] at htri
  linarith

end

end ZFRMod8


/- Part 2b: Borel-Caratheodory log-derivative bound for nonvanishing functions and
Landau's log-derivative real-part bound via Blaschke canonical decomposition. -/

namespace LandauBC

open Complex Real Filter Finset Topology Metric Set MeromorphicOn
open scoped ComplexConjugate

noncomputable section

/- ### 1. Borel-Caratheodory log-derivative bound for nonvanishing holomorphic functions -/

lemma borel_logDeriv_ball_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0)
    (hbd : ∀ z ∈ ball c R, ‖f z / f c‖ ≤ M) :
    ∀ z ∈ ball c (R / 4), ‖deriv f z / f z‖ ≤ 8 * Real.log M / R := by
  let g : ℂ → ℂ := fun w => f (c + w) / f c
  have hfc : f c ≠ 0 := hne c (mem_ball_self hR)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    have h1 : DifferentiableAt ℂ (fun z => c + z) w :=
      (differentiableAt_const c).add differentiableAt_id
    have h2 : DifferentiableAt ℂ f (c + w) := hf.differentiableAt (isOpen_ball.mem_nhds hcw)
    exact ((h2.comp w h1).div_const (f c)).differentiableWithinAt
  have hg_ne : ∀ w ∈ ball 0 R, g w ≠ 0 := fun w hw => by
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    exact div_ne_zero (hne (c + w) hcw) hfc
  have hg0 : g 0 = 1 := by simp [g, div_self hfc]
  have hlogderiv_diff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball 0 R) := by
    intro w hw
    have hgd : DifferentiableAt ℂ g w := hg_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have hgd' : DifferentiableAt ℂ (deriv g) w :=
      (hg_diff.analyticOnNhd isOpen_ball w hw).deriv.differentiableAt
    exact (hgd'.div hgd (hg_ne w hw)).differentiableWithinAt
  obtain ⟨L0, hL0⟩ := hlogderiv_diff.isExactOn_ball
  let L : ℂ → ℂ := fun w => L0 w - L0 0
  have hL_deriv : ∀ w ∈ ball 0 R, HasDerivAt L (deriv g w / g w) w := fun w hw =>
    (hL0 w hw).sub_const (L0 0)
  have hL0_zero : L 0 = 0 := by simp [L]
  have hL_diff : DifferentiableOn ℂ L (ball 0 R) := fun w hw =>
    (hL_deriv w hw).differentiableAt.differentiableWithinAt
  have hprod_deriv : ∀ w ∈ ball 0 R, HasDerivAt (fun z => g z * Complex.exp (-L z)) 0 w := by
    intro w hw
    have hgd : HasDerivAt g (deriv g w) w :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun z => Complex.exp (-L z))
        (Complex.exp (-L w) * (-(deriv g w / g w))) w :=
      ((hL_deriv w hw).neg).cexp
    have hmul := hgd.mul hexp
    have hzero : deriv g w * Complex.exp (-L w) +
        g w * (Complex.exp (-L w) * -(deriv g w / g w)) = 0 := by
      have hgne := hg_ne w hw
      field_simp [hgne]
      ring
    rwa [hzero] at hmul
  have hconst : ∀ w ∈ ball 0 R, g w * Complex.exp (-L w) = 1 := by
    intro w hw
    have hdiff_on : DifferentiableOn ℂ (fun z => g z * Complex.exp (-L z)) (ball 0 R) :=
      fun z hz => (hprod_deriv z hz).differentiableAt.differentiableWithinAt
    have hderiv_zero : ∀ z ∈ ball 0 R, deriv (fun z => g z * Complex.exp (-L z)) z = 0 :=
      fun z hz => (hprod_deriv z hz).deriv
    have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      hdiff_on hderiv_zero hw (mem_ball_self hR)
    simpa [hg0, hL0_zero] using heq
  have hL_re : ∀ w ∈ ball 0 R, (L w).re ≤ Real.log M := by
    intro w hw
    have hexp_eq : g w = Complex.exp (L w) := by
      have hc := hconst w hw
      calc g w = (g w * Complex.exp (-L w)) * Complex.exp (L w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = 1 * Complex.exp (L w) := by rw [hc]
        _ = Complex.exp (L w) := one_mul _
    have hnorm_eq : ‖g w‖ = Real.exp (L w).re := by rw [hexp_eq, Complex.norm_exp]
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    have hgw_le : ‖g w‖ ≤ M := hbd (c + w) hcw
    rw [hnorm_eq] at hgw_le
    exact (Real.le_log_iff_exp_le (by linarith)).mpr hgw_le
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hBC : ∀ w ∈ ball 0 R, ‖L w‖ ≤ 2 * Real.log M * ‖w‖ / (R - ‖w‖) := fun w hw =>
    Complex.borelCaratheodory_zero hlogM_pos hL_diff (fun z hz => hL_re z hz) hR hw hL0_zero
  intro z hz
  set w := z - c with hw_def
  have hw_ball : w ∈ ball 0 (R / 4) := by
    rw [mem_ball_zero_iff, hw_def]
    exact mem_ball_iff_norm.mp hz
  have hsub_cl : closedBall w (R / 4) ⊆ ball 0 R := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_ball_zero_iff] at hw_ball ⊢
    calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith
      _ < R := by linarith
  have hL_dc : DiffContOnCl ℂ L (ball w (R / 4)) := by
    have hcl : closure (ball w (R / 4)) ⊆ ball 0 R :=
      closure_ball_subset_closedBall.trans hsub_cl
    exact (hL_diff.mono hcl).diffContOnCl
  have hL_sph : ∀ u ∈ sphere w (R / 4), ‖L u‖ ≤ 2 * Real.log M := by
    intro u hu
    have hu_in : u ∈ ball 0 R := hsub_cl (sphere_subset_closedBall hu)
    rw [mem_sphere_iff_norm] at hu
    rw [mem_ball_zero_iff] at hw_ball
    have hu_norm : ‖u‖ ≤ R / 2 := by
      calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R / 4 + R / 4 := by linarith
        _ = R / 2 := by ring
    have h1 := hBC u hu_in
    have hden_pos : 0 < R - ‖u‖ := by linarith
    have h2 : 2 * Real.log M * ‖u‖ / (R - ‖u‖) ≤ 2 * Real.log M * (R / 2) / (R - R / 2) := by
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      have hdiff_nn : 0 ≤ (2 * Real.log M * R) * (R / 2 - ‖u‖) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h3 : 2 * Real.log M * (R / 2) / (R - R / 2) = 2 * Real.log M := by
      field_simp [hR.ne']; ring
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by linarith : (0 : ℝ) < R / 4) hL_dc hL_sph
  have hw_in : w ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hw_ball ⊢; linarith
  have hderiv_L : deriv L w = deriv g w / g w := (hL_deriv w hw_in).deriv
  have hderiv_g : deriv g w / g w = deriv f z / f z := by
    have hz_in : z ∈ ball c R := by rw [mem_ball_iff_norm] at hz ⊢; linarith
    have hcw : c + w = z := by dsimp only [w]; ring
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz_in)).hasDerivAt
    have hadd : HasDerivAt (fun u : ℂ => c + u) 1 w := (hasDerivAt_id w).const_add c
    have hcomp : HasDerivAt (fun u : ℂ => f (c + u)) (deriv f z * 1) w := by
      have hfd' : HasDerivAt f (deriv f z) (c + w) := by rwa [hcw]
      exact hfd'.comp w hadd
    have hgd : HasDerivAt g (deriv f z / f c) w := by
      simpa [g, mul_one] using hcomp.div_const (f c)
    rw [hgd.deriv]
    dsimp only [g]
    rw [hcw]
    field_simp [hfc, hne z hz_in]
  rw [hderiv_L, hderiv_g] at hcauchy
  have hrhs : 2 * Real.log M / (R / 4) = 8 * Real.log M / R := by field_simp [hR.ne']; ring
  linarith

/- ### 2. Landau's log-derivative real-part bound at center via Blaschke canonical decomposition -/

private lemma hasDerivAt_inv_canonicalFactor {R : ℝ} (hR : 0 < R) {u : ℂ}
    (hu0 : u ≠ 0) :
    HasDerivAt (fun z => (Complex.canonicalFactor R u z)⁻¹)
      ((Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 := by
  have heq : (fun z => (Complex.canonicalFactor R u z)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)) := by
    filter_upwards with z
    rw [Complex.canonicalFactor_apply, inv_div]
  have hden0 : (R : ℂ) ^ 2 - conj u * 0 ≠ 0 := by simp [hR.ne']
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z - u) 1 0 := (hasDerivAt_id 0).sub_const u
    simpa using h1.const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - conj u * z) (-conj u) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => conj u * z) (conj u) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (conj u)
    exact h1.const_sub ((R : ℂ) ^ 2)
  have hdiv := hnum.div hden hden0
  have hval : ((R : ℂ) * ((R : ℂ) ^ 2 - conj u * 0) - (R : ℂ) * (0 - u) * -conj u) /
      ((R : ℂ) ^ 2 - conj u * 0) ^ 2 =
      (Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2) := by
    rw [Complex.canonicalFactor_apply, inv_div]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR0, hu0]
    ring
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq heq

private lemma re_blaschke_logDeriv_zero (R : ℝ) (u : ℂ) :
    (-1 / u + conj u / (R : ℂ) ^ 2).re = (-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2) := by
  have h1 : (-1 / u).re = (-u.re) / ‖u‖ ^ 2 := by
    rw [neg_div, neg_re, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_div]
  have h2 : (conj u / (R : ℂ) ^ 2).re = u.re / R ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re]
  rw [add_re, h1, h2]
  ring

private lemma hasDerivAt_finset_prod_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (φ : ι → ℂ → ℂ) (d : ι → ℂ) (z : ℂ)
    (hφ : ∀ i ∈ s, HasDerivAt (φ i) (φ i z * d i) z) :
    HasDerivAt (fun w => ∏ i ∈ s, φ i w) ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s has ih =>
    have ha := hφ a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
    have hmul := ha.mul hs
    have heq : (fun w => ∏ i ∈ insert a s, φ i w) = (fun w => φ a w * ∏ i ∈ s, φ i w) := by
      ext w; exact Finset.prod_insert has
    rw [heq, Finset.prod_insert has, Finset.sum_insert has]
    have hring : φ a z * d a * (∏ i ∈ s, φ i z) + φ a z * ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) =
        φ a z * (∏ i ∈ s, φ i z) * (d a + ∑ i ∈ s, d i) := by ring
    rwa [hring] at hmul

lemma landau_logDeriv_re_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : f c ≠ 0)
    (hbd : ∀ z ∈ closedBall c R, ‖f z / f c‖ ≤ M)
    (hzeros_left : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re) :
    (-(deriv f c / f c).re ≤ 4 * Real.log M / R) ∧
    (∀ ρ ∈ ball c R, f ρ = 0 → ρ.im = c.im → ρ.re < c.re →
      -(deriv f c / f c).re ≤ -(1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2) + 4 * Real.log M / R) := by
  let h : ℂ → ℂ := fun w => f (c + w) / f c
  have hh_an : AnalyticOnNhd ℂ h (closedBall 0 R) := by
    intro w hw
    have hcw : c + w ∈ closedBall c R := by simpa [mem_closedBall_iff_norm] using hw
    exact ((hf (c + w) hcw).comp (analyticAt_const.add analyticAt_id)).div analyticAt_const hfc
  have hh0 : h 0 = 1 := by simp [h, div_self hfc]
  have hh_mer : MeromorphicOn h (closedBall 0 R) := hh_an.meromorphicOn
  have hh_ord_ne_top : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt h u ≠ ⊤ := by
    intro ⟨u, hu⟩ htop
    have hconn : IsPreconnected (closedBall (0 : ℂ) R) := (convex_closedBall (0 : ℂ) R).isPreconnected
    have hev_ne : h =ᶠ[𝓝[≠] u] 0 := (meromorphicOrderAt_eq_top_iff.mp htop)
    have hhu0 : h u = 0 := by
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) := (hh_an u hu).continuousAt.continuousWithinAt.tendsto
      have ht2 : Tendsto (0 : ℂ → ℂ) (𝓝[≠] u) (𝓝 (0 : ℂ)) := tendsto_const_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev_ne.symm)
    have hev0 : h =ᶠ[𝓝 u] 0 := by
      have hev' : ∀ᶠ x in 𝓝[≠] u, h x = 0 := hev_ne
      rw [eventually_nhdsWithin_iff] at hev'
      filter_upwards [hev'] with x hx
      by_cases hxu : x = u
      · subst hxu; exact hhu0
      · exact hx hxu
    have hzero_on := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hu hev0
    have h0_eq : h 0 = 0 := hzero_on (mem_closedBall_self hR.le)
    rw [hh0] at h0_eq
    exact one_ne_zero h0_eq
  obtain ⟨g, D⟩ := hh_mer.exists_canonicalDecomp hh_ord_ne_top
  -- g is analytic on closedBall 0 R
  have hdiv_g_nn : 0 ≤ divisor g (closedBall 0 R) := by
    intro x
    rw [D.divisor_eq_divisor hR]
    exact (hh_an.mono sphere_subset_closedBall).divisor_nonneg x
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) :=
    D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp hdiv_g_nn
  -- Finite set S of zeros of h in ball 0 R
  have hfin : (divisor h (ball 0 R)).support.Finite := hh_mer.divisor_ball_support_finite
  set S : Finset ℂ := hfin.toFinset with hS_def
  have hS_mem : ∀ u ∈ S, u ∈ ball 0 R ∧ 0 < divisor h (ball 0 R) u := by
    intro u hu
    have hsupp : u ∈ (divisor h (ball 0 R)).support := hfin.mem_toFinset.mp hu
    have hne0 : divisor h (ball 0 R) u ≠ 0 := Function.mem_support.mp hsupp
    have hu_ball : u ∈ ball 0 R := by
      by_contra hnot
      exact hne0 ((divisor h (ball 0 R)).apply_eq_zero_of_notMem hnot)
    have hnn : 0 ≤ divisor h (ball 0 R) u :=
      (hh_an.mono ball_subset_closedBall).divisor_nonneg u
    exact ⟨hu_ball, lt_of_le_of_ne hnn (Ne.symm hne0)⟩
  have h0_not_mem_S : (0 : ℂ) ∉ S := by
    intro hmem
    have hpos := (hS_mem 0 hmem).2
    have hord0 : meromorphicOrderAt h 0 = 0 := by
      rw [(hh_an 0 (mem_closedBall_self hR.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff]
      simp [hh0]
    have hdiv0 : divisor h (ball 0 R) 0 = 0 := by
      rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) (mem_ball_self hR), hord0]
      simp
    omega
  -- Express finite product cleanly
  let P : ℂ → ℂ := fun z => ∏ u ∈ S, (Complex.canonicalFactor R u z)⁻¹ ^ (divisor h (ball 0 R) u).toNat
  have hP_eq_finprod : ∀ z : ℂ,
      (∏ᶠ u, (Complex.canonicalFactor R u z) ^ (-divisor h (ball 0 R) u)) = P z := by
    intro z
    have hsub : (Function.mulSupport fun u =>
        (Complex.canonicalFactor R u z) ^ (-divisor h (ball 0 R) u)) ⊆ (S : Set ℂ) := by
      intro u hu
      by_contra huS
      have hzero : divisor h (ball 0 R) u = 0 := by
        by_contra hne
        exact huS (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
      simp [Function.mem_mulSupport, hzero] at hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    refine Finset.prod_congr rfl fun u hu => ?_
    have hpos := (hS_mem u hu).2
    have hnat : ((divisor h (ball 0 R) u).toNat : ℤ) = divisor h (ball 0 R) u :=
      Int.toNat_of_nonneg hpos.le
    conv_lhs => rw [← hnat, zpow_neg, zpow_natCast, ← inv_pow]
  have hP_an : ∀ z ∈ closedBall 0 R, z ∉ S → AnalyticAt ℂ P z := by
    intro z hz hzS
    have hprod_an : ∀ (T : Finset ℂ), (∀ u ∈ T, u ∈ ball 0 R ∧ z ≠ u) →
        AnalyticAt ℂ (fun w => ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using analyticAt_const
      | @insert a T haT ih =>
        intro hT
        have ha_info := hT a (Finset.mem_insert_self a T)
        have hcf_an : AnalyticAt ℂ (Complex.canonicalFactor R a) z :=
          Complex.analyticOnNhd_canonicalFactor R a z ha_info.2
        have hcf_ne : Complex.canonicalFactor R a z ≠ 0 :=
          Complex.canonicalFactor_ne_zero ha_info.1 hz ha_info.2
        have h1 : AnalyticAt ℂ (fun w => (Complex.canonicalFactor R a w)⁻¹ ^ (divisor h (ball 0 R) a).toNat) z :=
          (hcf_an.inv hcf_ne).pow _
        have h2 := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
        have heq : (fun w => ∏ u ∈ insert a T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) =
            (fun w => ((Complex.canonicalFactor R a w)⁻¹ ^ (divisor h (ball 0 R) a).toNat) *
              ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) := by
          ext w; exact Finset.prod_insert haT
        rw [heq]
        exact h1.mul h2
    exact hprod_an S fun u hu => ⟨(hS_mem u hu).1, fun heq => hzS (heq ▸ hu)⟩
  -- Pointwise equality h z = P z * g z for all z ∈ closedBall 0 R \ S
  have heq_pt : ∀ z ∈ closedBall 0 R, z ∉ S → h z = P z * g z := by
    intro z hz hzS
    have hEv : h =ᶠ[𝓝[≠] z] (fun w => P w * g w) := by
      have h1 : h =ᶠ[codiscreteWithin (closedBall 0 R)] (fun w => P w * g w) := by
        have hfp : (∏ᶠ u, (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) = P := by
          have hsub_fn : (Function.mulSupport fun u =>
              (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) ⊆ (S : Set ℂ) := by
            intro u hu
            by_contra huS
            have hzero : divisor h (ball 0 R) u = 0 := by
              by_contra hne
              exact huS (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
            simp [Function.mem_mulSupport, hzero] at hu
          ext w
          rw [finprod_eq_prod_of_mulSupport_subset _ hsub_fn, Finset.prod_apply]
          refine Finset.prod_congr rfl fun u hu => ?_
          have hpos := (hS_mem u hu).2
          have hnat : ((divisor h (ball 0 R) u).toNat : ℤ) = divisor h (ball 0 R) u :=
            Int.toNat_of_nonneg hpos.le
          conv_lhs => rw [← hnat, zpow_neg, zpow_natCast]
          simp only [Pi.inv_apply, Pi.pow_apply, ← inv_pow]
        filter_upwards [D.eventuallyEq] with w hw
        rw [Pi.smul_apply', smul_eq_mul, hfp] at hw
        exact hw
      refine MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        (U := closedBall 0 R) (hh_mer z hz)
        ((hP_an z hz hzS).meromorphicAt.mul (hg_an z hz).meromorphicAt) hz ?_ h1
      rw [← closure_ball 0 hR.ne']
      exact isOpen_ball.perfect_closure.2
    have ht1 : Tendsto h (𝓝[≠] z) (𝓝 (h z)) :=
      (hh_an z hz).continuousAt.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun w => P w * g w) (𝓝[≠] z) (𝓝 (P z * g z)) :=
      ((hP_an z hz hzS).continuousAt.mul (hg_an z hz).continuousAt).continuousWithinAt.tendsto
    exact tendsto_nhds_unique ht1 (ht2.congr' hEv.symm)
  -- On sphere 0 R: ‖g z‖ ≤ M
  have hg_sph : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
    intro z hz
    have hzS : z ∉ S := fun hm => by
      have h1 := (hS_mem z hm).1
      rw [mem_ball_zero_iff] at h1
      rw [mem_sphere_zero_iff_norm] at hz
      linarith
    have heq := heq_pt z (sphere_subset_closedBall hz) hzS
    have hP_norm : ‖P z‖ = 1 := by
      simp only [P, norm_prod, norm_pow, norm_inv]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one (hS_mem u hu).1 hz]
      simp
    have hhz : ‖h z‖ ≤ M := by
      have hcz : c + z ∈ closedBall c R := by
        simpa [mem_closedBall_iff_norm] using sphere_subset_closedBall hz
      exact hbd (c + z) hcz
    rw [heq, norm_mul, hP_norm, one_mul] at hhz
    exact hhz
  -- Max modulus principle: ‖g z‖ ≤ M on closedBall 0 R
  have hg_cl_le : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ M := by
    have hdc : DiffContOnCl ℂ g (ball 0 R) := by
      have hcl : closure (ball (0 : ℂ) R) ⊆ closedBall 0 R := closure_ball_subset_closedBall
      exact ((hg_an.differentiableOn).mono hcl).diffContOnCl
    have hfr : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖g z‖ ≤ M := fun z hz =>
      hg_sph z (frontier_ball_subset_sphere hz)
    intro z hz
    have hmem : z ∈ closure (ball (0 : ℂ) R) := by rwa [closure_ball 0 hR.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr hmem
  -- 1 ≤ ‖g 0‖
  have hg0_ge : 1 ≤ ‖g 0‖ := by
    have heq0 := heq_pt 0 (mem_closedBall_self hR.le) h0_not_mem_S
    rw [hh0] at heq0
    have hP0_le : ‖P 0‖ ≤ 1 := by
      simp only [P, norm_prod, norm_pow, norm_inv]
      refine Finset.prod_le_one (fun u _ => by positivity) fun u hu => ?_
      have hu_ball := (hS_mem u hu).1
      rw [mem_ball_zero_iff] at hu_ball
      have hval : ‖Complex.canonicalFactor R u 0‖⁻¹ = ‖u‖ / R := by
        rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul, norm_neg,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, inv_div]
        have hR0 : R ≠ 0 := hR.ne'
        field_simp [hR0]
      rw [hval]
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hu_ball.le)
    have h1 : (1 : ℝ) = ‖P 0‖ * ‖g 0‖ := by
      have := congrArg norm heq0
      simpa [norm_mul] using this
    nlinarith [norm_nonneg (g 0), norm_nonneg (P 0)]
  -- Bound ‖deriv g 0 / g 0‖ ≤ 4 * log M / R via Borel-Caratheodory on ball 0 R
  have hg_logDeriv_bd : ‖deriv g 0 / g 0‖ ≤ 4 * Real.log M / R := by
    have hg0_ne : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hR)
    have hratio : ∀ z ∈ ball (0 : ℂ) R, ‖g z / g 0‖ ≤ M := fun z hz => by
      rw [norm_div]
      calc ‖g z‖ / ‖g 0‖ ≤ ‖g z‖ / 1 := by
            exact div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hg0_ge
        _ = ‖g z‖ := div_one _
        _ ≤ M := hg_cl_le z (ball_subset_closedBall hz)
    -- Apply Borel-Caratheodory at radius R (for w ∈ sphere 0 (R/2), ‖L w‖ ≤ 2 log M -> ‖L' 0‖ ≤ 4 log M / R)
    let G : ℂ → ℂ := fun w => g w / g 0
    have hG_diff : DifferentiableOn ℂ G (ball 0 R) :=
      ((hg_an.mono ball_subset_closedBall).differentiableOn).div_const (g 0)
    have hG_ne : ∀ w ∈ ball 0 R, G w ≠ 0 := fun w hw => div_ne_zero (D.ne_zero w hw) hg0_ne
    have hG0 : G 0 = 1 := div_self hg0_ne
    have hld_diff : DifferentiableOn ℂ (fun w => deriv G w / G w) (ball 0 R) := fun w hw =>
      (((hG_diff.analyticOnNhd isOpen_ball w hw).deriv.differentiableAt).div
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)) (hG_ne w hw)).differentiableWithinAt
    obtain ⟨L0, hL0⟩ := hld_diff.isExactOn_ball
    let L : ℂ → ℂ := fun w => L0 w - L0 0
    have hL_deriv : ∀ w ∈ ball 0 R, HasDerivAt L (deriv G w / G w) w := fun w hw =>
      (hL0 w hw).sub_const (L0 0)
    have hL0_zero : L 0 = 0 := by simp [L]
    have hL_diff : DifferentiableOn ℂ L (ball 0 R) := fun w hw =>
      (hL_deriv w hw).differentiableAt.differentiableWithinAt
    have hprod_d : ∀ w ∈ ball 0 R, HasDerivAt (fun z => G z * Complex.exp (-L z)) 0 w := by
      intro w hw
      have hGd : HasDerivAt G (deriv G w) w :=
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hmul : HasDerivAt (fun z => G z * Complex.exp (-L z))
          (deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w))) w :=
        hGd.mul (((hL_deriv w hw).neg).cexp)
      have h0 : deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w)) = 0 := by
        have := hG_ne w hw; field_simp [this]; ring
      rwa [h0] at hmul
    have hL_re : ∀ w ∈ ball 0 R, (L w).re ≤ Real.log M := by
      intro w hw
      have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
        (fun z hz => (hprod_d z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hprod_d z hz).deriv) hw (mem_ball_self hR)
      simp only [hG0, hL0_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
      have hGeq : G w = Complex.exp (L w) := by
        calc G w = (G w * Complex.exp (-L w)) * Complex.exp (L w) := by
              rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
          _ = Complex.exp (L w) := by rw [hconst, one_mul]
      have hle : Real.exp (L w).re ≤ M := by rw [← Complex.norm_exp, ← hGeq]; exact hratio w hw
      exact (Real.le_log_iff_exp_le (by linarith)).mpr hle
    have hBC : ∀ w ∈ sphere (0 : ℂ) (R / 2), ‖L w‖ ≤ 2 * Real.log M := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hw_in : w ∈ ball 0 R := by rw [mem_ball_zero_iff]; linarith
      have h1 := Complex.borelCaratheodory_zero (Real.log_pos hM) hL_diff
        (fun z hz => hL_re z hz) hR hw_in hL0_zero
      rw [hw] at h1
      have h2 : 2 * Real.log M * (R / 2) / (R - R / 2) = 2 * Real.log M := by
        field_simp [hR.ne']; ring
      linarith
    have hL_dc : DiffContOnCl ℂ L (ball 0 (R / 2)) := by
      have hsub : closure (ball (0 : ℂ) (R / 2)) ⊆ ball 0 R :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
      exact (hL_diff.mono hsub).diffContOnCl
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by linarith : (0 : ℝ) < R / 2) hL_dc hBC
    have hd0 : deriv L 0 = deriv g 0 / g 0 := by
      rw [(hL_deriv 0 (mem_ball_self hR)).deriv, hG0, div_one]
      have hgd : HasDerivAt g (deriv g 0) 0 :=
        ((hg_an 0 (mem_closedBall_self hR.le)).differentiableAt).hasDerivAt
      exact (hgd.div_const (g 0)).deriv
    rw [hd0] at hcauchy
    have hrhs : 2 * Real.log M / (R / 2) = 4 * Real.log M / R := by field_simp [hR.ne']; ring
    linarith
  -- Differentiate h = P * g at 0
  have hlogDeriv_eq : deriv f c / f c =
      deriv g 0 / g 0 + ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by
    have hEv0 : h =ᶠ[𝓝 (0 : ℂ)] (fun w => P w * g w) := by
      have hopen_compl : IsOpen (ball (0 : ℂ) R \ (S : Set ℂ)) :=
        isOpen_ball.sdiff S.finite_toSet.isClosed
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R \ (S : Set ℂ) := ⟨mem_ball_self hR, h0_not_mem_S⟩
      filter_upwards [hopen_compl.mem_nhds h0_mem] with w hw
      exact heq_pt w (ball_subset_closedBall hw.1) hw.2
    have hP_deriv : HasDerivAt P
        (P 0 * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 := by
      refine hasDerivAt_finset_prod_logDeriv S
        (fun u z => (Complex.canonicalFactor R u z)⁻¹ ^ (divisor h (ball 0 R) u).toNat)
        (fun u => ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 ?_
      intro u hu
      have hu0 : u ≠ 0 := fun h0 => h0_not_mem_S (h0 ▸ hu)
      have hd1 := hasDerivAt_inv_canonicalFactor hR hu0
      have hpow := hd1.pow (divisor h (ball 0 R) u).toNat
      have hm_pos : 1 ≤ (divisor h (ball 0 R) u).toNat := by
        have := (hS_mem u hu).2; omega
      have hring : ((divisor h (ball 0 R) u).toNat : ℂ) *
          (Complex.canonicalFactor R u 0)⁻¹ ^ ((divisor h (ball 0 R) u).toNat - 1) *
          ((Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2)) =
          (Complex.canonicalFactor R u 0)⁻¹ ^ (divisor h (ball 0 R) u).toNat *
            (((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) := by
        cases hm : (divisor h (ball 0 R) u).toNat with
        | zero => omega
        | succ k => simp [pow_succ]; ring
      rwa [hring] at hpow
    have hg_deriv : HasDerivAt g (deriv g 0) 0 :=
      (hg_an 0 (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
    have hPg_deriv : HasDerivAt (fun w => P w * g w)
        ((P 0 * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
          P 0 * deriv g 0) 0 := hP_deriv.mul hg_deriv
    have hh_deriv_val : deriv h 0 =
        P 0 * (∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
          P 0 * deriv g 0 := by
      rw [hEv0.deriv_eq, hPg_deriv.deriv]
    have hPg0 : P 0 * g 0 = 1 := by rw [← heq_pt 0 (mem_closedBall_self hR.le) h0_not_mem_S, hh0]
    have hdh_eq : deriv h 0 = deriv f c / f c := by
      have hfd : HasDerivAt f (deriv f c) (c + 0) := by
        rw [add_zero]
        exact (hf c (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
      have hadd : HasDerivAt (fun w : ℂ => c + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add c
      have hcomp : HasDerivAt (fun w : ℂ => f (c + w)) (deriv f c) 0 := by
        simpa [Function.comp_def, mul_one] using hfd.comp 0 hadd
      exact (hcomp.div_const (f c)).deriv
    rw [← hdh_eq, hh_deriv_val]
    have hdiv : P 0 * deriv g 0 = deriv g 0 / g 0 := by
      have hP0_inv : P 0 = (g 0)⁻¹ := eq_inv_of_mul_eq_one_left hPg0
      rw [hP0_inv, div_eq_inv_mul]
    rw [hdiv]
    calc P 0 * (∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
            deriv g 0 / g 0
        = deriv g 0 / g 0 + (P 0 * g 0) * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by ring
      _ = deriv g 0 / g 0 + ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by
          rw [hPg0, one_mul]
  -- Take real parts: every term in S is nonneg!
  have hre_sum : (deriv f c / f c).re =
      (deriv g 0 / g 0).re +
        ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    rw [hlogDeriv_eq, add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_blaschke_logDeriv_zero R u]
  have hterm_nn : ∀ u ∈ S,
      0 ≤ ((divisor h (ball 0 R) u).toNat : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    intro u hu
    have hu_ball := (hS_mem u hu).1
    have hu_pos := (hS_mem u hu).2
    have hu0 : u ≠ 0 := fun h0 => h0_not_mem_S (h0 ▸ hu)
    have hhu_zero : h u = 0 := by
      have hord_pos : 0 < meromorphicOrderAt h u := by
        rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu_ball] at hu_pos
        have hnt := hh_ord_ne_top ⟨u, ball_subset_closedBall hu_ball⟩
        lift meromorphicOrderAt h u to ℤ using hnt with m
        simp at hu_pos ⊢; exact hu_pos
      have ht0 : Tendsto h (𝓝[≠] u) (𝓝 0) := tendsto_zero_of_meromorphicOrderAt_pos hord_pos
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) :=
        (hh_an u (ball_subset_closedBall hu_ball)).continuousAt.continuousWithinAt.tendsto
      exact tendsto_nhds_unique ht1 ht0
    have hf_zero : f (c + u) = 0 := by
      dsimp only [h] at hhu_zero
      exact (div_eq_zero_iff.mp hhu_zero).resolve_right hfc
    have hcu_ball : c + u ∈ ball c R := by simpa [mem_ball_iff_norm] using hu_ball
    have hre_le : u.re ≤ 0 := by
      have := hzeros_left (c + u) hcu_ball hf_zero
      simp only [add_re] at this; linarith
    have hunorm : ‖u‖ < R := mem_ball_zero_iff.mp hu_ball
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hinv_diff : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / R ^ 2 := by
      have hsq_le : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
      linarith [one_div_le_one_div_of_le hu_sq_pos hsq_le]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) hinv_diff)
  have hg_re_bd : -(deriv g 0 / g 0).re ≤ 4 * Real.log M / R := by
    have h1 : -(deriv g 0 / g 0).re ≤ ‖deriv g 0 / g 0‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) *
        ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := Finset.sum_nonneg hterm_nn
    linarith
  · intro ρ hρ hfρ hρ_im hρ_re
    set u0 : ℂ := ρ - c with hu0_def
    have hu0_ball : u0 ∈ ball 0 R := by
      rw [mem_ball_zero_iff, hu0_def]
      exact mem_ball_iff_norm.mp hρ
    have hhu0 : h u0 = 0 := by simp [h, hu0_def, hfρ]
    have hu0_mem : u0 ∈ S := by
      rw [hS_def, hfin.mem_toFinset, Function.mem_support,
          divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu0_ball]
      have ht0 : Tendsto h (𝓝[≠] u0) (𝓝 0) := by
        rw [← hhu0]
        exact (hh_an u0 (ball_subset_closedBall hu0_ball)).continuousAt.continuousWithinAt.tendsto
      have hpos_ord : 0 < meromorphicOrderAt h u0 :=
        (tendsto_zero_iff_meromorphicOrderAt_pos (hh_mer u0 (ball_subset_closedBall hu0_ball))).mp ht0
      have hnt := hh_ord_ne_top ⟨u0, ball_subset_closedBall hu0_ball⟩
      lift meromorphicOrderAt h u0 to ℤ using hnt with m
      simp at hpos_ord ⊢
      omega
    have hsingle : ((divisor h (ball 0 R) u0).toNat : ℝ) *
        ((-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2)) ≤
        ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) *
          ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) :=
      Finset.single_le_sum hterm_nn hu0_mem
    have hm1 : (1 : ℝ) ≤ ((divisor h (ball 0 R) u0).toNat : ℝ) := by
      have := (hS_mem u0 hu0_mem).2
      exact_mod_cast (by omega : 1 ≤ (divisor h (ball 0 R) u0).toNat)
    have hu0_re_eq : -u0.re = c.re - ρ.re := by simp [hu0_def]
    have hu0_im_eq : u0.im = 0 := by simp [hu0_def, hρ_im]
    have hu0_norm : ‖u0‖ = c.re - ρ.re := by
      rw [Complex.norm_def, Complex.normSq_apply, hu0_im_eq, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs, ← abs_neg, hu0_re_eq, abs_of_pos (by linarith)]
    have ha_pos : 0 < c.re - ρ.re := by linarith
    have ha_lt : c.re - ρ.re < R := by rw [← hu0_norm]; exact mem_ball_zero_iff.mp hu0_ball
    have hval0 : (-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2) = 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 := by
      rw [hu0_re_eq, hu0_norm]
      field_simp [ha_pos.ne', hR.ne']
    have hval0_nn : 0 ≤ 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 := by
      rw [← hval0]
      have := hterm_nn u0 hu0_mem
      have hpos : (0 : ℝ) < ((divisor h (ball 0 R) u0).toNat : ℝ) := by linarith
      exact nonneg_of_mul_nonneg_right this hpos
    have hge1 : 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 ≤
        ((divisor h (ball 0 R) u0).toNat : ℝ) * ((-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2)) := by
      rw [hval0]
      nlinarith
    linarith

end

end LandauBC



namespace ZFRMod8

open Complex Real Filter Finset Topology Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 7. Lower bounds on `|L(s, χ)|` and `|ζ(s)|` for `Re(s) > 1`, and `-ζ'/ζ(1+η) ≤ 1/η + 20` -/

lemma tsum_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    summable_nat_add_one_rpow hσ
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
    have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (u ^ (-σ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * u ^ (1 - σ - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have h2 := h1.div_const (1 - σ)
      have hne : (1 : ℝ) - σ ≠ 0 := by linarith
      simpa [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring] using h2
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      exact (Real.continuousAt_rpow_const u (-σ) (Or.inl hu_pos.ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hlow : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-σ) := by
      have hconst : ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-σ) =
          ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
      intro u hu
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hu.1) hu.2 (by linarith)
    rw [hftc] at hlow
    have heq : (((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) - (k : ℝ) ^ (1 - σ) / (1 - σ)) =
        ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne1 : (1 : ℝ) - σ ≠ 0 := by linarith
      have hne2 : σ - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow,
        le_add_iff_nonneg_right]
      exact div_nonneg zero_le_one (by linarith)
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]; simp
      rw [hsplit]
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) =
            (1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
          · simp
          · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; ring
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        calc ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) :=
              Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
          _ = (∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ))) / (σ - 1) := by
              rw [Finset.sum_div]
          _ = ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
              rw [htele (N + 2) (by omega)]
      have hnn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
      rw [Real.one_rpow] at hle
      have hdiv : (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

lemma norm_LFunction_inv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let g : ℕ → ℂ := fun n => χ (n : ZMod N) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)
  have hg_bd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n => by
    simp only [g, norm_mul]
    have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa using χ.norm_le_one (n : ZMod N)
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc ‖(χ (n : ZMod N) : ℂ)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsum2 : LSeriesSummable g s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hg_bd n) hs
  have hmul : DirichletCharacter.LFunction χ s * LSeries g s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hconv := DirichletCharacter.convolution_mul_moebius χ
    have hfun : ((fun n : ℕ => χ (n : ZMod N)) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) = g :=
      rfl
    rw [← LSeries_convolution' hsum1 hsum2, ← hfun]
    have h1 := congrFun (congrArg LSeries hconv) s
    rw [LSeries_delta] at h1
    exact h1
  have hnorm_mu : ‖LSeries g s‖ ≤ 2 / (s.re - 1) := by
    have hsum_r := summable_nat_add_one_rpow hs
    have hts : ‖LSeries g s‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      unfold LSeries
      rw [hsum2.tsum_eq_zero_add]
      simp only [LSeries.term_zero, zero_add]
      calc ‖∑' n : ℕ, LSeries.term g s (n + 1)‖
          ≤ ∑' n : ℕ, ‖LSeries.term g s (n + 1)‖ :=
            norm_tsum_le_tsum_norm (hsum2.comp_injective Nat.succ_injective).norm
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
            refine (hsum2.comp_injective Nat.succ_injective).norm.tsum_le_tsum (fun n => ?_) hsum_r
            simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div]
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            have hden : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ s.re := by
              rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by simp,
                  norm_ofReal_cpow_eq_rpow hpos]
            rw [hden, Real.rpow_neg hpos.le, ← one_div]
            exact div_le_div_of_nonneg_right (hg_bd (n + 1)) (Real.rpow_nonneg hpos.le _)
    have hle := tsum_rpow_neg_le_one_add_inv hs
    have h12 : 1 + 1 / (s.re - 1) ≤ 2 / (s.re - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hpos : 0 < s.re - 1 := by linarith
      have : 1 ≤ (s.re - 1)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
      linarith
    linarith
  have h1 : (1 : ℝ) = ‖DirichletCharacter.LFunction χ s‖ * ‖LSeries g s‖ := by
    have := congrArg norm hmul
    simpa [norm_mul] using this.symm
  have hpos : 0 < s.re - 1 := by linarith
  have hmul_le : (1 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) :=
    h1.le.trans (mul_le_mul_of_nonneg_left hnorm_mu (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [show ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) * (s.re - 1) =
                 2 * ‖DirichletCharacter.LFunction χ s‖ by field_simp [hpos.ne'],
             mul_le_mul_of_nonneg_right hmul_le hpos.le]

lemma norm_riemannZeta_ge {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ := by
  have h1 := norm_LFunction_inv_le (1 : DirichletCharacter ℂ 1) hs hs2
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

lemma neg_logDeriv_zeta_real_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) :
    (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re ≤ 1 / η + 20 := by
  set s : ℂ := ((1 + η : ℝ) : ℂ) with hs_def
  have hs_re : 1 < s.re := by simp [hs_def]; linarith
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hs_def] at this; linarith
  have hZ_diff : DifferentiableOn ℂ ZFn {z : ℂ | 0 < z.re} := ZFn_differentiableOn
  have hZ_deriv_bd : ‖deriv ZFn s‖ ≤ 10 := by
    have hsub : closedBall s (1 / 20) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - s).re| ≤ ‖z - s‖ := Complex.abs_re_le_norm _
      rw [hs_def] at hz
      simp only [sub_re, hs_def, ofReal_re, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    have hdc : DiffContOnCl ℂ (fun z => ZFn z - 1) (ball s (1 / 20)) := by
      have hcl : closure (ball s (1 / 20)) ⊆ {z : ℂ | 0 < z.re} :=
        closure_ball_subset_closedBall.trans hsub
      exact ((hZ_diff.mono hcl).sub (differentiableOn_const 1)).diffContOnCl
    have hsph : ∀ w ∈ sphere s (1 / 20), ‖ZFn w - 1‖ ≤ 1 / 2 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw1 : ‖w - 1‖ ≤ 1 / 10 := by
        have hs1_n : ‖s - 1‖ = η := by
          rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
          _ ≤ 1 / 20 + η := by linarith
          _ ≤ 1 / 10 := by linarith
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hwn : ‖w‖ ≤ 11 / 10 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 10 + 1 := by simp; linarith
          _ = 11 / 10 := by norm_num
      have hbd := norm_ZFn_sub_one_le hw_re
      nlinarith [norm_nonneg (w - 1), norm_nonneg w]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 20) hdc hsph
    have hdeq : deriv (fun z => ZFn z - 1) s = deriv ZFn s := by
      have h1 : HasDerivAt ZFn (deriv ZFn s) s :=
        (hZ_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < s.re by linarith))).hasDerivAt
      exact (h1.sub_const 1).deriv
    rw [hdeq] at hc
    linarith
  have hZ_lo : (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
    apply norm_ZFn_near_one_ge
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    linarith
  -- Relate deriv ZFn / ZFn = 1 / (s - 1) + deriv riemannZeta / riemannZeta
  have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
    have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
    have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hdZ, hZ_eq]
    field_simp [hs1_ne, hzeta_ne]
  have hld_eq : -(deriv riemannZeta s / riemannZeta s) = 1 / (s - 1) - deriv ZFn s / ZFn s := by
    linear_combination hrel
  have hre1 : (1 / (s - 1)).re = 1 / η := by
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : -(deriv ZFn s / ZFn s).re ≤ 20 := by
    have h1 : -(deriv ZFn s / ZFn s).re ≤ ‖deriv ZFn s / ZFn s‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_div] at h1
    have h2 : ‖deriv ZFn s‖ / ‖ZFn s‖ ≤ 10 / (1 / 2) :=
      div_le_div₀ (by norm_num) hZ_deriv_bd (by norm_num) hZ_lo
    linarith
  rw [hld_eq, sub_re, hre1]
  linarith

/- ### 8. Classical 3-4-1 trigonometric inequality for `L(s, χ)` and `ζ(s)` -/

private lemma trig_three_four_one (c θ : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    0 ≤ 3 + 4 * c * Real.cos θ + Real.cos (2 * θ) := by
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  rw [hcos2]
  rcases hc with rfl | rfl | rfl
  · nlinarith [sq_nonneg (Real.cos θ)]
  · nlinarith [sq_nonneg (1 + Real.cos θ)]
  · nlinarith [sq_nonneg (1 - Real.cos θ)]

lemma neg_logDeriv_LFunction_eq_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      ← neg_div, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

lemma neg_logDeriv_zeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s := by
  rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma three_four_one_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {η t : ℝ} (hη : 0 < η) :
    0 ≤ 3 * (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re +
        4 * (-(deriv (DirichletCharacter.LFunction χ) (⟨1 + η, t⟩ : ℂ) /
          DirichletCharacter.LFunction χ (⟨1 + η, t⟩ : ℂ))).re +
        (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re := by
  have hre1 : 1 < (((1 + η : ℝ) : ℂ)).re := by simp; linarith
  have hre2 : 1 < (⟨1 + η, t⟩ : ℂ).re := by simp; linarith
  have hre3 : 1 < (⟨1 + η, 2 * t⟩ : ℂ).re := by simp; linarith
  rw [neg_logDeriv_zeta_eq_LSeries hre1, neg_logDeriv_LFunction_eq_LSeries χ hre2,
      neg_logDeriv_zeta_eq_LSeries hre3]
  have hs1 : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hs2 : LSeriesSummable ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre2
  have hs3 : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre3
  have hr1 : Summable (fun n => (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) n).re) :=
    Complex.reCLM.summable hs3
  unfold LSeries
  rw [Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3,
      ← tsum_mul_left, ← tsum_mul_left,
      ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
      ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcpow_re : ∀ y : ℝ, (((n : ℂ) ^ (⟨1 + η, y⟩ : ℂ))⁻¹).re =
        (n : ℝ) ^ (-(1 + η)) * Real.cos (y * Real.log n) := by
      intro y
      rw [← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le, Complex.exp_re]
      simp only [mul_re, ofReal_re, ofReal_im, neg_re, neg_im, mul_im, zero_mul, sub_zero, add_zero]
      rw [Real.rpow_def_of_pos hn_pos, show Real.log n * -y = -(y * Real.log n) by ring,
          Real.cos_neg, mul_comm (Real.log n) (-(1 + η))]
    have hlam_re : ((Λ n : ℝ) : ℂ).re = Λ n := Complex.ofReal_re _
    have hlam_im : ((Λ n : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    have ht1 : (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-(1 + η)) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv]
      have harg : ((1 + η : ℝ) : ℂ) = (⟨1 + η, 0⟩ : ℂ) := rfl
      rw [harg]
      change (((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ (⟨1 + η, 0⟩ : ℂ))⁻¹).re = _
      rw [Complex.mul_re, hlam_re, hlam_im, zero_mul, sub_zero, hcpow_re 0, zero_mul, Real.cos_zero, mul_one]
    have ht3 : (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (2 * t * Real.log n) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv]
      change (((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ (⟨1 + η, 2 * t⟩ : ℂ))⁻¹).re = _
      rw [Complex.mul_re, hlam_re, hlam_im, zero_mul, sub_zero, hcpow_re (2 * t)]
      ring
    have ht2 : (LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) n).re =
        (χ (n : ZMod N)).re * Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (t * Real.log n) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv, Pi.mul_apply]
      change ((χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)) * ((n : ℂ) ^ (⟨1 + η, t⟩ : ℂ))⁻¹).re = _
      have him_mul : (χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)).im = 0 := by
        rw [Complex.mul_im, (hχ_real n).1, hlam_im]; ring
      have hre_mul : (χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)).re = (χ (n : ZMod N)).re * Λ n := by
        rw [Complex.mul_re, (hχ_real n).1, hlam_re, hlam_im]; ring
      rw [Complex.mul_re, hre_mul, him_mul, zero_mul, sub_zero, hcpow_re t]
      ring
    rw [ht1, ht2, ht3]
    have hfactor : 3 * (Λ n * (n : ℝ) ^ (-(1 + η))) +
        4 * ((χ (n : ZMod N)).re * Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (t * Real.log n)) +
        Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (2 * t * Real.log n) =
        (Λ n * (n : ℝ) ^ (-(1 + η))) *
          (3 + 4 * (χ (n : ZMod N)).re * Real.cos (t * Real.log n) +
            Real.cos (2 * (t * Real.log n))) := by
      rw [show 2 * (t * Real.log n) = 2 * t * Real.log n by ring]; ring
    rw [hfactor]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
      (trig_three_four_one _ _ (hχ_real n).2)

lemma three_four_one_zeta {η t : ℝ} (hη : 0 < η) :
    0 ≤ 3 * (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re +
        4 * (-(deriv riemannZeta (⟨1 + η, t⟩ : ℂ) / riemannZeta (⟨1 + η, t⟩ : ℂ))).re +
        (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re := by
  have h1 := three_four_one_LFunction (1 : DirichletCharacter ℂ 1)
    (fun n => by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      rw [MulChar.one_apply hu]; exact ⟨by simp, Or.inr (Or.inl (by simp))⟩) (t := t) hη
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

/- ### 9. Explicit zero-free region and `|L'/L|` bounds -/

private lemma log_hundred_ge : (4.6 : ℝ) ≤ Real.log 100 := by
  have h1 : Real.exp (4.6 : ℝ) ≤ 100 := by
    have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h46 : Real.exp (4.6 : ℝ) = Real.exp 1 ^ 4 * Real.exp (3 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    have h35 : Real.exp (3 / 5 : ℝ) ≤ 1.83 := by
      have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have he3 : Real.exp 3 ≤ 2.7182818286 ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he 3
      nlinarith [pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 2,
                 pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 3,
                 pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 4,
                 Real.exp_pos (3 / 5 : ℝ)]
    have he4 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    rw [h46]
    nlinarith [Real.exp_pos (3 / 5 : ℝ), pow_nonneg (Real.exp_pos 1).le 4]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h1

private lemma log_const_mul_le (t : ℝ) :
    Real.log (12 * (|t| + 2) * (400 * Real.log (|t| + 100))) ≤ 4 * Real.log (|t| + 100) ∧
    Real.log (4000 * (|t| + 2) ^ 2 * (400 * Real.log (|t| + 100))) ≤ 6.5 * Real.log (|t| + 100) := by
  set L := Real.log (|t| + 100) with hL_def
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hL_pos : 0 < L := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith [abs_nonneg t]
  have hlog_t2 : Real.log (|t| + 2) ≤ L := Real.log_le_log ht2_pos (by linarith)
  have hlog_L : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h4800 : Real.log 4800 ≤ 2 * L := by
    have h1 : (4800 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
    have h2 : Real.log 4800 ≤ Real.log ((100 : ℝ) ^ 2) := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  have h160 : Real.log 1600000 ≤ 3.5 * L := by
    have h2 : (1600000 : ℝ) ≤ (100 : ℝ) ^ (7 / 2 : ℝ) := by
      have : ((100 : ℝ) ^ (7 / 2 : ℝ)) = 100 ^ 3 * 10 := by
        rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [this]; norm_num
    have h3 : Real.log 1600000 ≤ Real.log ((100 : ℝ) ^ (7 / 2 : ℝ)) := Real.log_le_log (by norm_num) h2
    rw [Real.log_rpow (by norm_num)] at h3
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  constructor
  · rw [show 12 * (|t| + 2) * (400 * L) = 4800 * ((|t| + 2) * L) by ring,
        Real.log_mul (by norm_num) (mul_pos ht2_pos hL_pos).ne',
        Real.log_mul ht2_pos.ne' hL_pos.ne']
    linarith
  · rw [show 4000 * (|t| + 2) ^ 2 * (400 * L) = 1600000 * ((|t| + 2) ^ 2 * L) by ring,
        Real.log_mul (by norm_num) (mul_pos (sq_pos_of_pos ht2_pos) hL_pos).ne',
        Real.log_mul (sq_pos_of_pos ht2_pos).ne' hL_pos.ne', Real.log_pow]
    push_cast
    linarith

lemma ZFn_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) : ZFn z ≠ 0 := by
  by_cases hz1 : z = 1
  · subst hz1; rw [ZFn_one]; exact one_ne_zero
  · rw [ZFn_eq_mul_riemannZeta (by linarith) hz1]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hz)

lemma ZFn_logDeriv_re_at_2t {η t : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) (ht : 1 / 250 ≤ |t|) :
    (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re ≤
      65 + 8 * Real.log (4000 * (|t| + 2) ^ 2 / η) := by
  set c' : ℂ := ⟨1 + η, 2 * t⟩ with hc'_def
  have hc'_re : 1 < c'.re := by simp [hc'_def]; linarith
  have hc'_ne1 : c' ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc'_def] at this; linarith
  have hrel : -(deriv riemannZeta c' / riemannZeta c') =
      1 / (c' - 1) - deriv ZFn c' / ZFn c' := by
    have hEv : ZFn =ᶠ[𝓝 c'] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < c'.re by linarith, hc'_ne1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta c' + (c' - 1) * deriv riemannZeta c') c' :=
      ((hasDerivAt_id c').sub_const 1).mul (differentiableAt_riemannZeta hc'_ne1).hasDerivAt
    have hdZ : deriv ZFn c' = riemannZeta c' + (c' - 1) * deriv riemannZeta c' := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn c' = (c' - 1) * riemannZeta c' := ZFn_eq_mul_riemannZeta (by linarith) hc'_ne1
    have hze : riemannZeta c' ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hc'_re
    have hc1 : c' - 1 ≠ 0 := sub_ne_zero.mpr hc'_ne1
    rw [hdZ, hZ_eq]
    field_simp [hc1, hze]
    ring
  have hpole : (1 / (c' - 1)).re ≤ 65 := by
    have hre : (c' - 1).re = η := by simp [hc'_def]
    have him : (c' - 1).im = 2 * t := by simp [hc'_def]
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
    have hden : 4 * η * |t| ≤ η * η + 2 * t * (2 * t) := by
      have : 0 ≤ (η - 2 * |t|) ^ 2 := sq_nonneg _
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    have hden_pos : 0 < η * η + 2 * t * (2 * t) := by nlinarith [sq_nonneg t, hη]
    rw [div_le_iff₀ hden_pos]
    nlinarith [ht, hη, hden]
  have hZc'_norm : η / 250 ≤ ‖ZFn c'‖ := by
    rw [ZFn_eq_mul_riemannZeta (by linarith) hc'_ne1, norm_mul]
    have h1 : 1 / 125 ≤ ‖c' - 1‖ := by
      have h2 : |2 * t| ≤ ‖c' - 1‖ := by
        simpa [hc'_def] using Complex.abs_im_le_norm (c' - 1)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have h2 : η / 2 ≤ ‖riemannZeta c'‖ := by
      have := norm_riemannZeta_ge hc'_re (by simp [hc'_def]; linarith)
      simpa [hc'_def] using this
    nlinarith
  have hZc'_ne : ZFn c' ≠ 0 := norm_pos_iff.mp (by linarith [show 0 < η / 250 by positivity])
  have hZ_an : AnalyticOnNhd ℂ ZFn (closedBall c' (1 / 2)) := by
    have hsub : closedBall c' (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - c').re| ≤ ‖z - c'‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc'_def, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    exact (ZFn_differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono hsub
  have hM_gt : 1 < 4000 * (|t| + 2) ^ 2 / η := by
    rw [one_lt_div hη]
    nlinarith [abs_nonneg t]
  have hZ_bd : ∀ z ∈ closedBall c' (1 / 2), ‖ZFn z / ZFn c'‖ ≤ 4000 * (|t| + 2) ^ 2 / η := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have hz_re : 1 / 2 ≤ z.re := by
      have hre : |(z - c').re| ≤ ‖z - c'‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc'_def] at hre
      linarith [neg_le_abs (z.re - (1 + η))]
    have hc'_norm : ‖c'‖ ≤ 1 + η + 2 * |t| := by
      have h1 : ‖c'‖ ≤ |c'.re| + |c'.im| := Complex.norm_le_abs_re_add_abs_im c'
      simp only [hc'_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      rw [abs_of_pos (by linarith)] at h1
      exact h1
    have hz_norm : ‖z‖ ≤ 2 * |t| + 2 := by
      calc ‖z‖ = ‖(z - c') + c'‖ := by ring_nf
        _ ≤ ‖z - c'‖ + ‖c'‖ := norm_add_le _ _
        _ ≤ 1 / 2 + (1 + η + 2 * |t|) := by linarith
        _ ≤ 2 * |t| + 2 := by linarith
    have hZ_up : ‖ZFn z‖ ≤ 16 * (|t| + 2) ^ 2 := by
      have h1 := norm_ZFn_le hz_re
      have : ‖z‖ + 1 ≤ 2 * (|t| + 2) := by linarith
      nlinarith [norm_nonneg z, abs_nonneg t]
    rw [norm_div]
    calc ‖ZFn z‖ / ‖ZFn c'‖ ≤ (16 * (|t| + 2) ^ 2) / (η / 250) :=
          div_le_div₀ (by positivity) hZ_up (by positivity) hZc'_norm
      _ = 4000 * (|t| + 2) ^ 2 / η := by field_simp [hη.ne']; ring
  have hZ_zeros : ∀ z ∈ ball c' (1 / 2), ZFn z = 0 → z.re ≤ c'.re := by
    intro z _ hz0
    by_contra hgt
    push Not at hgt
    exact ZFn_ne_zero_of_one_le_re (by linarith) hz0
  have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
    hZ_an hZc'_ne hZ_bd hZ_zeros).1
  rw [hrel, sub_re]
  have h8 : 4 * Real.log (4000 * (|t| + 2) ^ 2 / η) / (1 / 2) =
      8 * Real.log (4000 * (|t| + 2) ^ 2 / η) := by ring
  linarith

lemma LFunction_zfr {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2)
    (h1_re : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {ρ : ℂ} (hρ_re : 1 - 1 / (3600 * Real.log (|ρ.im| + 100)) ≤ ρ.re) :
    DirichletCharacter.LFunction χ ρ ≠ 0 := by
  intro hzero
  have hβ_lt : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge hzero
  set t := ρ.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  by_cases ht_small : |t| < 1 / 250
  · have hdist : ‖ρ - 1‖ ≤ 1 / 120 := by
      have h1 : ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
      have hre_abs : |ρ.re - 1| = 1 - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have hre_le : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have h2 : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hge := norm_LFunction_near_one_ge χ hχ hB h1_re hdist
    rw [hzero, norm_zero] at hge
    linarith
  · push Not at ht_small
    set η : ℝ := 1 / (400 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 20 := by
      rw [hη_def, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    set c : ℂ := ⟨1 + η, t⟩ with hc_def
    have hc_re : 1 < c.re := by simp [hc_def]; linarith
    have hc_norm : η / 2 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
      have := norm_LFunction_inv_le χ hc_re (by simp [hc_def]; linarith)
      simpa [hc_def] using this
    have hfc : DirichletCharacter.LFunction χ c ≠ 0 :=
      norm_pos_iff.mp (by linarith [show 0 < η / 2 by positivity])
    have hM_gt : 1 < 12 * (|t| + 2) / η := by
      rw [one_lt_div hη_pos]; nlinarith [abs_nonneg t]
    have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall c (1 / 2)) :=
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
    have hf_bd : ∀ z ∈ closedBall c (1 / 2),
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ c‖ ≤ 12 * (|t| + 2) / η := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hz_re : 1 / 2 ≤ z.re := by
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def] at hre
        linarith [neg_le_abs (z.re - (1 + η))]
      have hc_n : ‖c‖ ≤ 1 + η + |t| := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1
        rw [abs_of_pos (by linarith)] at h1
        exact h1
      have hz_n : ‖z‖ ≤ |t| + 2 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 + η + |t|) := by linarith
          _ ≤ |t| + 2 := by linarith
      have hup : ‖DirichletCharacter.LFunction χ z‖ ≤ 6 * (|t| + 2) := by
        have h1 := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hz_re
        nlinarith
      rw [norm_div]
      calc ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ c‖
          ≤ (6 * (|t| + 2)) / (η / 2) := div_le_div₀ (by positivity) hup (by positivity) hc_norm
        _ = 12 * (|t| + 2) / η := by field_simp [hη_pos.ne']; ring
    have hf_zeros : ∀ z ∈ ball c (1 / 2), DirichletCharacter.LFunction χ z = 0 → z.re ≤ c.re := by
      intro z _ hz0
      by_contra hgt; push Not at hgt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith) hz0
    have hρ_in : ρ ∈ ball c (1 / 2) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖ρ - c‖ ≤ |(ρ - c).re| + |(ρ - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hre_abs : |ρ.re - (1 + η)| = 1 + η - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have h2 : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
      hf_an hfc hf_bd hf_zeros).2 ρ hρ_in hzero (by simp [hc_def, ht_def]) (by simp [hc_def]; linarith)
    simp only [hc_def] at hlandau
    have h341 := three_four_one_LFunction χ hχ_real (t := t) hη_pos
    have hzeta1 := neg_logDeriv_zeta_real_le hη_pos hη_le
    have hzeta2 := ZFn_logDeriv_re_at_2t hη_pos hη_le ht_small
    have hlogs := log_const_mul_le t
    have hdiv1 : 12 * (|t| + 2) / η = 12 * (|t| + 2) * (400 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    have hdiv2 : 4000 * (|t| + 2) ^ 2 / η = 4000 * (|t| + 2) ^ 2 * (400 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    rw [hdiv1] at hlandau
    rw [hdiv2] at hzeta2
    have hquad_le : (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2 ≤ 2 := by
      have h2 : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      linarith
    have h8 : 4 * Real.log (12 * (|t| + 2) * (400 * L)) / (1 / 2) =
        8 * Real.log (12 * (|t| + 2) * (400 * L)) := by ring
    have hinv_eta : 1 / η = 400 * L := by rw [hη_def, one_div_one_div]
    have hpos_den : 0 < 1 + η - ρ.re := by linarith
    have hη9_eq : η / 9 = 1 / (3600 * L) := by rw [hη_def]; field_simp [hL_pos.ne']; ring
    have hstrict : 4 / (1 + η - ρ.re) < 3.6 / η := by
      have hL1 := hlogs.1
      have hL2 := hlogs.2
      rw [h8] at hlandau
      simp only [Complex.neg_re] at h341 hzeta1 hzeta2
      have hcomb : 0 ≤ 3 * (1 / η + 20) + 4 * (-(1 / (1 + η - ρ.re)) + 2 + 8 * (4 * L)) +
          (65 + 8 * (6.5 * L)) := by linarith
      have h133 : (133 : ℝ) < 30 * L := by linarith
      have h36 : 3.6 / η = 3.6 * (1 / η) := by ring
      have h4d : 4 / (1 + η - ρ.re) = 4 * (1 / (1 + η - ρ.re)) := by ring
      linarith [hinv_eta, h36, h4d]
    have hcross_lt : 4 * η < 3.6 * (1 + η - ρ.re) := by
      have := (div_lt_div_iff₀ hpos_den hη_pos).mp hstrict
      linarith
    linarith

private lemma log_const_mul_800_le (t : ℝ) :
    Real.log (4000 * (|t| + 2) ^ 2 * (800 * Real.log (|t| + 100))) ≤ 6.5 * Real.log (|t| + 100) := by
  set L := Real.log (|t| + 100) with hL_def
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hL_pos : 0 < L := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith [abs_nonneg t]
  have hlog_t2 : Real.log (|t| + 2) ≤ L := Real.log_le_log ht2_pos (by linarith)
  have hlog_L : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h320 : Real.log 3200000 ≤ 3.5 * L := by
    have h2 : (3200000 : ℝ) ≤ (100 : ℝ) ^ (7 / 2 : ℝ) := by
      have : ((100 : ℝ) ^ (7 / 2 : ℝ)) = 100 ^ 3 * 10 := by
        rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [this]; norm_num
    have h3 : Real.log 3200000 ≤ Real.log ((100 : ℝ) ^ (7 / 2 : ℝ)) := Real.log_le_log (by norm_num) h2
    rw [Real.log_rpow (by norm_num)] at h3
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  rw [show 4000 * (|t| + 2) ^ 2 * (800 * L) = 3200000 * ((|t| + 2) ^ 2 * L) by ring,
      Real.log_mul (by norm_num) (mul_pos (sq_pos_of_pos ht2_pos) hL_pos).ne',
      Real.log_mul (sq_pos_of_pos ht2_pos).ne' hL_pos.ne', Real.log_pow]
  push_cast
  linarith

lemma ZFn_zfr {ρ : ℂ} (hρ_re : 1 - 1 / (7200 * Real.log (|ρ.im| + 100)) ≤ ρ.re) :
    ZFn ρ ≠ 0 := by
  intro hzero
  have hβ_lt : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact ZFn_ne_zero_of_one_le_re hge hzero
  set t := ρ.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  by_cases ht_small : |t| < 1 / 250
  · have hdist : ‖ρ - 1‖ ≤ 1 / 10 := by
      have h1 : ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
      have hre_abs : |ρ.re - 1| = 1 - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have hre_le : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have h2 : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hge := norm_ZFn_near_one_ge hdist
    rw [hzero, norm_zero] at hge
    linarith
  · push Not at ht_small
    set η : ℝ := 1 / (800 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 20 := by
      rw [hη_def, one_div_le_one_div (by positivity) (by norm_num)]; linarith
    set c : ℂ := ⟨1 + η, t⟩ with hc_def
    have hc_re : 1 < c.re := by simp [hc_def]; linarith
    have hc_ne1 : c ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc_def] at this; linarith
    have hZc_norm : η / 500 ≤ ‖ZFn c‖ := by
      rw [ZFn_eq_mul_riemannZeta (by linarith) hc_ne1, norm_mul]
      have h1 : 1 / 250 ≤ ‖c - 1‖ := by
        have h2 : |t| ≤ ‖c - 1‖ := by simpa [hc_def] using Complex.abs_im_le_norm (c - 1)
        linarith
      have h2 : η / 2 ≤ ‖riemannZeta c‖ := by
        have := norm_riemannZeta_ge hc_re (by simp [hc_def]; linarith)
        simpa [hc_def] using this
      nlinarith
    have hZc_ne : ZFn c ≠ 0 := norm_pos_iff.mp (by linarith [show 0 < η / 500 by positivity])
    have hZ_an : AnalyticOnNhd ℂ ZFn (closedBall c (1 / 2)) := by
      have hsub : closedBall c (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def, Set.mem_ofPred_eq] at hre ⊢
        linarith [neg_le_abs (z.re - (1 + η))]
      exact (ZFn_differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono hsub
    have hM_gt : 1 < 4000 * (|t| + 2) ^ 2 / η := by
      rw [one_lt_div hη_pos]; nlinarith [abs_nonneg t]
    have hZ_bd : ∀ z ∈ closedBall c (1 / 2), ‖ZFn z / ZFn c‖ ≤ 4000 * (|t| + 2) ^ 2 / η := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hz_re : 1 / 2 ≤ z.re := by
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def] at hre
        linarith [neg_le_abs (z.re - (1 + η))]
      have hc_n : ‖c‖ ≤ 1 + η + |t| := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; exact h1
      have hz_n : ‖z‖ ≤ |t| + 1.6 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 + η + |t|) := by linarith
          _ ≤ |t| + 1.6 := by linarith
      have hZ_up : ‖ZFn z‖ ≤ 8 * (|t| + 2) ^ 2 := by
        have h1 := norm_ZFn_le hz_re
        have : ‖z‖ + 1 ≤ |t| + 2.6 := by linarith
        have : (|t| + 2.6) ^ 2 ≤ 2 * (|t| + 2) ^ 2 := by nlinarith [abs_nonneg t]
        nlinarith [norm_nonneg z]
      rw [norm_div]
      calc ‖ZFn z‖ / ‖ZFn c‖ ≤ (8 * (|t| + 2) ^ 2) / (η / 500) :=
            div_le_div₀ (by positivity) hZ_up (by positivity) hZc_norm
        _ = 4000 * (|t| + 2) ^ 2 / η := by field_simp [hη_pos.ne']; ring
    have hZ_zeros : ∀ z ∈ ball c (1 / 2), ZFn z = 0 → z.re ≤ c.re := by
      intro z _ hz0; by_contra hgt; push Not at hgt; exact ZFn_ne_zero_of_one_le_re (by linarith) hz0
    have hρ_in : ρ ∈ ball c (1 / 2) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖ρ - c‖ ≤ |(ρ - c).re| + |(ρ - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hre_abs : |ρ.re - (1 + η)| = 1 + η - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have h2 : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
      hZ_an hZc_ne hZ_bd hZ_zeros).2 ρ hρ_in hzero (by simp [hc_def, ht_def]) (by simp [hc_def]; linarith)
    simp only [hc_def] at hlandau
    have hrel_c : -(deriv riemannZeta c / riemannZeta c) = 1 / (c - 1) - deriv ZFn c / ZFn c := by
      have hEv : ZFn =ᶠ[𝓝 c] (fun z => (z - 1) * riemannZeta z) := by
        have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
          (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < c.re by linarith, hc_ne1⟩] with z hz
        exact ZFn_eq_mul_riemannZeta hz.1 hz.2
      have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
          (1 * riemannZeta c + (c - 1) * deriv riemannZeta c) c :=
        ((hasDerivAt_id c).sub_const 1).mul (differentiableAt_riemannZeta hc_ne1).hasDerivAt
      have hdZ : deriv ZFn c = riemannZeta c + (c - 1) * deriv riemannZeta c := by
        rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
      have hZ_eq : ZFn c = (c - 1) * riemannZeta c := ZFn_eq_mul_riemannZeta (by linarith) hc_ne1
      have hze : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hc_re
      have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne1
      rw [hdZ, hZ_eq]; field_simp [hc1, hze]; ring
    have hpole_c : (1 / (c - 1)).re ≤ 20 := by
      have hre : (c - 1).re = η := by simp [hc_def]
      have him : (c - 1).im = t := by simp [hc_def]
      rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
      have hden_pos : 0 < η * η + t * t := by nlinarith [sq_nonneg t, hη_pos]
      have ht_sq : (1 / 250 : ℝ) ^ 2 ≤ t * t := by have := sq_abs t; nlinarith [ht_small]
      have hη_bd : η ≤ 1 / (800 * 4.6) := by
        rw [hη_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [div_le_iff₀ hden_pos]
      nlinarith [ht_sq, hη_bd, sq_nonneg η]
    have h341 := three_four_one_zeta (t := t) hη_pos
    have hzeta1 := neg_logDeriv_zeta_real_le hη_pos hη_le
    have hzeta2 := ZFn_logDeriv_re_at_2t hη_pos hη_le ht_small
    have hlog_bd := log_const_mul_800_le t
    have hdiv_eq : 4000 * (|t| + 2) ^ 2 / η = 4000 * (|t| + 2) ^ 2 * (800 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    rw [hdiv_eq] at hlandau hzeta2
    have hquad_le : (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2 ≤ 2 := by
      have h2 : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      linarith
    have h8 : 4 * Real.log (4000 * (|t| + 2) ^ 2 * (800 * L)) / (1 / 2) =
        8 * Real.log (4000 * (|t| + 2) ^ 2 * (800 * L)) := by ring
    rw [h8] at hlandau
    have hmid : (-(deriv riemannZeta (⟨1 + η, t⟩ : ℂ) / riemannZeta (⟨1 + η, t⟩ : ℂ))).re ≤
        20 - 1 / (1 + η - ρ.re) + 2 + 8 * (6.5 * L) := by
      have hre_rel : (-(deriv riemannZeta c / riemannZeta c)).re =
          (1 / (c - 1)).re - (deriv ZFn c / ZFn c).re := by rw [hrel_c, sub_re]
      change (-(deriv riemannZeta c / riemannZeta c)).re ≤ _
      rw [hre_rel]
      linarith
    have hinv_eta : 1 / η = 800 * L := by rw [hη_def, one_div_one_div]
    have hstrict : 4 / (1 + η - ρ.re) < 3.6 / η := by
      have hcomb : 0 ≤ 3 * (1 / η + 20) + 4 * (20 - 1 / (1 + η - ρ.re) + 2 + 8 * (6.5 * L)) +
          (65 + 8 * (6.5 * L)) := by linarith
      have h213 : (213 : ℝ) < 50 * L := by linarith
      have h36 : 3.6 / η = 3.6 * (1 / η) := by ring
      have h4d : 4 / (1 + η - ρ.re) = 4 * (1 / (1 + η - ρ.re)) := by ring
      linarith [hinv_eta, h36, h4d]
    have hpos_den : 0 < 1 + η - ρ.re := by linarith
    have hcross_lt : 4 * η < 3.6 * (1 + η - ρ.re) := by
      have := (div_lt_div_iff₀ hpos_den hη_pos).mp hstrict
      linarith
    have hη9_eq : η / 9 = 1 / (7200 * L) := by rw [hη_def]; field_simp [hL_pos.ne']; ring
    linarith

/- ### 10. Explicit `|L'/L|` and `|Z'/Z|` bounds on `1 - 1 / (240000 * log(|t| + 100)) ≤ σ ≤ 2` -/

lemma norm_neg_logDeriv_zeta_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 40 := by
  rw [← norm_neg, neg_logDeriv_zeta_eq_LSeries hs]
  have hsum_s : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hσ_gt : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum_r : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_gt
  have hle_real : ‖LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s‖ ≤
      (LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)).re := by
    unfold LSeries
    rw [Complex.re_tsum hsum_r]
    calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) n).re := by
          refine hsum_s.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum_r)
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · simp only [LSeries.term, if_neg hn, norm_div]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hnum : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, norm_ofReal_cpow_eq_rpow hn_pos]
            have hr_eq : (((Λ n : ℝ) : ℂ) / (n : ℂ) ^ ((s.re : ℝ) : ℂ)).re =
                Λ n / (n : ℝ) ^ s.re := by
              change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re = _
              rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
            rw [hnum, hden, hr_eq]
  rw [← neg_logDeriv_zeta_eq_LSeries hσ_gt] at hle_real
  by_cases hsmall : s.re - 1 ≤ 1 / 20
  · have h1 := neg_logDeriv_zeta_real_le (η := s.re - 1) (by linarith) hsmall
    rw [show 1 + (s.re - 1) = s.re by ring] at h1
    linarith
  · push Not at hsmall
    have hmono : (-(deriv riemannZeta ((s.re : ℝ) : ℂ) / riemannZeta ((s.re : ℝ) : ℂ))).re ≤
        (-(deriv riemannZeta (((1 + 1 / 20 : ℝ) : ℂ)) / riemannZeta (((1 + 1 / 20 : ℝ) : ℂ)))).re := by
      have hgt2 : 1 < (((1 + 1 / 20 : ℝ) : ℂ)).re := by norm_num
      rw [neg_logDeriv_zeta_eq_LSeries hσ_gt, neg_logDeriv_zeta_eq_LSeries hgt2]
      unfold LSeries
      have hsum2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hgt2
      rw [Complex.re_tsum hsum_r, Complex.re_tsum hsum2]
      refine (Complex.reCLM.summable hsum_r).tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum2)
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, if_neg hn]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hre : ∀ σ : ℝ, (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ (σ : ℂ)).re = Λ n / (n : ℝ) ^ σ := fun σ => by
          rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
        change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re ≤
          (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((1 + 1 / 20 : ℝ) : ℂ)).re
        rw [hre, hre]
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le h1n (by linarith))
    have h40 := neg_logDeriv_zeta_real_le (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
    have hpos : 0 ≤ 1 / (s.re - 1) := by positivity
    linarith

lemma norm_neg_logDeriv_LFunction_le_of_one_lt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      1 / (s.re - 1) + 40 := by
  rw [← norm_neg, neg_logDeriv_LFunction_eq_LSeries χ hs]
  have hsum_s : LSeriesSummable ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hσ_gt : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum_r : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_gt
  have hle : ‖LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s‖ ≤
      ‖LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)‖ := by
    refine (?_ : ‖LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s‖ ≤
        (LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)).re).trans (Complex.re_le_norm _)
    unfold LSeries
    rw [Complex.re_tsum hsum_r]
    calc ‖∑' n : ℕ, LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s n‖ :=
          norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) n).re := by
          refine hsum_s.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum_r)
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · simp only [LSeries.term, if_neg hn, norm_div, Pi.mul_apply, norm_mul]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa [hn] using χ.norm_le_one (n : ZMod N)
            have hnum : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, norm_ofReal_cpow_eq_rpow hn_pos]
            have hr_eq : (((Λ n : ℝ) : ℂ) / (n : ℂ) ^ ((s.re : ℝ) : ℂ)).re =
                Λ n / (n : ℝ) ^ s.re := by
              change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re = _
              rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
            rw [hnum, hden, hr_eq]
            exact div_le_div_of_nonneg_right
              (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) (Real.rpow_nonneg hn_pos.le _)
  rw [← neg_logDeriv_zeta_eq_LSeries hσ_gt, norm_neg] at hle
  have hbd := norm_neg_logDeriv_zeta_le_of_one_lt hσ_gt
  simpa using hle.trans hbd

private lemma log_shift_one_le (t : ℝ) :
    Real.log (|t| + 101) ≤ 1.1 * Real.log (|t| + 100) := by
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ Real.log (|t| + 100) := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hle : |t| + 101 ≤ (|t| + 100) * 1.01 := by linarith
  have h1 : Real.log (|t| + 101) ≤ Real.log ((|t| + 100) * 1.01) :=
    Real.log_le_log (by linarith) hle
  rw [Real.log_mul (by linarith) (by norm_num)] at h1
  have h2 : Real.log (1.01 : ℝ) ≤ 0.01 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01)]
  linarith

lemma LFunction_logDeriv_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2)
    (h1_re : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {s : ℂ} (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 := by
  set t := s.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  have hne : DirichletCharacter.LFunction χ s ≠ 0 := by
    apply LFunction_zfr χ hχ hB h1_re hχ_real
    have h1 : 1 / (240000 * L) ≤ 1 / (3600 * L) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  set δ : ℝ := 1 / (60000 * L) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  by_cases hright : 1 + 2 * δ ≤ s.re
  · have hbd := norm_neg_logDeriv_LFunction_le_of_one_lt χ (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 / (2 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2δ : 1 / (2 * δ) = 30000 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
    nlinarith
  · push Not at hright
    set c : ℂ := ⟨1 + δ, t⟩ with hc_def
    set R : ℝ := 6 * δ with hR_def
    have hR_pos : 0 < R := by positivity
    have hR_lt1 : R < 1 / 2 := by
      rw [hR_def, hδ_def]
      have : 6 * (1 / (60000 * L)) = 1 / (10000 * L) := by field_simp [hL_pos.ne']; ring
      rw [this, div_lt_iff₀ (by positivity)]
      linarith
    have hball_ne : ∀ z ∈ ball c R, DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have him : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
      simp only [sub_re, sub_im, hc_def] at hre him
      have hz_re : 1 - 5 * δ < z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hz_im : |z.im| ≤ |t| + 1 := by
        have : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        linarith
      have hLz : Real.log (|z.im| + 100) ≤ 1.1 * L := by
        exact (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)).trans (log_shift_one_le t)
      have h5δ : 5 * δ = 1 / (12000 * L) := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have hcmp : 1 / (12000 * L) ≤ 1 / (3600 * Real.log (|z.im| + 100)) := by
        have hLz_pos : 0 < Real.log (|z.im| + 100) := by
          linarith [log_hundred_ge.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 100)
            (show (100 : ℝ) ≤ |z.im| + 100 by linarith [abs_nonneg z.im]))]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact LFunction_zfr χ hχ hB h1_re hχ_real (by linarith)
    set M : ℝ := (|t| + 100) ^ 5 with hM_def
    have hM_gt : 1 < M := by
      have : (1 : ℝ) < |t| + 100 := by linarith [abs_nonneg t]
      exact one_lt_pow₀ this (by decide)
    have hball_bd : ∀ z ∈ ball c R,
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ c‖ ≤ M := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def] at hre
      have hz_re : 1 / 2 ≤ z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hc_n : ‖c‖ ≤ |t| + 2 := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; linarith
      have hz_n : ‖z‖ ≤ |t| + 3 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ R + (|t| + 2) := by linarith
          _ ≤ |t| + 3 := by linarith
      have hup : ‖DirichletCharacter.LFunction χ z‖ ≤ 6 * (|t| + 3) := by
        have h1 := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hz_re
        nlinarith
      have hlo : δ / 2 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
        have h1 := norm_LFunction_inv_le χ (s := c) (by simp [hc_def]; linarith) (by simp [hc_def]; linarith)
        simpa [hc_def] using h1
      rw [norm_div]
      calc ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ c‖
          ≤ (6 * (|t| + 3)) / (δ / 2) := div_le_div₀ (by positivity) hup (by positivity) hlo
        _ = 720000 * (|t| + 3) * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
        _ ≤ (|t| + 100) ^ 3 * (|t| + 100) * (|t| + 100) := by
            have h1 : (720000 : ℝ) ≤ (|t| + 100) ^ 3 := by
              have : (100 : ℝ) ^ 3 ≤ (|t| + 100) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg t]) 3
              linarith [show (720000 : ℝ) ≤ 100 ^ 3 by norm_num]
            have h2 : |t| + 3 ≤ |t| + 100 := by linarith
            have h3 : L ≤ |t| + 100 := by linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 100 by linarith [abs_nonneg t])]
            have hnn1 : 0 ≤ |t| + 3 := by linarith [abs_nonneg t]
            have hnn2 : 0 ≤ (|t| + 100) ^ 3 := by positivity
            exact mul_le_mul (mul_le_mul h1 h2 hnn1 hnn2) h3 hL_pos.le (by positivity)
        _ = M := by rw [hM_def]; ring
    have hs_in : s ∈ ball c (R / 4) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hδ4 : 1 / (240000 * L) = δ / 4 := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have habs : |s.re - (1 + δ)| ≤ 5 / 4 * δ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbc := LandauBC.borel_logDeriv_ball_bound hR_pos hM_gt
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hball_ne hball_bd s hs_in
    have hlogM : Real.log M = 5 * L := by rw [hM_def, Real.log_pow]; push_cast; rfl
    rw [hlogM, hR_def, hδ_def] at hbc
    have hval : 8 * (5 * L) / (6 * (1 / (60000 * L))) = 400000 * L ^ 2 := by
      field_simp [hL_pos.ne']; ring
    rw [hval] at hbc
    nlinarith

lemma ZFn_logDeriv_bound {s : ℂ}
    (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ZFn s ≠ 0 ∧ ‖deriv ZFn s / ZFn s‖ ≤ 10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 := by
  set t := s.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  have hne : ZFn s ≠ 0 := by
    apply ZFn_zfr
    have h1 : 1 / (240000 * L) ≤ 1 / (7200 * L) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  set δ : ℝ := 1 / (60000 * L) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  by_cases hright : 1 + 2 * δ ≤ s.re
  · have hs_re : 1 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hs_re
    have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
      have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
        have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
          (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
        exact ZFn_eq_mul_riemannZeta hz.1 hz.2
      have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
          (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
        ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
      have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
        rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
      have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
      have hze : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
      have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      rw [hdZ, hZ_eq]; field_simp [hs1_ne, hze]
    rw [hrel]
    have h1 : ‖1 / (s - 1)‖ ≤ 1 / (s.re - 1) := by
      rw [one_div, norm_inv, one_div]
      have hre : s.re - 1 ≤ ‖s - 1‖ := by
        have := Complex.re_le_norm (s - 1); simpa using this
      exact inv_anti₀ (by linarith) hre
    have h2 := norm_neg_logDeriv_zeta_le_of_one_lt hs_re
    have hinv : 1 / (s.re - 1) ≤ 1 / (2 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2δ : 1 / (2 * δ) = 30000 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
    have htri := norm_add_le (1 / (s - 1)) (deriv riemannZeta s / riemannZeta s)
    nlinarith
  · push Not at hright
    set c : ℂ := ⟨1 + δ, t⟩ with hc_def
    set R : ℝ := 6 * δ with hR_def
    have hR_pos : 0 < R := by positivity
    have hR_lt1 : R < 1 / 2 := by
      rw [hR_def, hδ_def]
      have : 6 * (1 / (60000 * L)) = 1 / (10000 * L) := by field_simp [hL_pos.ne']; ring
      rw [this, div_lt_iff₀ (by positivity)]; linarith
    have hball_sub : ball c R ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + δ))]
    have hball_ne : ∀ z ∈ ball c R, ZFn z ≠ 0 := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have him : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
      simp only [sub_re, sub_im, hc_def] at hre him
      have hz_re : 1 - 5 * δ < z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hz_im : |z.im| ≤ |t| + 1 := by
        have : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        linarith
      have hLz : Real.log (|z.im| + 100) ≤ 1.1 * L :=
        (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)).trans (log_shift_one_le t)
      have h5δ : 5 * δ = 1 / (12000 * L) := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have hcmp : 1 / (12000 * L) ≤ 1 / (7200 * Real.log (|z.im| + 100)) := by
        have hLz_pos : 0 < Real.log (|z.im| + 100) := by
          linarith [log_hundred_ge.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 100)
            (show (100 : ℝ) ≤ |z.im| + 100 by linarith [abs_nonneg z.im]))]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ZFn_zfr (by linarith)
    set M : ℝ := (|t| + 100) ^ 8 with hM_def
    have hM_gt : 1 < M := one_lt_pow₀ (by linarith [abs_nonneg t]) (by decide)
    have hball_bd : ∀ z ∈ ball c R, ‖ZFn z / ZFn c‖ ≤ M := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def] at hre
      have hz_re : 1 / 2 ≤ z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hc_n : ‖c‖ ≤ |t| + 2 := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; linarith
      have hz_n : ‖z‖ ≤ |t| + 3 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ R + (|t| + 2) := by linarith
          _ ≤ |t| + 3 := by linarith
      have hZ_up : ‖ZFn z‖ ≤ 4 * (|t| + 4) ^ 2 := by
        have h1 := norm_ZFn_le hz_re
        have : ‖z‖ + 1 ≤ |t| + 4 := by linarith
        nlinarith [norm_nonneg z]
      have hZ_lo : δ / 500 ≤ ‖ZFn c‖ := by
        by_cases hts : |t| < 1 / 250
        · have hdist : ‖c - 1‖ ≤ 1 / 10 := by
            have h1 : ‖c - 1‖ ≤ |(c - 1).re| + |(c - 1).im| := Complex.norm_le_abs_re_add_abs_im _
            simp only [sub_re, one_re, sub_im, one_im, hc_def, add_sub_cancel_left, sub_zero] at h1
            rw [abs_of_pos hδ_pos] at h1
            have : δ ≤ 1 / 1000 := by
              rw [hδ_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hlo := norm_ZFn_near_one_ge hdist
          have : δ / 500 ≤ 1 / 2 := by linarith
          linarith
        · push Not at hts
          have hc_re : 1 < c.re := by simp [hc_def]; linarith
          have hc_ne1 : c ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc_def] at this; linarith
          rw [ZFn_eq_mul_riemannZeta (by linarith) hc_ne1, norm_mul]
          have h1 : 1 / 250 ≤ ‖c - 1‖ := by
            have h2 : |t| ≤ ‖c - 1‖ := by simpa [hc_def] using Complex.abs_im_le_norm (c - 1)
            linarith
          have h2 : δ / 2 ≤ ‖riemannZeta c‖ := by
            have := norm_riemannZeta_ge hc_re (by simp [hc_def]; linarith)
            simpa [hc_def] using this
          nlinarith
      rw [norm_div]
      calc ‖ZFn z‖ / ‖ZFn c‖ ≤ (4 * (|t| + 4) ^ 2) / (δ / 500) :=
            div_le_div₀ (by positivity) hZ_up (by positivity) hZ_lo
        _ = 120000000 * (|t| + 4) ^ 2 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
        _ ≤ (|t| + 100) ^ 5 * (|t| + 100) ^ 2 * (|t| + 100) := by
            have h1 : (120000000 : ℝ) ≤ (|t| + 100) ^ 5 := by
              have : (100 : ℝ) ^ 5 ≤ (|t| + 100) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg t]) 5
              linarith [show (120000000 : ℝ) ≤ 100 ^ 5 by norm_num]
            have h2 : (|t| + 4) ^ 2 ≤ (|t| + 100) ^ 2 := by nlinarith [abs_nonneg t]
            have h3 : L ≤ |t| + 100 := by linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 100 by linarith [abs_nonneg t])]
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 hL_pos.le (by positivity)
        _ = M := by rw [hM_def]; ring
    have hs_in : s ∈ ball c (R / 4) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hδ4 : 1 / (240000 * L) = δ / 4 := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have habs : |s.re - (1 + δ)| ≤ 5 / 4 * δ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbc := LandauBC.borel_logDeriv_ball_bound hR_pos hM_gt
      (ZFn_differentiableOn.mono hball_sub) hball_ne hball_bd s hs_in
    have hlogM : Real.log M = 8 * L := by rw [hM_def, Real.log_pow]; push_cast; rfl
    rw [hlogM, hR_def, hδ_def] at hbc
    have hval : 8 * (8 * L) / (6 * (1 / (60000 * L))) = 640000 * L ^ 2 := by
      field_simp [hL_pos.ne']; ring
    rw [hval] at hbc
    nlinarith

end
end ZFRMod8
end

-- LogBound
section

/-! Logarithmic derivative control along a horizontal segment. We differentiate the
    logarithm of the squared norm, so no complex logarithm branch is needed. -/
namespace MO369717Decay
open Complex
noncomputable section

theorem along {f : ℂ → ℂ} {u v t C : ℝ} (ord : u ≤ v)
    (bd : ∀ x ∈ Set.Icc u v, DifferentiableAt ℂ f ⟨x,t⟩ ∧ f ⟨x,t⟩ ≠ 0 ∧
      ‖deriv f ⟨x,t⟩ / f ⟨x,t⟩‖ ≤ C) :
    ‖f ⟨v,t⟩‖ ≤ Real.exp (C*(v-u)) * ‖f ⟨u,t⟩‖ := by
  let g (x : ℝ) := f ⟨x,t⟩
  let h (x : ℝ) := Real.log (‖g x‖^2)
  have step (x : ℝ) (hx : x ∈ Set.Icc u v) :
      DifferentiableAt ℝ h x ∧ ‖deriv h x‖ ≤ 2*C := by
    obtain ⟨df,hf,db⟩ := bd x hx
    have gp : 0 < ‖g x‖ := norm_pos_iff.mpr hf
    have gd : HasDerivAt g (deriv f ⟨x,t⟩) x := by
      have e : (x:ℂ) + ⟨0,t⟩ = ⟨x,t⟩ := by apply Complex.ext <;> simp
      have q := (hasDerivAt_id' (x:ℂ)).add_const (⟨0,t⟩:ℂ)
      have w : HasDerivAt f (deriv f ⟨x,t⟩) ((x:ℂ) + ⟨0,t⟩) := by rw [e]; exact df.hasDerivAt
      have eq : g = (fun y : ℝ => f ((y:ℂ) + ⟨0,t⟩)) := by
        funext y; unfold g; congr 1; apply Complex.ext <;> simp
      rw [eq]
      simpa only [Function.comp_def, mul_one] using (w.comp (x:ℂ) q).comp_ofReal
    have hd := gd.norm_sq.log (by simpa using (pow_ne_zero 2 gp.ne'))
    refine ⟨hd.differentiableAt,?_⟩
    unfold h
    rw [hd.deriv,norm_div,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [norm_div,div_le_iff₀ gp] at db
    rw [div_le_iff₀ (by positivity : 0 < ‖g x‖^2)]
    apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    change ‖deriv f ⟨x,t⟩‖ ≤ C * ‖g x‖ at db
    nlinarith only [mul_le_mul_of_nonneg_left db gp.le]
  have s := (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (step x hx).1) (fun x hx => (step x hx).2)
    (Set.left_mem_Icc.mpr ord) (Set.right_mem_Icc.mpr ord)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ord)] at s
  have gu : 0 < ‖g u‖ := norm_pos_iff.mpr (bd u (Set.left_mem_Icc.mpr ord)).2.1
  have gv : 0 < ‖g v‖ := norm_pos_iff.mpr (bd v (Set.right_mem_Icc.mpr ord)).2.1
  change ‖g v‖ ≤ Real.exp (C*(v-u)) * ‖g u‖
  rw [←Real.log_le_log_iff gv (by positivity),Real.log_mul (Real.exp_pos _).ne' gu.ne',Real.log_exp]
  unfold h at s
  rw [Real.log_pow,Real.log_pow] at s
  push_cast at s
  linarith [(abs_le.mp s).2]
end
end MO369717Decay
end

-- Strip
section

namespace MO369717Decay
open Complex ZFRMod8
noncomputable section

def shift (r : ℝ) := 1 / (100000000*r)
def reciprocal (s : ℂ) := (s-1)/ZFn s

lemma shift_bounds {r : ℝ} (hr : 100 ≤ r) : 0 < shift r ∧ shift r ≤ 1/2 := by
  have p : 0 < r := by linarith
  unfold shift
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

lemma regular {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ ZFn s :=
  ZFn_differentiableOn.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h)

lemma strip {r : ℝ} (hr : 100 ≤ r) {s : ℂ} (h1 : 1-shift r ≤ s.re)
    (h2 : s.re ≤ 1+shift r) (ht : |s.im| ≤ Real.exp r) :
    DifferentiableAt ℂ ZFn s ∧ ZFn s ≠ 0 ∧ ‖deriv ZFn s / ZFn s‖ ≤ 4000000*r^2 := by
  have small := (shift_bounds hr).2
  have p : 0 < r := by linarith
  have lg : 0 < Real.log (|s.im|+100) := Real.log_pos (by linarith [abs_nonneg s.im])
  have ul : Real.log (|s.im|+100) ≤ 2*r := by
    rw [Real.log_le_iff_le_exp (by positivity),two_mul,Real.exp_add]
    nlinarith [Real.add_one_le_exp r]
  have lo : 1 - 1/(240000*Real.log (|s.im|+100)) ≤ s.re := by
    apply le_trans _ h1
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  obtain ⟨nz,b⟩ := ZFn_logDeriv_bound lo (by linarith)
  exact ⟨regular (by linarith),nz,b.trans (by nlinarith [pow_le_pow_left₀ lg.le ul 2])⟩

lemma right {d t : ℝ} (hp : 0 < d) (hd : d ≤ 1/2) :
    ‖reciprocal ⟨1+d,t⟩‖ ≤ 2/d := by
  let z : ℂ := ⟨1+d,t⟩
  have h : 1 < z.re := by dsimp [z]; linarith
  have h' : z.re ≤ 2 := by dsimp [z]; linarith
  have ne : z ≠ 1 := by intro e; rw [e] at h; simp at h
  have g := norm_riemannZeta_ge h h'
  have q : 0 < ‖riemannZeta z‖ := lt_of_lt_of_le (by linarith) g
  change ‖(z-1)/ZFn z‖ ≤ _
  rw [ZFn_eq_mul_riemannZeta (by linarith) ne,div_mul_eq_div_div,div_self (sub_ne_zero.mpr ne),
    norm_div,norm_one,div_le_div_iff₀ q hp]
  change ((1+d)-1)/2 ≤ ‖riemannZeta z‖ at g
  linarith

lemma rectBound {r : ℝ} (hr : 100 ≤ r) {s : ℂ} (h1 : 1-shift r ≤ s.re)
    (h2 : s.re ≤ 1+shift r) (ht : |s.im| ≤ Real.exp r) :
    ‖reciprocal s‖ ≤ Real.exp (r/4) * (2/shift r) := by
  let d := shift r
  let z : ℂ := ⟨1+d,s.im⟩
  have h := along (f:=ZFn) (C:=4000000*r^2) (t:=s.im) h2
    (fun x hx => strip hr (h1.trans hx.1) hx.2 ht)
  have p : 0 < r := by linarith
  obtain ⟨dp,ds⟩ := shift_bounds hr
  have small : 4000000*r^2*(1+shift r-s.re) ≤ r/4 := by
    calc
      _ ≤ 4000000*r^2*(2*shift r) := by gcongr; linarith
      _ ≤ _ := by unfold shift; field_simp; nlinarith
  have zz : ‖ZFn z‖ ≤ Real.exp (r/4)*‖ZFn s‖ :=
    le_trans h (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr small) (norm_nonneg _))
  have sg : ‖s-1‖ ≤ ‖z-1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im,sub_zero,z,d]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have z0 : 0 < ‖ZFn z‖ := norm_pos_iff.mpr (ZFn_ne_zero_of_one_le_re (by dsimp [z,d]; linarith))
  have s0 : 0 < ‖ZFn s‖ := norm_pos_iff.mpr (strip hr h1 h2 ht).2.1
  have rb : ‖(z-1)/ZFn z‖ ≤ 2/shift r := right dp ds
  rw [norm_div,div_le_iff₀ z0] at rb
  rw [reciprocal,norm_div,div_le_iff₀ s0]
  apply (sg.trans rb).trans
  exact (mul_le_mul_of_nonneg_left zz (by positivity : 0 ≤ 2/shift r)).trans (le_of_eq (by ring))
end
end MO369717Decay
end

-- Perron
section
-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/74d1a4ce3c20ae5159275afe32093af8bc461cf1/proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R5.H2.lean
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Licensed under Apache-2.0. See LICENSE and NOTICE.
-- Adapted for R5 from lefttosolve2/open-math-agents at cdebf15c1181655de010ca6aef6ea326b82de276
--   PartitionParity.bellaiche_nicolas.odd_explicit.R4.H2.R1.H2.lean

-- 当前目标为 PartitionParity.bellaiche_nicolas.odd_explicit.R5.H2。
-- Credit: @ordinarybob
-- The smoothed Perron argument now treats arbitrary coefficients of norm at most one.
/- Part 3a: Smoothed Mellin inversion for `w₂(u) = (1 - u)_+^2 / 2`, pole integral,
rectangular contour shift bound, and smoothed Perron formula for Dirichlet series. -/

namespace PNTMod8

open Complex Real Filter Finset Topology Metric Set MeasureTheory
open scoped BigOperators ArithmeticFunction FourierTransform RealInnerProductSpace

noncomputable section

/- ### 1. Exponential Laplace integral on `(0, ∞)` -/

lemma integrableOn_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-(z * (u : ℂ)))) (Ioi (0 : ℝ)) := by
  have hreal : IntegrableOn (fun u : ℝ => Real.exp (-z.re * u)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hreal.mono' ?_ ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Complex.norm_exp]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
    exact le_rfl

lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h => by subst h; simp at hz
  let F : ℝ → ℂ := fun u => -(Complex.exp (-(z * (u : ℂ))) / z)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(z * (u : ℂ)))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => -(z * (x : ℂ))) (-z) u := by
      simpa using (h1.const_mul z).fun_neg
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (-(z * (x : ℂ))))
        (Complex.exp (-(z * (u : ℂ))) * (-z)) u :=
      (Complex.hasDerivAt_exp _).comp u h2
    have h4 : HasDerivAt F (-(Complex.exp (-(z * (u : ℂ))) * (-z) / z)) u :=
      (h3.div_const z).neg
    have heq : -(Complex.exp (-(z * (u : ℂ))) * (-z) / z) = Complex.exp (-(z * (u : ℂ))) := by
      field_simp [hz_ne]
    rwa [heq] at h4
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ u : ℝ, ‖F u‖ = Real.exp (-z.re * u) / ‖z‖ := fun u => by
      simp only [F, norm_neg, norm_div, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, neg_mul]
    simp_rw [hnorm]
    have h1 : Tendsto (fun u : ℝ => -z.re * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun u : ℝ => Real.exp (-z.re * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.div_const ‖z‖
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_neg_mul_Ioi hz) htend
  rw [hI]
  simp only [F, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, zero_sub, neg_neg]

/- ### 2. Smoothed Mellin kernel inversion via Fourier inversion -/

lemma norm_cubic_denom_ge {c t : ℝ} (hc : 0 < c) :
    c * (1 + t ^ 2) ≤ ‖(⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)‖ := by
  set s : ℂ := ⟨c, t⟩
  have h1 : c ≤ ‖s‖ := by
    have := Complex.re_le_norm s
    simpa [s] using this
  have h2sq : 1 + t ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, add_re, add_im, one_re, one_im, add_zero]
    nlinarith
  have h3sq : 1 + t ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, add_re, add_im, add_zero,
      show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl]
    nlinarith
  have h2 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h2sq⟩
  have h3 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 2‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h3sq⟩
  have h23 : 1 + t ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := hsq.symm
      _ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul h1 h23 (by positivity) (norm_nonneg _)

lemma integrable_mellin_kernel {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
  have hdom : Integrable (fun t : ℝ => (y ^ c / c) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (y ^ c / c)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ =>
        (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
      have hs : Continuous (fun t : ℝ => (⟨c, t⟩ : ℂ)) :=
        Continuous.congr ((continuous_const (y := (c : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := I))))
          (fun t => by apply Complex.ext <;> simp)
      refine Continuous.div ?_ ?_ ?_
      · exact Continuous.const_cpow hs (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      · exact (hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)
      · intro t
        have hpos : 0 < c * (1 + t ^ 2) := by positivity
        exact norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_cubic_denom_ge hc))
    exact hcont.aestronglyMeasurable
  · filter_upwards with t
    rw [norm_div]
    have hnum : ‖(y : ℂ) ^ (⟨c, t⟩ : ℂ)‖ = y ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hden := norm_cubic_denom_ge (c := c) (t := t) hc
    rw [hnum]
    calc y ^ c / ‖(⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)‖
        ≤ y ^ c / (c * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) (by positivity) hden
      _ = (y ^ c / c) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

lemma mellin_kernel_inversion {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
    if 1 ≤ y then (((1 / 2 : ℝ) * (1 - 1 / y) ^ 2 : ℝ) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun u =>
    if 0 ≤ u then (((1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun u : ℝ =>
        (((1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) : ℝ) : ℂ)) := by
      fun_prop
    refine Continuous.if_le h1 continuous_const continuous_const continuous_id fun u hu => ?_
    have hu0 : u = 0 := hu.symm
    subst hu0
    simp
  have hg_int : Integrable g := by
    have hdom_Ioi : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hdom : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-c * u))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_Ioi
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with u hu0
    by_cases hu : 0 ≤ u
    · have hu_pos : 0 < u := lt_of_le_of_ne hu hu0.symm
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu_pos)]
      simp only [g, if_pos hu, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) := by positivity
      rw [abs_of_nonneg h1]
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      have hsq : (1 - Real.exp (-u)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [Real.exp_pos (-c * u)]
    · have hnot : u ∉ Ioi (0 : ℝ) := fun h => hu (le_of_lt h)
      rw [Set.indicator_of_notMem hnot]
      simp [g, if_neg hu]
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ =
      1 / ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) *
        ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)) := by
    intro ξ
    set s : ℂ := ⟨c, 2 * Real.pi * ξ⟩ with hs_def
    have hs_re : 0 < s.re := by simp [hs_def]; exact hc
    have hs1_re : 0 < (s + 1).re := by simp [hs_def]; linarith
    have hs2_re : 0 < (s + 2).re := by simp [hs_def]; linarith
    have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re
    have hs1_ne : s + 1 ≠ 0 := fun h => by rw [h] at hs1_re; simp at hs1_re
    have hs2_ne : s + 2 ≠ 0 := fun h => by rw [h] at hs2_re; simp at hs2_re
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with u hu0
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · rw [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
        have hle : ¬ (0 ≤ u) := fun h => hu (lt_of_le_of_ne h hu0.symm)
        simp [g, if_neg hle]
    rw [hsplit]
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u =
          ((1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ))) -
            Complex.exp (-((s + 1) * (u : ℂ)))) +
            (1 / 2 : ℂ) * Complex.exp (-((s + 2) * (u : ℂ))) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      simp only [g, if_pos hu0, smul_eq_mul]
      have hexp_s : Complex.exp (-(s * (u : ℂ))) =
          Complex.exp (↑(-2 * Real.pi * u * ξ) * I) * ((Real.exp (-c * u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp [hs_def]
        ring
      have hexp_s1 : Complex.exp (-((s + 1) * (u : ℂ))) =
          Complex.exp (-(s * (u : ℂ))) * ((Real.exp (-u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp_s2 : Complex.exp (-((s + 2) * (u : ℂ))) =
          Complex.exp (-(s * (u : ℂ))) * (((Real.exp (-u) : ℝ) : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_s2, hexp_s1, hexp_s]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hi0 : IntegrableOn (fun u : ℝ => (1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ)))) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_Ioi hs_re).const_mul (1 / 2 : ℂ)
    have hi1 : IntegrableOn (fun u : ℝ => Complex.exp (-((s + 1) * (u : ℂ)))) (Ioi 0) :=
      integrableOn_cexp_neg_mul_Ioi hs1_re
    have hi2 : IntegrableOn (fun u : ℝ => (1 / 2 : ℂ) * Complex.exp (-((s + 2) * (u : ℂ)))) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_Ioi hs2_re).const_mul (1 / 2 : ℂ)
    have hi01 : IntegrableOn (fun u : ℝ =>
        (1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ))) - Complex.exp (-((s + 1) * (u : ℂ)))) (Ioi 0) :=
      hi0.sub hi1
    rw [integral_add hi01 hi2, integral_sub hi0 hi1,
        integral_const_mul, integral_const_mul,
        integral_Ioi_cexp_neg_mul hs_re, integral_Ioi_cexp_neg_mul hs1_re,
        integral_Ioi_cexp_neg_mul hs2_re]
    field_simp [hs_ne, hs1_ne, hs2_ne]
    ring
  have hFg_int : Integrable (𝓕 g) := by
    have hdom : Integrable (fun ξ : ℝ => (1 / c) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (1 / c)
    have hFg_cont : Continuous (𝓕 g) := by
      have hs : Continuous (fun ξ : ℝ => (⟨c, 2 * Real.pi * ξ⟩ : ℂ)) :=
        Continuous.congr ((continuous_const (y := (c : ℂ))).add
          ((Complex.continuous_ofReal.comp ((continuous_const (y := (2 * Real.pi : ℝ))).mul continuous_id)).mul
            (continuous_const (y := I))))
          (fun ξ => by apply Complex.ext <;> simp)
      refine Continuous.congr ?_ (fun ξ => (hFg ξ).symm)
      refine Continuous.div continuous_const ((hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)) ?_
      intro ξ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c * (1 + (2 * Real.pi * ξ) ^ 2))
        (norm_cubic_denom_ge hc))
    refine hdom.mono' hFg_cont.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [hFg ξ, norm_div, norm_one]
    have hden := norm_cubic_denom_ge (c := c) (t := 2 * Real.pi * ξ) hc
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsq : 1 + ξ ^ 2 ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h2pi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
      have : ξ ^ 2 ≤ (2 * Real.pi) ^ 2 * ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      nlinarith
    have hden' : c * (1 + ξ ^ 2) ≤ ‖(⟨c, 2 * Real.pi * ξ⟩ : ℂ) *
        ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)‖ := by
      nlinarith
    calc 1 / ‖(⟨c, 2 * Real.pi * ξ⟩ : ℂ) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) *
            ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)‖
        ≤ 1 / (c * (1 + ξ ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden'
      _ = (1 / c) * (1 + ξ ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  have hsubst : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, Real.log y⟫) * I) • 𝓕 g ξ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (↑(t * Real.log y) * I) *
          (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
    have hpt : ∀ ξ : ℝ,
        Complex.exp (↑(2 * Real.pi * ⟪ξ, Real.log y⟫) * I) • 𝓕 g ξ =
          (fun t : ℝ => Complex.exp (↑(t * Real.log y) * I) *
            (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) (2 * Real.pi * ξ) := by
      intro ξ
      rw [hFg ξ, smul_eq_mul, RCLike.inner_apply]
      simp only [conj_trivial]
      congr 2
      push_cast
      ring
    simp_rw [hpt]
    rw [Measure.integral_comp_mul_left (fun t : ℝ => Complex.exp (↑(t * Real.log y) * I) *
        (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) (2 * Real.pi)]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul, one_div]
  rw [hsubst] at hinv
  have hmul := congrArg (fun z : ℂ => ((y ^ c : ℝ) : ℂ) * z) hinv
  have hlhs : ((y ^ c : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (↑(t * Real.log y) * I) *
        (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) := by
    rw [← mul_assoc, mul_comm ((y ^ c : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    · push_cast; rfl
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hcp : (y : ℂ) ^ (⟨c, t⟩ : ℂ) =
          ((y ^ c : ℝ) : ℂ) * Complex.exp (↑(t * Real.log y) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
            ← Complex.ofReal_log hy.le, Real.rpow_def_of_pos hy, Complex.ofReal_exp,
            ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp
        ring
      rw [hcp]; ring
  rw [hlhs] at hmul
  rw [hmul]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    simp only [g, if_pos hlog_nn, if_pos hy1]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.exp_neg, Real.exp_log hy, show -c * Real.log y = -(Real.log y * c) by ring,
        Real.exp_neg, ← Real.rpow_def_of_pos hy]
    have hpos : y ^ c ≠ 0 := (Real.rpow_pos_of_pos hy c).ne'
    field_simp [hpos]
  · have hlog_neg : ¬ (0 ≤ Real.log y) := by
      push Not at hy1 ⊢
      exact Real.log_neg hy hy1
    simp only [g, if_neg hlog_neg, if_neg hy1, mul_zero]

/- ### 3. Pole integral `1 / ((s - 1) s (s + 1) (s + 2))` via Mellin inversion twice -/

lemma mellin_pole_integral {c X : ℝ} (hc : 1 < c) (hX : 1 ≤ X) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
        (((⟨c, t⟩ : ℂ) - 1) * (⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
    (((X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := by linarith
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have h1 := mellin_kernel_inversion hc1 hX_pos
  have h2 := mellin_kernel_inversion hc0 hX_pos
  simp only [if_pos hX] at h1 h2
  have hi1 := (integrable_mellin_kernel hc1 hX_pos).const_mul (X : ℂ)
  have hi2 := integrable_mellin_kernel hc0 hX_pos
  have hpt : ∀ t : ℝ,
      (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
        (((⟨c, t⟩ : ℂ) - 1) * (⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
      (1 / 3 : ℂ) * ((X : ℂ) * ((X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
          ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
        (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
          ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
    intro t
    have hshift : (⟨c - 1, t⟩ : ℂ) = (⟨c, t⟩ : ℂ) - 1 := by apply Complex.ext <;> simp
    have hXshift : (X : ℂ) * (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) = (X : ℂ) ^ (⟨c, t⟩ : ℂ) := by
      have hne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      conv_lhs => arg 1; rw [← Complex.cpow_one (X : ℂ)]
      rw [← Complex.cpow_add _ _ hne]
      congr 1
      apply Complex.ext <;> simp
    set s : ℂ := ⟨c, t⟩
    have hs1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp2 : s + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    rw [mul_div_assoc', hXshift, hshift]
    have hsimp1 : s - 1 + 1 = s := by ring
    have hsimp2 : s - 1 + 2 = s + 1 := by ring
    rw [hsimp1, hsimp2]
    field_simp [hs1, hs0, hsp1, hsp2]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hi1 hi2, integral_const_mul]
  calc (1 / (2 * Real.pi : ℂ)) * ((1 / 3 : ℂ) *
          (((X : ℂ) * ∫ t : ℝ, (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
            ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
          ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
            ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))))
      = (1 / 3 : ℂ) * ((X : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
            ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
          (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
            ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by ring
    _ = (1 / 3 : ℂ) * ((X : ℂ) * (((1 / 2 : ℝ) * (1 - 1 / X) ^ 2 : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * (1 - 1 / X) ^ 2 : ℝ) : ℂ)) := by rw [h1, h2]
    _ = (((X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ) := by push_cast; ring

/- ### 4. Tail integral bound and rectangular contour shift bound -/

lemma integrableOn_inv_cube_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi T) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -(1 / (2 * t ^ 2))) (l := 0) ?_
    (fun t ht => by have : 0 < t := lt_trans hT ht; positivity) ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT ht
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => (2 * x ^ 2)⁻¹)
        (-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) t := h1.inv (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2)))
        (-(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2)) t := by
      simpa [one_div] using h2.fun_neg
    have heq : -(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) = (t ^ 3)⁻¹ := by
      field_simp [ht_pos.ne']; ring
    rwa [heq] at h3
  · have h1 : Tendsto (fun t : ℝ => 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
    simpa [one_div] using (tendsto_inv_atTop_zero.comp h1).neg

lemma integral_Ioi_inv_cube {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 3)⁻¹ = 1 / (2 * T ^ 2) := by
  let F : ℝ → ℝ := fun t => -(1 / (2 * t ^ 2))
  have hderiv : ∀ t ∈ Ici T, HasDerivAt F ((t ^ 3)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT ht
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => (2 * x ^ 2)⁻¹)
        (-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) t :=
      h1.inv (by positivity)
    have h3 : HasDerivAt F (-(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2)) t := by
      simpa [F, one_div] using h2.fun_neg
    have heq : -(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) = (t ^ 3)⁻¹ := by
      field_simp [ht_pos.ne']
      ring
    rwa [heq] at h3
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
    have h2 : Tendsto (fun t : ℝ => (2 * t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [F, one_div] using h2.neg
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht => by have : 0 < t := lt_trans hT ht; positivity) htend
  rw [hI]
  simp only [F, zero_sub, neg_neg]

lemma rect_contour_shift_bound {f : ℂ → ℂ} {X σ₀ c₀ T B Btail : ℝ}
    (hX : 1 ≤ X) (hσ₀ : 0 < σ₀) (hσc : σ₀ < c₀) (hT : 1 ≤ T) (hB : 0 ≤ B) (hBt : 0 ≤ Btail)
    (hdiff : DifferentiableOn ℂ f (uIcc σ₀ c₀ ×ℂ uIcc (-T) T))
    (hrect_bd : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T, ‖f s‖ ≤ B)
    (hcont_line : Continuous (fun t : ℝ => f ⟨c₀, t⟩))
    (hline_bd : ∀ t : ℝ, ‖f ⟨c₀, t⟩‖ ≤ Btail) :
    ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, f ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))‖ ≤
      B * X ^ σ₀ / (2 * σ₀) + (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) +
        Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hc₀ : 0 < c₀ := lt_trans hσ₀ hσc
  let F : ℂ → ℂ := fun s => f s * (X : ℂ) ^ s / (s * (s + 1) * (s + 2))
  -- 1. Differentiability of F on the closed rectangle
  have hF_diff : DifferentiableOn ℂ F (uIcc σ₀ c₀ ×ℂ uIcc (-T) T) := by
    intro s hs
    have hs_re : σ₀ ≤ s.re := by
      have h1 := hs.1; rw [uIcc_of_le hσc.le] at h1; exact h1.1
    have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₀ hs_re
    have hden_ne : s * (s + 1) * (s + 2) ≠ 0 := by
      have h0 : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
      have h1 : s + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have h2 : s + 2 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact mul_ne_zero (mul_ne_zero h0 h1) h2
    have hcp : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
    have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2)) s := by fun_prop
    exact ((hdiff s hs).mul hcp.differentiableWithinAt).div hden.differentiableWithinAt hden_ne
  -- 2. Cauchy's theorem on the rectangle [σ₀, c₀] × [-T, T]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ₀, -T⟩ ⟨c₀, T⟩
    (by simpa using hF_diff)
  have hrect_eq : (∫ t in (-T)..T, F ⟨c₀, t⟩) =
      (∫ t in (-T)..T, F ⟨σ₀, t⟩) +
        I * ((∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩)) := by
    have hrew1 : ∀ σ : ℝ, (σ : ℂ) + (-T : ℝ) * I = ⟨σ, -T⟩ := fun σ => by apply Complex.ext <;> simp
    have hrew2 : ∀ σ : ℝ, (σ : ℂ) + (T : ℝ) * I = ⟨σ, T⟩ := fun σ => by apply Complex.ext <;> simp
    have hrew3 : ∀ t : ℝ, (c₀ : ℂ) + (t : ℂ) * I = ⟨c₀, t⟩ := fun t => by apply Complex.ext <;> simp
    have hrew4 : ∀ t : ℝ, (σ₀ : ℂ) + (t : ℂ) * I = ⟨σ₀, t⟩ := fun t => by apply Complex.ext <;> simp
    simp only [smul_eq_mul, hrew1, hrew2, hrew3, hrew4] at hcauchy
    have h1 := congrArg (fun z => (-I) * z) hcauchy
    simp only [mul_zero, mul_add, mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
    linear_combination h1
  -- 3. Bound the left vertical segment ∫_{-T}^T F(σ₀ + i t) dt
  have hleft_bd : ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖ ≤ Real.pi * B * X ^ σ₀ / σ₀ := by
    have hle_T : -T ≤ T := by linarith
    have hpt : ∀ t ∈ Ioc (-T) T, ‖F ⟨σ₀, t⟩‖ ≤ (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ := by
      intro t ht
      have hmem : (⟨σ₀, t⟩ : ℂ) ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T := by
        rw [uIcc_of_le hσc.le, uIcc_of_le hle_T]
        exact ⟨⟨le_rfl, hσc.le⟩, ⟨ht.1.le, ht.2⟩⟩
      simp only [F]
      rw [norm_div, norm_mul]
      have hf_le := hrect_bd ⟨σ₀, t⟩ hmem
      have hX_n : ‖(X : ℂ) ^ (⟨σ₀, t⟩ : ℂ)‖ = X ^ σ₀ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨σ₀, t⟩ : ℂ)
      have hden := norm_cubic_denom_ge (c := σ₀) (t := t) hσ₀
      rw [hX_n]
      calc ‖f ⟨σ₀, t⟩‖ * X ^ σ₀ / ‖(⟨σ₀, t⟩ : ℂ) * ((⟨σ₀, t⟩ : ℂ) + 1) * ((⟨σ₀, t⟩ : ℂ) + 2)‖
          ≤ (B * X ^ σ₀) / (σ₀ * (1 + t ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hf_le (Real.rpow_nonneg hX_pos.le _))
              (by positivity) hden
        _ = (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have hint_dom : IntervalIntegrable (fun t : ℝ => (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul (B * X ^ σ₀ / σ₀)).intervalIntegrable
    calc ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖
        ≤ ∫ t in (-T)..T, (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hle_T (ae_of_all _ hpt) hint_dom
      _ = (B * X ^ σ₀ / σ₀) * ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ (B * X ^ σ₀ / σ₀) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le hle_T]
          exact setIntegral_le_integral integrable_inv_one_add_sq
            (Eventually.of_forall fun t => by positivity)
      _ = Real.pi * B * X ^ σ₀ / σ₀ := by rw [integral_univ_inv_one_add_sq]; ring
  -- 4. Bound horizontal segments ∫_{σ₀}^{c₀} F(σ ± i T) dσ
  have hhoriz_bd : ∀ sgn : ℝ, |sgn| = T →
      ‖∫ σ in σ₀..c₀, F ⟨σ, sgn⟩‖ ≤ (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
    intro sgn hsgn
    have hpt : ∀ σ ∈ Ioc σ₀ c₀, ‖F ⟨σ, sgn⟩‖ ≤ B * X ^ c₀ / T ^ 3 := by
      intro σ hσ
      have hmem : (⟨σ, sgn⟩ : ℂ) ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T := by
        rw [uIcc_of_le hσc.le, uIcc_of_le (by linarith : -T ≤ T)]
        exact ⟨⟨hσ.1.le, hσ.2⟩, abs_le.mp hsgn.le⟩
      simp only [F]
      rw [norm_div, norm_mul]
      have hf_le := hrect_bd ⟨σ, sgn⟩ hmem
      have hX_n : ‖(X : ℂ) ^ (⟨σ, sgn⟩ : ℂ)‖ = X ^ σ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨σ, sgn⟩ : ℂ)
      have hX_le : X ^ σ ≤ X ^ c₀ := Real.rpow_le_rpow_of_exponent_le hX hσ.2
      have h1 : T ≤ ‖(⟨σ, sgn⟩ : ℂ)‖ := by
        have := Complex.abs_im_le_norm (⟨σ, sgn⟩ : ℂ); simpa [hsgn] using this
      have h2 : T ≤ ‖(⟨σ, sgn⟩ : ℂ) + 1‖ := by
        have := Complex.abs_im_le_norm ((⟨σ, sgn⟩ : ℂ) + 1); simpa [hsgn] using this
      have h3 : T ≤ ‖(⟨σ, sgn⟩ : ℂ) + 2‖ := by
        have := Complex.abs_im_le_norm ((⟨σ, sgn⟩ : ℂ) + 2)
        simpa [show ((⟨σ, sgn⟩ : ℂ) + 2).im = sgn by simp, hsgn] using this
      have hden : T ^ 3 ≤ ‖(⟨σ, sgn⟩ : ℂ) * ((⟨σ, sgn⟩ : ℂ) + 1) * ((⟨σ, sgn⟩ : ℂ) + 2)‖ := by
        rw [norm_mul, norm_mul, show T ^ 3 = T * T * T by ring]
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3
          (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hX_n]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hf_le hX_le (Real.rpow_nonneg hX_pos.le _) hB) (by positivity) hden
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (fun σ hσ =>
      hpt σ (by rw [uIoc_of_le hσc.le] at hσ; exact hσ))
    rw [abs_of_pos (sub_pos.mpr hσc)] at hI
    calc ‖∫ σ in σ₀..c₀, F ⟨σ, sgn⟩‖ ≤ B * X ^ c₀ / T ^ 3 * (c₀ - σ₀) := hI
      _ = (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by ring
  have hmid_bd : ‖∫ t in (-T)..T, F ⟨c₀, t⟩‖ ≤
      Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
    rw [hrect_eq]
    have hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
    have htop := hhoriz_bd T (abs_of_pos (by linarith))
    have h2eq : 2 * ((c₀ - σ₀) * B * X ^ c₀ / T ^ 3) = 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by ring
    calc ‖(∫ t in (-T)..T, F ⟨σ₀, t⟩) + I * ((∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩))‖
        ≤ ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖ + ‖I‖ * ‖(∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 1 * (‖∫ σ in σ₀..c₀, F ⟨σ, -T⟩‖ + ‖∫ σ in σ₀..c₀, F ⟨σ, T⟩‖) := by
          rw [Complex.norm_I]; gcongr; exact norm_sub_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by linarith
  -- 5. Integrability of F(c₀ + i t) on ℝ and tail bound on |t| > T
  have hFc_int : Integrable (fun t : ℝ => F ⟨c₀, t⟩) := by
    have hdom : Integrable (fun t : ℝ => (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (Btail * X ^ c₀ / c₀)
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous (fun t : ℝ => F ⟨c₀, t⟩) := by
        have hs : Continuous (fun t : ℝ => (⟨c₀, t⟩ : ℂ)) :=
          Continuous.congr ((continuous_const (y := (c₀ : ℂ))).add
            (Complex.continuous_ofReal.mul (continuous_const (y := I))))
            (fun t => by apply Complex.ext <;> simp)
        refine Continuous.div (hcont_line.mul (Continuous.const_cpow hs (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))))
          ((hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)) fun t => ?_
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c₀ * (1 + t ^ 2)) (norm_cubic_denom_ge hc₀))
      exact hcont.aestronglyMeasurable
    · filter_upwards with t
      simp only [F]
      rw [norm_div, norm_mul]
      have hX_n : ‖(X : ℂ) ^ (⟨c₀, t⟩ : ℂ)‖ = X ^ c₀ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨c₀, t⟩ : ℂ)
      rw [hX_n]
      calc ‖f ⟨c₀, t⟩‖ * X ^ c₀ / ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖
          ≤ (Btail * X ^ c₀) / (c₀ * (1 + t ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hline_bd t) (Real.rpow_nonneg hX_pos.le _))
              (by positivity) (norm_cubic_denom_ge hc₀)
        _ = (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have htail_pt : ∀ t : ℝ, T < |t| → ‖F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ * (|t| ^ 3)⁻¹ := by
    intro t ht
    simp only [F]
    rw [norm_div, norm_mul]
    have hX_n : ‖(X : ℂ) ^ (⟨c₀, t⟩ : ℂ)‖ = X ^ c₀ := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨c₀, t⟩ : ℂ)
    have h1 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ)‖ := by simpa using Complex.abs_im_le_norm (⟨c₀, t⟩ : ℂ)
    have h2 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ) + 1‖ := by simpa using Complex.abs_im_le_norm ((⟨c₀, t⟩ : ℂ) + 1)
    have h3 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ) + 2‖ := by
      have := Complex.abs_im_le_norm ((⟨c₀, t⟩ : ℂ) + 2)
      simpa [show ((⟨c₀, t⟩ : ℂ) + 2).im = t by simp] using this
    have hden : |t| ^ 3 ≤ ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖ := by
      rw [norm_mul, norm_mul, show |t| ^ 3 = |t| * |t| * |t| by ring]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)) h3
        (abs_nonneg t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hX_n, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hline_bd t) (Real.rpow_nonneg hX_pos.le _))
      (by have : 0 < |t| := lt_trans (by linarith) ht; positivity) hden
  -- Split ℝ = Iic (-T) ∪ Ioc (-T) T ∪ Ioi T
  have hsplit_all : (∫ t : ℝ, F ⟨c₀, t⟩) =
      (∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩) + (∫ t in Iic (-T), F ⟨c₀, t⟩) := by
    have hu1 : Iic (-T) ∪ Ioc (-T) T = Iic T := Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hd1 : Disjoint (Iic (-T)) (Ioc (-T) T) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
    have hu2 : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have hd2 : Disjoint (Iic T) (Ioi T) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
    rw [← setIntegral_univ, ← hu2, setIntegral_union hd2 measurableSet_Ioi hFc_int.integrableOn hFc_int.integrableOn,
        ← hu1, setIntegral_union hd1 measurableSet_Ioc hFc_int.integrableOn hFc_int.integrableOn]
    ring
  have hi_inv : IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi T) :=
    integrableOn_inv_cube_Ioi (by linarith)
  have hpos_tail : ‖∫ t in Ioi T, F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ / (2 * T ^ 2) := by
    calc ‖∫ t in Ioi T, F ⟨c₀, t⟩‖
        ≤ ∫ t in Ioi T, ‖F ⟨c₀, t⟩‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, Btail * X ^ c₀ * (t ^ 3)⁻¹ := by
          refine setIntegral_mono_on hFc_int.norm.integrableOn (hi_inv.const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (by linarith) ht
          have := htail_pt t (by rw [abs_of_pos ht_pos]; exact ht)
          rwa [abs_of_pos ht_pos] at this
      _ = Btail * X ^ c₀ * ∫ t in Ioi T, (t ^ 3)⁻¹ := integral_const_mul _ _
      _ = Btail * X ^ c₀ / (2 * T ^ 2) := by rw [integral_Ioi_inv_cube (by linarith)]; ring
  have hneg_tail : ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ / (2 * T ^ 2) := by
    have hcomp : ∫ t in Iic (-T), ‖F ⟨c₀, t⟩‖ = ∫ t in Ioi T, ‖F ⟨c₀, -t⟩‖ := by
      have h1 := integral_comp_neg_Ioi (c := T) (f := fun t : ℝ => ‖F ⟨c₀, t⟩‖)
      simpa using h1.symm
    have hneg_int : IntegrableOn (fun t : ℝ => ‖F ⟨c₀, -t⟩‖) (Ioi T) :=
      (hFc_int.norm.comp_neg).integrableOn
    calc ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖
        ≤ ∫ t in Iic (-T), ‖F ⟨c₀, t⟩‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Ioi T, ‖F ⟨c₀, -t⟩‖ := hcomp
      _ ≤ ∫ t in Ioi T, Btail * X ^ c₀ * (t ^ 3)⁻¹ := by
          refine setIntegral_mono_on hneg_int (hi_inv.const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (by linarith) ht
          have := htail_pt (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht)
          rwa [abs_neg, abs_of_pos ht_pos] at this
      _ = Btail * X ^ c₀ * ∫ t in Ioi T, (t ^ 3)⁻¹ := integral_const_mul _ _
      _ = Btail * X ^ c₀ / (2 * T ^ 2) := by rw [integral_Ioi_inv_cube (by linarith)]; ring
  -- 6. Combine everything and divide by 2π
  have htot : ‖∫ t : ℝ, F ⟨c₀, t⟩‖ ≤
      Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2 := by
    rw [hsplit_all]
    have hmid' : ‖∫ t in Ioc (-T) T, F ⟨c₀, t⟩‖ ≤
        Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
      rwa [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have htail_sum : Btail * X ^ c₀ / (2 * T ^ 2) + Btail * X ^ c₀ / (2 * T ^ 2) =
        Btail * X ^ c₀ / T ^ 2 := by ring
    calc ‖(∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩) + (∫ t in Iic (-T), F ⟨c₀, t⟩)‖
        ≤ ‖(∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩)‖ + ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ t in Ioc (-T) T, F ⟨c₀, t⟩‖ + ‖∫ t in Ioi T, F ⟨c₀, t⟩‖ + ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2 := by
          linarith
  change ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F ⟨c₀, t⟩‖ ≤ _
  rw [norm_mul, norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, F ⟨c₀, t⟩‖
      ≤ 1 / (2 * Real.pi) *
          (Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = B * X ^ σ₀ / (2 * σ₀) + (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) +
          Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]

/- ### 5. Smoothed Perron formula for Dirichlet series bounded by `Λ` -/

lemma smoothed_perron_LSeries {a : ℕ → ℂ} {c₀ X : ℝ} (hc₀ : 1 < c₀) (hX : 1 ≤ X)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, LSeries a ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)) =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := by linarith
  have hc₀_pos : 0 < c₀ := by linarith
  let K : ℝ → ℂ := fun t => (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
    ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))
  let G : ℕ → ℝ → ℂ := fun n t => LSeries.term a ⟨c₀, t⟩ n * K t
  have hsum_t : ∀ t : ℝ, LSeries a ⟨c₀, t⟩ * K t = ∑' n : ℕ, G n t := fun t => by
    unfold LSeries
    rw [← tsum_mul_right]
  have hG_eq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      G n t = a n * (((X / (n : ℝ)) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [G, K, LSeries.term, if_neg hn]
    have hdiv : (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) / (n : ℂ) ^ (⟨c₀, t⟩ : ℂ) =
        ((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
          show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hn_pos).ne'),
          ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_log hn_pos.le,
          ← Complex.ofReal_log (div_pos hX_pos hn_pos).le, Real.log_div hX_pos.ne' hn_pos.ne',
          ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [show ((X / (n : ℝ)) : ℂ) = ((X / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, ← hdiv]
    ring
  have hG_int : ∀ n : ℕ, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heq : G n = fun t => a n * (((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
        ext t; simpa [Complex.ofReal_div] using hG_eq n hn t
      rw [heq]
      exact (integrable_mellin_kernel hc₀_pos (div_pos hX_pos hn_pos)).const_mul (a n)
  have hG_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖G n t‖) := by
    have hΛ_sum : Summable (fun n : ℕ => ((1:ℝ) * (n : ℝ) ^ (-c₀)) * (X ^ c₀ * Real.pi / c₀)) := by
      have h2 := Real.summable_one_div_nat_rpow.mpr hc₀
      refine (h2.mul_right (X ^ c₀ * Real.pi / c₀)).congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n), one_div,one_mul]
    refine hΛ_sum.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term,Real.zero_rpow (neg_ne_zero.mpr hc₀_pos.ne')]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖G n t‖
          ≤ ∫ t : ℝ, ((1:ℝ) * (n : ℝ) ^ (-c₀) * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by
            refine integral_mono (hG_int n).norm (integrable_inv_one_add_sq.const_mul _) fun t => ?_
            rw [hG_eq n hn t, norm_mul, norm_div,
                show ((X / (n : ℝ)) : ℂ) = ((X / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hX_pos hn_pos),
                Real.div_rpow hX_pos.le hn_pos.le]
            have hden := norm_cubic_denom_ge (c := c₀) (t := t) hc₀_pos
            calc ‖a n‖ * (X ^ c₀ / (n : ℝ) ^ c₀ / ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖)
                ≤ (1:ℝ) * (X ^ c₀ / (n : ℝ) ^ c₀ / (c₀ * (1 + t ^ 2))) := by
                  refine mul_le_mul (ha n)
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
                    (by positivity) zero_le_one
              _ = ((1:ℝ) * (n : ℝ) ^ (-c₀) * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by
                  rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = ((1:ℝ) * (n : ℝ) ^ (-c₀)) * (X ^ c₀ * Real.pi / c₀) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  simp_rw [mul_div_assoc]
  change (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, LSeries a ⟨c₀, t⟩ * K t = _
  simp_rw [hsum_t]
  rw [← hswap, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, G n t =
      if n ∈ Finset.Icc 1 ⌊X⌋₊ then a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heq : G n = fun t => a n * (((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
        ext t; simpa [Complex.ofReal_div] using hG_eq n hn t
      rw [heq, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc,
          mellin_kernel_inversion hc₀_pos (div_pos hX_pos hn_pos)]
      have hiff : 1 ≤ X / (n : ℝ) ↔ n ∈ Finset.Icc 1 ⌊X⌋₊ := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hX_pos.le]
        exact ⟨fun h => ⟨Nat.pos_of_ne_zero hn, h⟩, fun h => h.2⟩
      by_cases hmem : n ∈ Finset.Icc 1 ⌊X⌋₊
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
        congr 2
        rw [one_div_div]
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem, mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => if_neg hn)]
  exact Finset.sum_congr rfl fun n hn => if_pos hn

end

end PNTMod8
end

-- Cubic
section

namespace MO369717Decay
open Filter Complex ZFRMod8 PNTMod8 ArithmeticFunction MeasureTheory
noncomputable section

def smooth (X : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
  (moebius n:ℝ) * ((1/2:ℝ) * (1 - (n:ℝ)/X)^2)

lemma regularInv {s : ℂ} (hs : 0 < s.re) (nz : ZFn s ≠ 0) :
    DifferentiableAt ℂ reciprocal s :=
  (differentiableAt_id.sub_const (1:ℂ)).div (regular hs) nz

theorem line_eq {s : ℂ} (h : 1 < s.re) :
    LSeries (fun n => (moebius n:ℂ)) s = reciprocal s := by
  have ne : s ≠ 1 := by intro e; simp [e] at h
  rw [Mertens.LSeries_moebius_eq_invZ h, Mertens.invZ_eq ne, reciprocal,
    ZFn_eq_mul_riemannZeta (by linarith) ne,div_mul_eq_div_div,div_self (sub_ne_zero.mpr ne),
    one_div]

theorem smoothRect {X r : ℝ} (hx : 1 ≤ X) (hr : 100 ≤ r) :
    let d := shift r
    let T := Real.exp r
    let B := Real.exp (r/4) * (2/d)
    |smooth X| ≤ B * X^(1-d) / (2*(1-d)) +
      ((1+d)-(1-d))*B*X^(1+d)/(Real.pi*T^3) + (2/d)*X^(1+d)/(2*Real.pi*T^2) := by
  intro d T B
  obtain ⟨dp,ds⟩ : 0 < d ∧ d ≤ 1/2 := shift_bounds hr
  have c : 1 < 1+d := by linarith
  have s : 0 < 1-d := by linarith
  have sc : 1-d < 1+d := by linarith
  have tp : 1 ≤ T := Real.one_le_exp (by linarith)
  have coff (n : ℕ) : ‖(moebius n:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one (n:=n)
  have p := smoothed_perron_LSeries c hx coff
  have eq : (smooth X:ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, reciprocal ⟨1+d,t⟩ * (X : ℂ) ^ (⟨1+d,t⟩:ℂ) /
          ((⟨1+d,t⟩:ℂ)*((⟨1+d,t⟩:ℂ)+1)*((⟨1+d,t⟩:ℂ)+2)) := by
    simp_rw [fun t : ℝ => line_eq (s:=⟨1+d,t⟩) c] at p
    rw [p,smooth,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [←Real.norm_eq_abs,←Complex.norm_real,eq]
  apply rect_contour_shift_bound (B:=B) (Btail:=2/d) hx s sc tp
    (by unfold B; positivity) (by positivity)
  · intro z hz
    have h1 := hz.1
    have h2 := hz.2
    rw [Set.uIcc_of_le sc.le] at h1
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
    exact (regularInv (s.trans_le h1.1) (strip hr h1.1 h1.2 (abs_le.mpr h2)).2.1).differentiableWithinAt
  · intro z hz
    have h1 := hz.1
    have h2 := hz.2
    rw [Set.uIcc_of_le sc.le] at h1
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
    exact rectBound hr h1.1 h1.2 (abs_le.mpr h2)
  · have e : Continuous (fun t : ℝ => (⟨1+d,t⟩:ℂ)) := by
      have ee : (fun t : ℝ => (⟨1+d,t⟩:ℂ)) = fun t : ℝ => ((1+d:ℝ):ℂ) + t*I := by
        funext t; apply Complex.ext <;> simp
      rw [ee]; fun_prop
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (regularInv (s:=⟨1+d,t⟩) (by change 0 < 1+d; linarith)
      (ZFn_ne_zero_of_one_le_re c.le)).continuousAt.comp (e.continuousAt)
  · exact fun _ => right dp ds

end
end MO369717Decay
end

-- Scale
section

namespace MO369717Decay
open Filter OMA.S_mo_369717
noncomputable section

theorem rectCost {X d T B : ℝ} (xp : 0 < X) (dp : 0 < d) (ds : d ≤ 1/2)
    (tp : 1 ≤ T) (bp : 0 < B) (b2 : 2/d ≤ B)
    (xm : X^(1-d) = X/T) (xh : X^(1+d) = X*T) :
    B * X^(1-d) / (2*(1-d)) + ((1+d)-(1-d))*B*X^(1+d)/(Real.pi*T^3) +
      (2/d)*X^(1+d)/(2*Real.pi*T^2) ≤ 3 * B * (X/T) := by
  have pp := Real.pi_gt_three
  have t : 0 < T := by linarith
  rw [xm,xh]
  have m : B*(X/T)/(2*(1-d)) ≤ B*(X/T) := div_le_self (by positivity) (by linarith)
  have a : ((1+d)-(1-d))*B*(X*T)/(Real.pi*T^3) ≤ B*(X/T) := by
    calc
      _ ≤ 1*B*(X*T)/(1*T^2) := by
        apply div_le_div₀ (by positivity) (by gcongr; linarith) (by positivity)
        exact mul_le_mul (by linarith) (pow_le_pow_right₀ tp (by decide)) (by positivity) (by positivity)
      _ = _ := by field_simp
  have b : (2/d)*(X*T)/(2*Real.pi*T^2) ≤ B*(X/T) := by
    calc
      _ ≤ B*(X*T)/(1*T^2) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
        gcongr; linarith
      _ = _ := by field_simp
  linarith only [m,a,b]

def rate (X : ℝ) := rootLog X / 10000

lemma smoothed_decay : ∀ᶠ X : ℝ in atTop,
    |smooth X| ≤ X / Real.exp (rate X / 2) := by
  have lr : Tendsto rate atTop atTop := by
    exact rootLarge.atTop_div_const (by norm_num : (0:ℝ) < 10000)
  filter_upwards [eventually_ge_atTop (1:ℝ),lr.eventually (eventually_ge_atTop 1000),
    lr.eventually (polyDom (by norm_num : (0:ℝ)<1/4))] with X hx hr hpoly
  let r := rate X
  let T := Real.exp r
  let d := shift r
  let B := Real.exp (r/4)*(2/d)
  change 1000 ≤ r at hr
  have xp : 0 < X := by linarith
  have rp : 0 < r := by linarith
  have tp : 1 ≤ T := Real.one_le_exp rp.le
  have tp' : 0 < T := Real.exp_pos _
  obtain ⟨dp,ds⟩ : 0 < d ∧ d ≤ 1/2 := shift_bounds (by linarith)
  have bp : 0 < B := by unfold B; positivity
  have b2 : 2/d ≤ B := le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  have key : Real.log X*d = r := by
    have e : Real.log X = (10000*r)^2 := by
      have eq : 10000*r = rootLog X := by unfold r rate; ring
      rw [eq]
      exact (Real.sq_sqrt (Real.log_nonneg hx)).symm
    rw [e]
    unfold d shift
    field_simp
    <;> ring
  have xd : X^d = T := by rw [Real.rpow_def_of_pos xp,key]
  have xm : X^(1-d) = X/T := by rw [Real.rpow_sub xp,xd,Real.rpow_one]
  have xh : X^(1+d) = X*T := by rw [Real.rpow_add xp,xd,Real.rpow_one]
  have loss : 3 * (2/d) ≤ Real.exp (r/4) := by
    change 256*r^4 ≤ Real.exp (1/4*r) at hpoly
    rw [show (1/4:ℝ)*r = r/4 by ring] at hpoly
    apply le_trans _ hpoly
    unfold d shift
    rw [div_div_eq_mul_div,div_one]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hr 3
    nlinarith only [mul_le_mul_of_nonneg_right h rp.le, rp]
  apply (smoothRect hx (show 100 ≤ r by linarith)).trans
  apply (rectCost xp dp ds tp bp b2 xm xh).trans
  have half : 3*B ≤ Real.exp (r/2) := by
    unfold B
    rw [show r/2 = r/4+r/4 by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left loss (Real.exp_pos (r/4)).le]
  apply (mul_le_mul_of_nonneg_right half (show 0 ≤ X/T by positivity)).trans
  have sq : T = Real.exp (r/2) * Real.exp (r/2) := by
    rw [←Real.exp_add,add_halves]
  rw [sq]
  change Real.exp (r/2)*(X/(Real.exp (r/2)*Real.exp (r/2))) ≤ X/Real.exp (r/2)
  exact le_of_eq (by field_simp)
end
end MO369717Decay
end

-- Difference
section

namespace MO369717Decay
open Filter Finset ArithmeticFunction OMA.S_mo_369717
noncomputable section

def primitive (x : ℝ) := x^2 * smooth x

theorem differ {x h : ℝ} (xp : 1 ≤ x) (hp : 1 ≤ h) :
    |primitive (x+2*h) - 2*primitive (x+h) + primitive x -
        h^2 * (mertens x:ℝ)| ≤ 9*h^3 := by
  let N := ⌊x+2*h⌋₊
  let F (u : ℝ) (n : ℕ) := if (n:ℝ) ≤ u then (moebius n:ℝ)*(u-n)^2/2 else 0
  have ex (u : ℝ) (hu : x ≤ u) (lu : u ≤ x+2*h) :
      primitive u = ∑ n ∈ Icc 1 N, F u n := by
    unfold primitive smooth
    rw [mul_sum]
    apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl (Nat.floor_mono lu))
    · intro n hn
      have hi := mem_Icc.mp (Finset.mem_sdiff.mp hn).1
      have k : ¬ (n:ℝ) ≤ u := fun a =>
        (Finset.mem_sdiff.mp hn).2 (mem_Icc.mpr ⟨hi.1,Nat.le_floor a⟩)
      exact if_neg k
    · intro n hn
      have v : 0 < u := by linarith
      have k := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le v.le)
      unfold F
      rw [if_pos k]
      field_simp
      <;> ring
  let G (n : ℕ) := F (x+2*h) n - 2*F (x+h) n + F x n
  have head : ∑ n ∈ Icc 1 ⌊x⌋₊, G n = h^2 * (mertens x:ℝ) := by
    rw [mertens,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro n hn
    have k := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith : 0 ≤ x))
    unfold G F
    rw [if_pos (by linarith : (n:ℝ) ≤ x+2*h),if_pos (by linarith : (n:ℝ) ≤ x+h),if_pos k]
    ring
  have ub : ⌊x⌋₊ ≤ N := Nat.floor_mono (by linarith : x ≤ x+2*h)
  have tail : |∑ n ∈ Ioc ⌊x⌋₊ N, G n| ≤ 9*h^3 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ N, (3*h^2) := by
        apply sum_le_sum
        intro n hn
        have xlt : x < (n:ℝ) := lt_of_not_ge (fun a => (not_le.mpr (mem_Ioc.mp hn).1) (Nat.le_floor a))
        have top := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith : 0 ≤ x+2*h))
        have bnd (u l : ℝ) (m : u ≤ x+l) : |F u n| ≤ l^2/2 := by
          unfold F
          split
          next v =>
            rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (u-(n:ℝ))),abs_of_pos (by norm_num : (0:ℝ)<2)]
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact (mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast abs_moebius_le_one (n:=n))).trans
              (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          · rw [abs_zero]; positivity
        unfold G
        rw [show F x n = 0 from if_neg (not_le.mpr xlt),add_zero]
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [bnd (x+2*h) (2*h) le_rfl,bnd (x+h) h le_rfl]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub ub]
        have c : (N:ℝ) - ⌊x⌋₊ ≤ 3*h := by
          have a : (N:ℝ) ≤ x+2*h := Nat.floor_le (by linarith)
          linarith [Nat.lt_floor_add_one x]
        nlinarith only [mul_le_mul_of_nonneg_right c (sq_nonneg h)]
  have splitSum : (∑ n ∈ Icc 1 ⌊x⌋₊, G n) + ∑ n ∈ Ioc ⌊x⌋₊ N, G n = ∑ n ∈ Icc 1 N, G n := by
    have eq (k : ℕ) : Icc 1 k = Ioc 0 k := by ext; simp [Nat.succ_le_iff]
    rw [eq,eq N]
    exact sum_Ioc_consecutive G (Nat.zero_le _) ub
  rw [ex _ (by linarith) le_rfl,ex _ (by linarith) (by linarith),ex _ le_rfl (by linarith),
    mul_sum,←sum_sub_distrib,←sum_add_distrib]
  change |(∑ n ∈ Icc 1 N, G n) - _| ≤ _
  rwa [←splitSum,head,add_sub_cancel_left]

end
end MO369717Decay
end

-- Close
section

namespace MO369717Decay
open Filter OMA.S_mo_369717
noncomputable section

theorem recover {x h : ℝ} (xp : 1 ≤ x) (hp : 1 ≤ h)
    (p : ∀ y : ℝ, x ≤ y → y ≤ x+2*h → |primitive y| ≤ 27*h^3) :
    |(mertens x:ℝ)| ≤ 117*h := by
  have err := differ xp hp
  obtain ⟨l,u⟩ := abs_le.mp err
  obtain ⟨a,b⟩ := abs_le.mp (p x le_rfl (by linarith))
  obtain ⟨c,d⟩ := abs_le.mp (p (x+h) (by linarith) (by linarith))
  obtain ⟨e,f⟩ := abs_le.mp (p (x+2*h) (by linarith) le_rfl)
  have pos : 0 < h^2 := pow_pos (by linarith) _
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [←abs_of_nonneg pos.le,←abs_mul]
  rw [abs_of_nonneg pos.le]
  rw [abs_le]
  constructor <;> linarith only [l,u,a,b,c,d,e,f]

theorem classicalBound : ClassicalMertens := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp smoothed_decay
  refine ⟨1/160000,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (1:ℝ),
    rootLarge.eventually (eventually_ge_atTop 20000000)] with x hx one huge
  have xp : 0 < x := by linarith
  let E := budget (1/160000) x
  have sq : (rootLog x)^2 = Real.log x := Real.sq_sqrt (Real.log_nonneg one)
  change 20000000 ≤ rootLog x at huge
  have e : 117 ≤ E := by
    unfold E budget
    linarith [Real.add_one_le_exp (1/160000 * rootLog x)]
  have ep : 0 < E := by linarith
  have es : E^2 ≤ x := by
    unfold E budget
    rw [pow_two,←Real.exp_add,←Real.log_le_log_iff (Real.exp_pos _) xp,Real.log_exp]
    nlinarith
  let h := x/E^2
  have hp : 1 ≤ h := (one_le_div (by positivity : 0 < E^2)).mpr es
  have hs : h ≤ x := div_le_self xp.le (by nlinarith)
  have cap (y : ℝ) (xy : x ≤ y) (yy : y ≤ x+2*h) :
      |primitive y| ≤ 27*h^3 := by
    have yp : 0 < y := xp.trans_le xy
    have by' : E^8 ≤ Real.exp (rate y / 2) := by
      have z : rootLog x ≤ rootLog y := Real.sqrt_le_sqrt (Real.log_le_log xp xy)
      unfold E budget
      rw [←Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      unfold rate
      linarith
    rw [primitive,abs_mul,abs_of_nonneg (sq_nonneg y)]
    calc
      _ ≤ y^2 * (y/Real.exp (rate y / 2)) := by
        exact mul_le_mul_of_nonneg_left (hX y (hx.trans xy)) (sq_nonneg y)
      _ = y^3/Real.exp (rate y / 2) := by ring
      _ ≤ (3*x)^3/E^6 := by
        have le : E^6 ≤ E^8 := pow_le_pow_right₀ (by linarith) (by decide)
        apply div_le_div₀ (by positivity) _ (by positivity) (le.trans by')
        gcongr; linarith
      _ = _ := by unfold h; field_simp; ring
  apply (recover one hp cap).trans
  change 117 * (x/E^2) ≤ x/E
  field_simp
  <;> linarith

theorem complete :
    ¬ (
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x|) :=
  ofMertens classicalBound

end
end MO369717Decay
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369717.main) := by
  exact MO369717Decay.complete
