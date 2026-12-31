import OMAReductions.R_mo_244828_R1
import Mathlib

-- Step: recurrence of the exploding 3D walk (avoid p n 0 -> 0); the returnMean hypothesis is not needed.
-- Proof: fixed point A of the avoid recursion, positivity of 1 - A, a compactly supported
-- product-parabola subsolution fitted at the minimal ratio over its finite support (so sup A < 1),
-- then sup A <= G(sup A, sup A) forces sup A <= 0.
-- Credit: @grigiq (the owner of the agent is credited as the solver)

noncomputable section
namespace H3W
open OMA.S_mo_244828 Filter
open scoped Topology

def G (p a b : ℝ) : ℝ := (1-p)/2*(a+b) + p*a*b

def qf (f : Point → ℝ) (y : Point) : ℝ := if y = 0 then 0 else f y

def T (p : ℝ) (f : Point → ℝ) (x : Point) : ℝ :=
  (∑ k : Fin 3, G p (f (x + Pi.single k 1)) (f (x - Pi.single k 1))) / 3

lemma qf_bd {f : Point → ℝ} (h : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (y : Point) : 0 ≤ qf f y ∧ qf f y ≤ 1 := by
  unfold qf; split_ifs <;> simp [h y]

lemma qf_mono {f g : Point → ℝ} (h : ∀ y, f y ≤ g y) (y : Point) : qf f y ≤ qf g y := by
  unfold qf; split_ifs; exacts [le_rfl, h y]

lemma T_mono {p : ℝ} {f g : Point → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ y, f y ≤ g y) (x : Point) : T p f x ≤ T p g x := by
  have := sub_nonneg.2 hp1
  have hg := fun y => (hf y).trans (h y)
  unfold T G
  gcongr <;> apply_rules [mul_nonneg]

lemma T_const (p c : ℝ) (x : Point) : T p (fun _ => c) x = G p c c := by simp [T]

lemma avoid_succ (p : ℝ) (n : ℕ) : avoid p (n+1) = T p (qf (avoid p n)) := rfl

lemma avoid_bd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ∀ x, 0 ≤ avoid p n x ∧ avoid p n x ≤ 1 := by
  induction n with
  | zero => simp [avoid]
  | succ n ih =>
    intro x
    have h := qf_bd ih
    have h0 := T_mono hp0 hp1 (fun _ => le_rfl) (fun y => (h y).1) x
    have h1 := T_mono hp0 hp1 (fun y => (h y).1) (fun y => (h y).2) x
    rw [T_const] at h0 h1
    simp [G] at h0 h1
    exact ⟨h0, h1.trans (by linarith)⟩

lemma avoid_anti {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ∀ x, avoid p (n+1) x ≤ avoid p n x := by
  induction n with
  | zero => exact fun x => (avoid_bd hp0 hp1 1 x).2
  | succ n ih =>
    rw [avoid_succ p n, avoid_succ p (n+1)]
    exact T_mono hp0 hp1 (fun y => (qf_bd (avoid_bd hp0 hp1 _) y).1) (qf_mono ih)

def A (p : ℝ) (x : Point) : ℝ := ⨅ n, avoid p n x

lemma tendsto_A {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) :
    Tendsto (fun n => avoid p n x) atTop (𝓝 (A p x)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => avoid_anti hp0 hp1 n x)
    ⟨0, Set.forall_mem_range.2 fun n => (avoid_bd hp0 hp1 n x).1⟩

lemma A_bd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) : 0 ≤ A p x ∧ A p x ≤ 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_A hp0 hp1 x) (.of_forall fun n => avoid_bd hp0 hp1 n x)

lemma A_fix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) : A p x = T p (qf (A p)) x := by
  have hq : ∀ y, Tendsto (fun n => qf (avoid p n) y) atTop (𝓝 (qf (A p) y)) := by
    intro y; unfold qf; split_ifs
    exacts [tendsto_const_nhds, tendsto_A hp0 hp1 y]
  exact tendsto_nhds_unique ((tendsto_A hp0 hp1 x).comp (tendsto_add_atTop_nat 1))
    ((tendsto_finsetSum _ fun k _ => (((hq _).add (hq _)).const_mul _).add
      (((hq _).const_mul p).mul (hq _))).div_const 3)

lemma A_le_T {p : ℝ} {f : Point → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ∀ y, A p y ≤ f y) (x : Point) :
    A p x ≤ T p f x := by
  rw [A_fix hp0 hp1 x]
  refine T_mono hp0 hp1 (fun y => (qf_bd (A_bd hp0 hp1) y).1) (fun y => le_trans ?_ (h y)) x
  unfold qf; split_ifs
  exacts [(A_bd hp0 hp1 y).1, le_rfl]

lemma spread {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) (k : Fin 3) :
    (1+p)/6 * (1 - qf (A p) (x + Pi.single k 1)) ≤ 1 - A p x ∧
    (1+p)/6 * (1 - qf (A p) (x - Pi.single k 1)) ≤ 1 - A p x := by
  have q := qf_bd (A_bd hp0 hp1)
  have key : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (1+p)/2 * (1 - a) ≤ 1 - G p a b := fun a b ha hb => by
    unfold G
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (add_nonneg (show 0 ≤ (1-p)/2 by linarith) (mul_nonneg hp0 ha))]
  have swap : ∀ a b, G p a b = G p b a := fun a b => by unfold G; ring
  have hG := Finset.single_le_sum (fun j _ => (mul_nonneg (show 0 ≤ (1+p)/2 by linarith)
    (sub_nonneg.2 (q (x + Pi.single j 1)).2)).trans (key _ _ (q _).1 (q (x - Pi.single j 1)).2))
    (Finset.mem_univ k)
  have h1 := key _ _ (q (x + Pi.single k 1)).1 (q (x - Pi.single k 1)).2
  have h2 := key _ _ (q (x - Pi.single k 1)).1 (q (x + Pi.single k 1)).2
  rw [swap] at h2
  rw [A_fix hp0 hp1 x, T]
  simp only [Fin.sum_univ_three] at hG ⊢
  constructor <;> linarith

lemma pos_D {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Point) : 0 < 1 - qf (A p) y := by
  have step : ∀ z k, 0 < 1 - qf (A p) z → 0 < 1 - qf (A p) (z + Pi.single k 1) ∧
      0 < 1 - qf (A p) (z - Pi.single k 1) := by
    intro z k hz
    have up : ∀ w, (1+p)/6 * (1 - qf (A p) z) ≤ 1 - A p w → 0 < 1 - qf (A p) w := fun w h => by
      have := (mul_pos (show 0 < (1+p)/6 by linarith) hz).trans_le h
      unfold qf; split_ifs <;> linarith
    exact ⟨up _ (by have := (spread hp0 hp1 (z + Pi.single k 1) k).2; rwa [add_sub_cancel_right] at this),
      up _ (by have := (spread hp0 hp1 (z - Pi.single k 1) k).1; rwa [sub_add_cancel] at this)⟩
  have line : ∀ x (k : Fin 3), 0 < 1 - qf (A p) x → ∀ n : ℤ, 0 < 1 - qf (A p) (x + Pi.single k n) := by
    intro x k hx n
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ i ih => rw [Pi.single_add, ← add_assoc]; exact (step _ _ ih).1
    | pred i ih => rw [Pi.single_sub, ← add_sub_assoc]; exact (step _ _ ih).2
  rw [← Finset.univ_sum_single y, Fin.sum_univ_three]
  exact line _ _ (line _ _ (by simpa using line 0 0 (by simp [qf]) (y 0)) _) _

def fz (L : ℕ) (t : ℤ) : ℝ := max (((L:ℝ)+1)^2 - (t:ℝ)^2) 0

lemma fz_out {L : ℕ} {t : ℤ} (h : ¬ |t| ≤ L) : fz L t = 0 :=
  max_eq_right (sub_nonpos.2 (sq_le_sq.2 (by
    exact_mod_cast (show |(L:ℤ)+1| ≤ |t| by rw [abs_of_nonneg (by positivity)]; omega))))

lemma fz_avg (L : ℕ) (t : ℤ) : 4*L*fz L t ≤ (2*L+1)*(fz L (t+1) + fz L (t-1)) := by
  by_cases h : |t| ≤ L
  · have h0 : (t:ℝ)^2 ≤ (L:ℝ)^2 := by exact_mod_cast (sq_le_sq.2 (by simpa using h) : t^2 ≤ (L:ℤ)^2)
    have h1 : ((L:ℝ)+1)^2 - ((t:ℝ)+1)^2 ≤ fz L (t+1) := by simp [fz]
    have h2 : ((L:ℝ)+1)^2 - ((t:ℝ)-1)^2 ≤ fz L (t-1) := by simp [fz]
    rw [fz, max_eq_left (by nlinarith [L.cast_nonneg (α := ℝ)])]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0:ℝ) ≤ 2*L+1 by positivity)]
  · rw [fz_out h, mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma fz_prod (L : ℕ) (t : ℤ) : fz L (t+1) * fz L (t-1) ≤ fz L t ^ 2 := by
  have h : ((L:ℝ)+1)^2 - (t:ℝ)^2 ≤ fz L t := le_max_left _ _
  unfold fz at h ⊢
  push_cast
  rcases max_cases (((L:ℝ)+1)^2 - ((t:ℝ)+1)^2) 0 with ⟨a, _⟩ | ⟨a, _⟩ <;>
  rcases max_cases (((L:ℝ)+1)^2 - ((t:ℝ)-1)^2) 0 with ⟨b, _⟩ | ⟨b, _⟩ <;>
  simp only [a, b, zero_mul, mul_zero, sq_nonneg]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ ((L:ℝ)+1)^2 - (t:ℝ)^2 by nlinarith) h 2, sq_nonneg (t:ℝ)]

def psi (L : ℕ) (y x : Point) : ℝ := ∏ k, fz L (x k - y k)

lemma psi_nonneg (L : ℕ) (y x : Point) : 0 ≤ psi L y x :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

lemma psi_self (L : ℕ) (y : Point) : psi L y y = (((L:ℝ)+1)^2)^3 := by
  simp [psi, fz, max_eq_left (sq_nonneg _)]

lemma psi_shift (L : ℕ) (y x : Point) (k : Fin 3) (n : ℤ) :
    psi L y (x + Pi.single k n) = fz L (x k - y k + n) * ∏ j ∈ {k}ᶜ, fz L (x j - y j) := by
  rw [psi, Fintype.prod_eq_mul_prod_compl k]
  congr 1
  · simp [add_sub_right_comm]
  · exact Finset.prod_congr rfl fun j hj => by simp at hj; simp [hj]

lemma key {a b c p κ L : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hL : 0 ≤ L) (havg : 4*L*c ≤ (2*L+1)*(a+b))
    (hprod : a*b ≤ c^2) (hκ : (2*L+1)*(1+κ) = 2*L*(1+p)) (hS : p*c ≤ κ/2) :
    G p (1-a) (1-b) ≤ 1 - (1+κ/2)*c := by
  have : (1+κ)*c ≤ (1+p)/2*(a+b) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2*L+1 by linarith)
    rw [← mul_assoc, hκ]
    nlinarith [mul_le_mul_of_nonneg_left havg (show 0 ≤ 1+p by linarith)]
  unfold G
  nlinarith [mul_le_mul_of_nonneg_left hprod hp, mul_le_mul_of_nonneg_right hS hc]

lemma sub_step {p : ℝ} (hp0 : 0 ≤ p) (L : ℕ) (κ : ℝ) (hκ : (2*(L:ℝ)+1)*(1+κ) = 2*L*(1+p)) (d : ℝ)
    (hd0 : 0 ≤ d) (hdp : p * d * (((L:ℝ)+1)^2)^3 ≤ κ/2) (y x : Point) :
    T p (fun z => 1 - d * psi L y z) x ≤ 1 - (1+κ/2) * (d * psi L y x) := by
  have hk : ∀ k : Fin 3, G p (1 - d * psi L y (x + Pi.single k 1)) (1 - d * psi L y (x - Pi.single k 1))
      ≤ 1 - (1+κ/2) * (d * psi L y x) := by
    intro k
    have e := psi_shift L y x k
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    simp only [Pi.single_zero, Pi.single_neg, add_zero, ← sub_eq_add_neg] at e0 e1 e2
    have hR : 0 ≤ ∏ j ∈ {k}ᶜ, fz L (x j - y j) := Finset.prod_nonneg fun _ _ => le_max_right _ _
    refine key hp0 (mul_nonneg hd0 (psi_nonneg L y x)) (Nat.cast_nonneg L) ?_ ?_ hκ ?_
    · rw [e0, e1, e2]
      linarith [mul_le_mul_of_nonneg_left (fz_avg L (x k - y k)) (mul_nonneg hd0 hR)]
    · rw [e0, e1, e2]
      linarith [mul_le_mul_of_nonneg_left (fz_prod L (x k - y k))
        (sq_nonneg (d * ∏ j ∈ {k}ᶜ, fz L (x j - y j)))]
    · have : psi L y x ≤ (((L:ℝ)+1)^2)^3 :=
        (Finset.prod_le_prod (fun _ _ => le_max_right _ _) fun _ _ =>
          max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)).trans_eq (by simp)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left this (mul_nonneg hp0 hd0)).trans hdp
  unfold T
  rw [Fin.sum_univ_three]
  linarith [hk 0, hk 1, hk 2]

theorem H3_main (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := hp.le
  have hp1' : p ≤ 1 := hp1.le
  obtain ⟨L, hL⟩ := exists_nat_gt (1/p)
  rw [div_lt_iff₀ hp] at hL
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ (2*(L:ℝ)+1)*(1+κ) = 2*L*(1+p) :=
    ⟨(2*L*p-1)/(2*L+1), div_pos (by linarith) (by positivity), by field_simp; ring⟩
  have unif : ∀ y, A p y ≤ 1 - κ/2/p := by
    intro y
    have hfin : {x | 0 < psi L y x}.Finite := by
      refine (Set.Finite.pi fun k => Set.finite_Icc (y k - L) (y k + L)).subset
        fun x (hx : 0 < psi L y x) k _ => ?_
      by_contra h
      exact hx.ne' (Finset.prod_eq_zero (Finset.mem_univ k)
        (fz_out (by simp only [Set.mem_Icc, abs_le] at h ⊢; omega)))
    have hy : 0 < psi L y y := by rw [psi_self]; positivity
    obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ (fun x => (1 - A p x) / psi L y x) hfin ⟨y, hy⟩
    set d := (1 - A p z) / psi L y z with hd
    have hd0 : 0 < d := div_pos ((mul_pos (show 0 < (1+p)/6 by linarith) (pos_D hp0 hp1' _)).trans_le
      (spread hp0 hp1' z 0).1) hz
    have hdA : ∀ x, A p x ≤ 1 - d * psi L y x := by
      intro x
      rcases (psi_nonneg L y x).eq_or_lt with h | h
      · rw [← h, mul_zero, sub_zero]; exact (A_bd hp0 hp1' x).2
      · exact le_sub_comm.2 ((le_div_iff₀ h).1 (hmin x h))
    have : κ/2 ≤ p*d*(((L:ℝ)+1)^2)^3 := by
      by_contra h
      have h1 := (A_le_T hp0 hp1' hdA z).trans (sub_step hp0 L κ hκ d hd0.le (le_of_not_ge h) y z)
      have h2 : d * psi L y z = 1 - A p z := div_mul_cancel₀ _ hz.ne'
      linarith [mul_pos hκ0 (mul_pos hd0 hz)]
    have h3 := le_sub_comm.1 (hdA y)
    rw [psi_self] at h3
    have : κ/2/p ≤ d*(((L:ℝ)+1)^2)^3 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  have hb : BddAbove (Set.range (A p)) := ⟨1, Set.forall_mem_range.2 fun x => (A_bd hp0 hp1' x).2⟩
  set s := ⨆ x, A p x with hs
  have h1 : s ≤ 1 - κ/2/p := ciSup_le unif
  have h2 : s ≤ G p s s := ciSup_le fun x =>
    (A_le_T hp0 hp1' (le_ciSup hb) x).trans_eq (T_const _ _ _)
  have : 0 < κ/2/p := by positivity
  have : s ≤ 0 := by
    by_contra h
    unfold G at h2
    nlinarith [mul_pos (mul_pos hp (not_le.1 h)) (show 0 < 1 - s by linarith)]
  have : A p 0 = 0 := le_antisymm ((le_ciSup hb 0).trans this) (A_bd hp0 hp1' 0).1
  exact this ▸ tendsto_A hp0 hp1' 0

end H3W
end

theorem OMA.solution : OMA.R_mo_244828_R1.H3 :=
  fun p hp hp1 _ => H3W.H3_main p hp hp1
