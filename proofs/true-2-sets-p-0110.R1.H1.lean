import OMAReductions.R_true_2_sets_p_0110_R1
import Mathlib

-- Credit: @bigdegenenergy
/-
Binary linear codes give the finite blocks. Let C be a set of 0-1 vectors of
length k = 128 D cut out by 16 D parity checks, any two of them at distance at
least D. Put C into the integers with weights N/M_i for distinct primes M_i.
A proper d-cube in C has d disjoint directions of weight at least D, so d < 129.
The indicator of C is an average of sign characters, so the L1 norm of its
trigonometric sum is at most (sqrt 2 * 15/16)^k, much less than sqrt |C|.
Hoelder then makes every moment above the second one large.
-/

namespace OMA.P_true_2_sets_p_0110_R1_H1
open Finset
open OMA.S_true_2_sets_p_0110 (trig)

theorem cubic (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1+z‖ ≤ Real.sqrt 2 * (15/16 + (35/64*z - z^2/16 + z^3/64).re) := by
  have h1 : z.re^2 + z.im^2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hc : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hc' : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have h2 : (35/64*z - z^2/16 + z^3/64).re
      = 35/64*z.re - (z.re^2 - z.im^2)/16 + (z.re^3 - 3*z.re*z.im^2)/64 := by
    have e : (35/64*z - z^2/16 + z^3/64) =
      ((35/64:ℝ):ℂ)*z - ((1/16:ℝ):ℂ)*(z*z) + ((1/64:ℝ):ℂ)*(z*z*z) := by push_cast; ring
    rw [e]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h3 : z.im^2 = 1 - z.re^2 := by linarith
  rw [h2, h3]
  set c := z.re
  have h4 : 15/16 + (35/64*c - (c^2 - (1-c^2))/16 + (c^3 - 3*c*(1-c^2))/64) = 1 + c/2 - c^2/8 + c^3/16 := by ring
  rw [h4]
  have h5 : 0 ≤ 1 + c/2 - c^2/8 + c^3/16 := by nlinarith [sq_nonneg c, sq_nonneg (c+1), mul_nonneg (by linarith : 0 ≤ 1+c) (sq_nonneg c)]
  have h6 : ‖1+z‖^2 = 2*(1+c) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [h6, mul_pow, Real.sq_sqrt (by norm_num)]
  have h7 : (1 + c/2 - c^2/8 + c^3/16)^2 - (1+c) = c^4*(20 - 4*c + c^2)/256 := by ring
  have h8 : 0 ≤ c^4*(20 - 4*c + c^2)/256 := by
    have : 0 ≤ 20 - 4*c + c^2 := by nlinarith
    positivity
  linarith

theorem avg_one {M : ℕ} (hM : 4 ≤ M) {ω : ℂ} (hω : IsPrimitiveRoot ω M) {ε : ℂ} (he : ‖ε‖ = 1) :
    ∑ t ∈ range M, ‖1 + ε*ω^t‖ ≤ (M:ℝ)*(Real.sqrt 2 * (15/16)) := by
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hs (r : ℕ) (h0 : 0 < r) (h4 : r < 4) : ∑ t ∈ range M, (ε*ω^t)^r = 0 := by
    have h1 : ω^r ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0.ne' (by omega)
    have h2 : ∀ t, (ε*ω^t)^r = ε^r*(ω^r)^t := fun t => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t r]
    simp_rw [h2]
    rw [← mul_sum, geom_sum_eq h1, ← pow_mul, mul_comm r M, pow_mul, hω.pow_eq_one]
    simp
  calc _ ≤ ∑ t ∈ range M, Real.sqrt 2 * (15/16 + (35/64*(ε*ω^t) - (ε*ω^t)^2/16 + (ε*ω^t)^3/64).re) :=
        sum_le_sum fun t _ => cubic _ (by rw [norm_mul, norm_pow, he, hn]; simp)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← Complex.re_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp only [← sum_div]
      have a1 := hs 1 (by norm_num) (by norm_num)
      simp only [pow_one] at a1
      rw [a1, hs 2 (by norm_num) (by norm_num), hs 3 (by norm_num) (by norm_num)]
      simp
      ring

theorem range_zmod (N : ℕ) [NeZero N] (f : ℕ → ℝ) : ∑ t ∈ range N, f t = ∑ x : ZMod N, f x.val := by
  refine sum_nbij' (fun t => (t : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro x _; exact mem_range.mpr x.val_lt
  · intro t ht; exact ZMod.val_cast_of_lt (mem_range.mp ht)
  · intro x _; simp
  · intro t ht; rw [ZMod.val_cast_of_lt (mem_range.mp ht)]

theorem crt {k : ℕ} (M : Fin k → ℕ) (hp : ∀ i, 0 < M i) (hM : Pairwise (Function.onFun Nat.Coprime M))
    (g : Fin k → ℕ → ℝ) (hg : ∀ i t, g i (t % M i) = g i t) :
    ∑ t ∈ range (∏ i, M i), ∏ i, g i t = ∏ i, ∑ t ∈ range (M i), g i t := by
  have : ∀ i, NeZero (M i) := fun i => ⟨(hp i).ne'⟩
  have : NeZero (∏ i, M i) := ⟨(prod_pos fun i _ => hp i).ne'⟩
  rw [range_zmod]
  simp_rw [fun i => range_zmod (M i) (g i)]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (ZMod.prodEquivPi M hM).toEquiv _ _ ?_
  intro x
  refine prod_congr rfl fun i _ => ?_
  have h1 : (ZMod.prodEquivPi M hM) x i = ((x.val : ℕ) : ZMod (M i)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]; rfl
  show g i x.val = g i ((ZMod.prodEquivPi M hM) x i).val
  rw [h1, ZMod.val_natCast, hg]

def sg {k : ℕ} (y S : Finset (Fin k)) : ℤ := ∏ i, if i ∈ S ∧ i ∈ y then -1 else 1

theorem sg_or {k : ℕ} (y S : Finset (Fin k)) : sg y S = 1 ∨ sg y S = -1 := by
  unfold sg
  refine prod_induction _ (fun a : ℤ => a = 1 ∨ a = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl|rfl) (rfl|rfl) <;> simp
  · intro i _; split <;> simp

theorem sg_diff {k : ℕ} (y S S' : Finset (Fin k)) : sg y (symmDiff S S') = sg y S * sg y S' := by
  unfold sg
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> by_cases h3 : i ∈ y <;> simp [mem_symmDiff, h1, h2, h3]

theorem sg_sum {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) : ∑ y : Finset (Fin k), sg y S = 0 := by
  have h := prod_one_add (s := (univ : Finset (Fin k))) (f := fun i => if i ∈ S then (-1:ℤ) else 1)
  obtain ⟨j, hj⟩ := hS
  rw [prod_eq_zero (mem_univ j) (by simp [hj]), powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun y _ => ?_
  unfold sg
  rw [← prod_ite_mem_eq y]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ y <;> simp [h1, h2]

theorem halve {k : ℕ} (B : Finset (Finset (Fin k))) (hB : ∀ S ∈ B, S.Nonempty) :
    ∃ y, 2*(B.filter (fun S => sg y S = 1)).card ≤ B.card := by
  by_contra h
  push Not at h
  have h1 : ∀ y : Finset (Fin k), (0:ℤ) < ∑ S ∈ B, sg y S := by
    intro y
    have e : ∑ S ∈ B, sg y S = 2*((B.filter (fun S => sg y S = 1)).card : ℤ) - B.card := by
      rw [card_filter, card_eq_sum_ones]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      rcases sg_or y S with h|h <;> simp [h]
    have := h y
    rw [e]; omega
  have h2 : 0 < ∑ y : Finset (Fin k), ∑ S ∈ B, sg y S := sum_pos (fun y _ => h1 y) ⟨∅, mem_univ _⟩
  rw [sum_comm, sum_eq_zero (fun S hS => sg_sum (hB S hS))] at h2
  exact lt_irrefl _ h2

theorem low_count (D : ℕ) (hD : 0 < D) :
    ((univ : Finset (Finset (Fin (128*D)))).filter (fun S => S.card < D)).card < 2^(16*D) := by
  have h : ∑ S : Finset (Fin (128*D)), (1/32:ℝ)^S.card = (1+1/32)^(128*D) := by
    have h := prod_one_add (s := (univ : Finset (Fin (128*D)))) (f := fun _ => (1/32:ℝ))
    simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ] at h
    exact h.symm
  set L := (univ : Finset (Finset (Fin (128*D)))).filter (fun S => S.card < D)
  have h1 : (L.card:ℝ)*(1/32)^D ≤ (1+1/32)^(128*D) := by
    rw [← h, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hS).2.le
  have h2 : ((1+1/32:ℝ)^128*32)^D < (2^16)^D := pow_lt_pow_left₀ (by norm_num) (by positivity) hD.ne'
  have h3 : (L.card:ℝ) ≤ ((1+1/32:ℝ)^128*32)^D := by
    rw [mul_pow, ← pow_mul]
    have : (L.card:ℝ) = (L.card:ℝ)*(1/32)^D*32^D := by rw [mul_assoc, ← mul_pow]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 := h3.trans_lt h2
  rw [← pow_mul] at h4
  exact_mod_cast h4

/-- grid function of a family -/
noncomputable def FF {k : ℕ} (C : Finset (Finset (Fin k))) (z : ℕ → Fin k → ℂ) (ε : Fin k → ℂ) (t : ℕ) : ℂ :=
  ∑ S ∈ C, ∏ i ∈ S, (ε i * z t i)

theorem flip_prod {k : ℕ} (y S : Finset (Fin k)) (ε z : Fin k → ℂ) :
    ∏ i ∈ S, ((if i ∈ y then -ε i else ε i) * z i) = (sg y S : ℂ) * ∏ i ∈ S, (ε i * z i) := by
  unfold sg
  rw [← prod_ite_mem_eq S, ← prod_ite_mem_eq S (fun i => ε i * z i), Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ y <;> simp [h1, h2]

theorem codes {k N D : ℕ} (z : ℕ → Fin k → ℂ) (W : ℝ)
    (h0 : ∀ ε : Fin k → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) → ∑ t ∈ range N, ‖FF univ z ε t‖ ≤ W) (m : ℕ) :
    ∃ C B : Finset (Finset (Fin k)),
      (∀ ε : Fin k → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) → ∑ t ∈ range N, ‖FF C z ε t‖ ≤ W) ∧
      2^k ≤ 2^m*C.card ∧ (∀ S ∈ B, S.Nonempty) ∧
      2^m*B.card ≤ ((univ : Finset (Finset (Fin k))).filter (fun S => S.card < D)).card ∧
      ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → (symmDiff S S').card < D → symmDiff S S' ∈ B := by
  induction m with
  | zero =>
    refine ⟨univ, univ.filter (fun S => S.card < D ∧ S.Nonempty), h0, by simp, ?_, ?_, ?_⟩
    · intro S hS; exact (mem_filter.mp hS).2.2
    · rw [pow_zero, one_mul]
      exact card_le_card fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩
    · intro S _ S' _ hn hc
      refine mem_filter.mpr ⟨mem_univ _, hc, ?_⟩
      rw [nonempty_iff_ne_empty]
      intro h
      exact hn (symmDiff_eq_bot.mp h)
  | succ m ih =>
    obtain ⟨C, B, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨y, hy⟩ := halve B h3
    have hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ C.card ≤ 2*(C.filter (fun S => sg y S = s)).card := by
      have e : C.card = (C.filter (fun S => sg y S = 1)).card + (C.filter (fun S => sg y S = -1)).card := by
        rw [← card_filter_add_card_filter_not (s := C) (fun S => sg y S = 1)]
        congr 2
        refine filter_congr fun S _ => ?_
        rcases sg_or y S with h|h <;> simp [h]
      by_cases h : (C.filter (fun S => sg y S = 1)).card ≤ (C.filter (fun S => sg y S = -1)).card
      · exact ⟨-1, Or.inr rfl, by omega⟩
      · exact ⟨1, Or.inl rfl, by omega⟩
    obtain ⟨s, hs, hc⟩ := hs
    refine ⟨C.filter (fun S => sg y S = s), B.filter (fun S => sg y S = 1), ?_, ?_, ?_, ?_, ?_⟩
    · intro ε he
      have key (t) : FF (C.filter (fun S => sg y S = s)) z ε t
          = (1/2:ℂ)*(FF C z ε t + s*FF C z (fun i => if i ∈ y then -ε i else ε i) t) := by
        unfold FF
        simp_rw [flip_prod]
        rw [sum_filter, mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rcases sg_or y S with h|h <;> rcases hs with rfl|rfl <;> simp [h] <;> ring
      have hs' : ‖(s:ℂ)‖ = 1 := by rcases hs with rfl|rfl <;> simp
      have a := h1 ε he
      have b := h1 (fun i => if i ∈ y then -ε i else ε i) (by
        intro i; split
        · rcases he i with h|h <;> simp [h]
        · exact he i)
      calc _ ≤ ∑ t ∈ range N, (1/2:ℝ)*(‖FF C z ε t‖ + ‖FF C z (fun i => if i ∈ y then -ε i else ε i) t‖) := by
            refine sum_le_sum fun t _ => ?_
            rw [key, norm_mul]
            have : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
            rw [this]
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
            rw [norm_mul, hs', one_mul]
        _ ≤ W := by rw [← mul_sum, sum_add_distrib]; linarith
    · calc _ ≤ 2^m*C.card := h2
        _ ≤ 2^m*(2*(C.filter (fun S => sg y S = s)).card) := Nat.mul_le_mul_left _ hc
        _ = _ := by ring
    · intro S hS; exact h3 S (mem_filter.mp hS).1
    · calc _ = 2^m*(2*(B.filter (fun S => sg y S = 1)).card) := by ring
        _ ≤ 2^m*B.card := Nat.mul_le_mul_left _ hy
        _ ≤ _ := h4
    · intro S hS S' hS' hn hd
      have a := mem_filter.mp hS
      have b := mem_filter.mp hS'
      refine mem_filter.mpr ⟨h5 S a.1 S' b.1 hn hd, ?_⟩
      rw [sg_diff, a.2, b.2]
      rcases hs with rfl|rfl <;> norm_num

theorem indep {k : ℕ} (M w : Fin k → ℕ) (hw : ∀ i, Nat.Coprime (M i) (w i)) (hd : ∀ i j, i ≠ j → M j ∣ w i)
    (h3 : ∀ i, 3 ≤ M i) (c : Fin k → ℤ) (hc : ∀ i, |c i| ≤ 2) (h : ∑ i, c i * (w i : ℤ) = 0) : ∀ i, c i = 0 := by
  intro j
  have h1 : ((M j : ℕ):ℤ) ∣ c j * w j := by
    rw [← add_sum_erase _ _ (mem_univ j)] at h
    have h2 : ((M j : ℕ):ℤ) ∣ ∑ i ∈ univ.erase j, c i * (w i : ℤ) :=
      dvd_sum fun i hi => Dvd.dvd.mul_left (by exact_mod_cast hd i j (ne_of_mem_erase hi)) _
    rw [eq_neg_of_add_eq_zero_left h]
    exact h2.neg_right
  have h2 : ((M j : ℕ):ℤ) ∣ c j := (Nat.isCoprime_iff_coprime.mpr (hw j)).dvd_of_dvd_mul_right h1
  refine Int.eq_zero_of_abs_lt_dvd h2 ?_
  have := h3 j
  have := hc j
  omega

/-- value of a finset -/
def wval {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) : ℤ := ∑ i ∈ S, (w i : ℤ)

theorem wval_ind {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) :
    wval w S = ∑ i, (if i ∈ S then (1:ℤ) else 0) * (w i : ℤ) := by
  unfold wval; simp [ite_mul, sum_ite_mem]

theorem wval_quad {k : ℕ} (M w : Fin k → ℕ) (hw : ∀ i, Nat.Coprime (M i) (w i)) (hd : ∀ i j, i ≠ j → M j ∣ w i)
    (h3 : ∀ i, 3 ≤ M i) (P Q R S : Finset (Fin k)) (h : wval w P + wval w Q = wval w R + wval w S) (i : Fin k) :
    (if i ∈ P then (1:ℤ) else 0) + (if i ∈ Q then 1 else 0) = (if i ∈ R then 1 else 0) + (if i ∈ S then 1 else 0) := by
  have := indep M w hw hd h3 (fun i => (if i ∈ P then (1:ℤ) else 0) + (if i ∈ Q then 1 else 0)
      - (if i ∈ R then 1 else 0) - (if i ∈ S then 1 else 0)) (by
        intro i; rw [abs_le]; constructor <;> split_ifs <;> norm_num) (by
        simp only [wval_ind] at h
        simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
        linarith) i
  linarith

theorem wval_inj {k : ℕ} (M w : Fin k → ℕ) (hw : ∀ i, Nat.Coprime (M i) (w i)) (hd : ∀ i j, i ≠ j → M j ∣ w i)
    (h3 : ∀ i, 3 ≤ M i) : Function.Injective (wval w) := by
  intro P R h
  ext i
  have := wval_quad M w hw hd h3 P ∅ R ∅ (by rw [h]) i
  by_cases h1 : i ∈ P <;> by_cases h2 : i ∈ R <;> simp_all

theorem depth {k D d : ℕ} (hk : k < d*D) (M w : Fin k → ℕ) (hw : ∀ i, Nat.Coprime (M i) (w i))
    (hd : ∀ i j, i ≠ j → M j ∣ w i) (h3 : ∀ i, 3 ≤ M i) (C : Finset (Finset (Fin k)))
    (hC : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → D ≤ (symmDiff S S').card)
    (V : ℕ → Finset ℤ) (h0 : V 0 = C.image (wval w))
    (hV : ∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) : V d = ∅ := by
  by_contra hne
  obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr hne
  choose! h hh hs _ using hV
  have mono (j) : ∀ i, i ≤ j → j ≤ d → V j ⊆ V i := by
    induction j with
    | zero => intro i hi _; rw [Nat.le_zero.mp hi]
    | succ j ih =>
      intro i hi hj
      rcases Nat.lt_or_ge i (j+1) with h1|h1
      · exact fun x hx => ih i (by omega) (by omega) (hs j (by omega) x hx).1
      · rw [le_antisymm hi h1]
  have lift (x) (hx : x ∈ V 0) : ∃ S ∈ C, wval w S = x := by rw [h0] at hx; exact mem_image.mp hx
  obtain ⟨S, hS, hSn⟩ := lift n (mono d 0 (by omega) le_rfl hn)
  have one (i) (hi : i < d) : n + h i ∈ V i := (hs i hi n (mono d (i+1) (by omega) le_rfl hn)).2
  have ex (i) (hi : i < d) : ∃ P ∈ C, wval w P = n + h i := lift _ (mono i 0 (by omega) (by omega) (one i hi))
  choose! P hP hPn using ex
  have big (i) (hi : i < d) : D ≤ (symmDiff S (P i)).card := by
    refine hC S hS _ (hP i hi) ?_
    intro e
    have := hPn i hi
    rw [← e, hSn] at this
    exact hh i hi (by linarith)
  have dis (i j) (hi : i < j) (hj : j < d) : Disjoint (symmDiff S (P i)) (symmDiff S (P j)) := by
    have h1 : n + h j ∈ V (i+1) := mono j (i+1) (by omega) (by omega) (one j hj)
    obtain ⟨Q, _, hQn⟩ := lift _ (mono i 0 (by omega) (by omega) (hs i (by omega) _ h1).2)
    have h2 := wval_quad M w hw hd h3 S Q (P i) (P j) (by
      rw [hSn, hQn, hPn i (by omega), hPn j hj]; ring)
    rw [disjoint_left]
    intro c hc hc'
    have h3 := h2 c
    rw [mem_symmDiff] at hc hc'
    by_cases a1 : c ∈ S <;> by_cases a2 : c ∈ P i <;> by_cases a3 : c ∈ P j <;> by_cases a4 : c ∈ Q <;> simp_all
  have h1 : ((range d).biUnion (fun i => symmDiff S (P i))).card = ∑ i ∈ range d, (symmDiff S (P i)).card := by
    refine card_biUnion fun i hi j hj hij => ?_
    rcases lt_or_gt_of_ne hij with h|h
    · exact dis i j h (mem_range.mp hj)
    · exact (dis j i h (mem_range.mp hi)).symm
  have h2 : d*D ≤ ∑ i ∈ range d, (symmDiff S (P i)).card := by
    rw [← smul_eq_mul, ← card_range d, ← sum_const, card_range]
    exact sum_le_sum fun i hi => big i (mem_range.mp hi)
  have h3 := card_le_univ ((range d).biUnion (fun i => symmDiff S (P i)))
  rw [Fintype.card_fin, h1] at h3
  omega

theorem point_ineq {x B s : ℝ} (hx : 0 ≤ x) (hB : 0 < B) (hs : 0 < s) :
    B^s*x^2 ≤ B^s*(B*x) + x^(2+s) := by
  have hb : 0 < B^s := Real.rpow_pos_of_pos hB s
  rcases le_total x B with h|h
  · have h1 : x^2 ≤ B*x := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    have h3 : 0 ≤ x^(2+s) := Real.rpow_nonneg hx _
    linarith
  · have hx' : 0 < x := hB.trans_le h
    have h1 : B^s ≤ x^s := Real.rpow_le_rpow hB.le h hs.le
    have h2 : x^(2+s) = x^s*x^2 := by
      rw [Real.rpow_add hx', mul_comm]; norm_cast
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    have h4 : 0 ≤ B^s*(B*x) := by positivity
    linarith

theorem bad_code
    (parseval : ∀ {N : ℕ}, 0 < N → ∀ {T : Finset ℤ}, (∀ n ∈ T, 2*|(n:ℝ)| < N) → ∀ a : ℤ → ℂ,
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^2) = (N:ℝ)*(∑ n ∈ T, ‖a n‖ ^ 2))
    (D : ℕ) (hD : 0 < D) :
    ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ, (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < 129 → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V 129 = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧
        (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^2) = N ∧
        (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖) ≤ N*(3/4)^D := by
  obtain ⟨k, hk⟩ : ∃ k, k = 128*D := ⟨_, rfl⟩
  have hk0 : 0 < k := by omega
  let M : Fin k → ℕ := fun i => Nat.nth Nat.Prime (4*k+4+i)
  have hMp (i) : (M i).Prime := Nat.prime_nth_prime _
  have hMl (i) : 4*k+4 ≤ M i := by
    have := Nat.add_two_le_nth_prime (4*k+4+(i:ℕ))
    show 4*k+4 ≤ Nat.nth Nat.Prime (4*k+4+i)
    omega
  have hMi : Function.Injective M := by
    intro i j h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    exact Fin.ext (by omega)
  have hMc : Pairwise (Function.onFun Nat.Coprime M) := fun i j h =>
    (Nat.coprime_primes (hMp i) (hMp j)).mpr (hMi.ne h)
  obtain ⟨N, hNdef⟩ : ∃ N, N = ∏ i, M i := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact prod_pos fun i _ => (hMp i).pos
  let w : Fin k → ℕ := fun i => ∏ j ∈ univ.erase i, M j
  have hMw (i) : M i * w i = N := by rw [hNdef]; exact mul_prod_erase _ _ (mem_univ i)
  have hw (i) : Nat.Coprime (M i) (w i) := Nat.Coprime.prod_right fun j hj => hMc (ne_of_mem_erase hj).symm
  have hd (i j) (h : i ≠ j) : M j ∣ w i := dvd_prod_of_mem M (mem_erase.mpr ⟨h.symm, mem_univ _⟩)
  have h3 (i) : 3 ≤ M i := by have := hMl i; omega
  let ω : Fin k → ℂ := fun i => Complex.exp (2*Real.pi*Complex.I/(M i))
  have hω (i) : IsPrimitiveRoot (ω i) (M i) := Complex.isPrimitiveRoot_exp _ (hMp i).ne_zero
  let z : ℕ → Fin k → ℂ := fun t i => ω i^t
  have h0 : ∀ ε : Fin k → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ∑ t ∈ range N, ‖FF univ z ε t‖ ≤ (N:ℝ)*(Real.sqrt 2*(15/16))^k := by
    intro ε he
    have e (t) : ‖FF univ z ε t‖ = ∏ i, ‖1+ε i*ω i^t‖ := by
      rw [← norm_prod, prod_one_add, powerset_univ]; rfl
    simp_rw [e]
    rw [hNdef, crt M (fun i => (hMp i).pos) hMc (fun i t => ‖1+ε i*ω i^t‖)
      (fun i t => by rw [← pow_eq_pow_mod t (hω i).pow_eq_one])]
    have h1 : ∏ i, ∑ t ∈ range (M i), ‖1+ε i*ω i^t‖ ≤ ∏ i : Fin k, ((M i:ℝ)*(Real.sqrt 2*(15/16))) := by
      refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
      refine avg_one (by have := hMl i; omega) (hω i) ?_
      rcases he i with h|h <;> simp [h]
    refine h1.trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod]
  obtain ⟨C, B, c1, c2, c3, c4, c5⟩ := codes (D := D) z _ h0 (16*D)
  have hlow : ((univ : Finset (Finset (Fin k))).filter (fun S => S.card < D)).card < 2^(16*D) := by
    subst hk; exact low_count D hD
  have hB : B = ∅ := by
    rw [← card_eq_zero]
    by_contra h
    have h1 : 2^(16*D)*1 ≤ 2^(16*D)*B.card := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    omega
  have hC : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → D ≤ (symmDiff S S').card := by
    intro S hS S' hS' hn
    by_contra h
    have := c5 S hS S' hS' hn (by omega)
    rw [hB] at this
    exact notMem_empty _ this
  have hCp : 0 < C.card := by
    rcases Nat.eq_zero_or_pos C.card with h|h
    · rw [h, mul_zero] at c2
      exact absurd c2 (Nat.two_pow_pos k).not_ge
    · exact h
  have hCr : (0:ℝ) < C.card := by exact_mod_cast hCp
  have inj := wval_inj M w hw hd h3
  have small : ∀ n ∈ C.image (wval w), 2*|(n:ℝ)| < N := by
    intro n hn
    obtain ⟨S, _, rfl⟩ := mem_image.mp hn
    have h1 : 0 ≤ wval w S := sum_nonneg fun _ _ => Int.natCast_nonneg _
    have h2 : wval w S ≤ ∑ i, (w i:ℤ) := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Int.natCast_nonneg _
    have h4 : (4*k:ℤ)*∑ i, (w i:ℤ) ≤ k*N := by
      rw [mul_sum]
      calc _ ≤ ∑ i : Fin k, (N:ℤ) := by
            refine sum_le_sum fun i _ => ?_
            rw [← hMw i]
            push_cast
            exact mul_le_mul_of_nonneg_right (by have := hMl i; omega) (Int.natCast_nonneg _)
        _ = _ := by simp
    have h5 : 4*∑ i, (w i:ℤ) ≤ N := by
      have : (0:ℤ) < k := by exact_mod_cast hk0
      refine le_of_mul_le_mul_left ?_ this
      linarith
    have h6 : 2*|wval w S| < (N:ℤ) := by rw [abs_of_nonneg h1]; omega
    exact_mod_cast h6
  let c : ℝ := 1/Real.sqrt C.card
  have hc : 0 < c := by positivity
  have hc2 : c^2 = 1/C.card := by
    show (1/Real.sqrt C.card)^2 = _
    rw [div_pow, Real.sq_sqrt hCr.le, one_pow]
  have tr (t : ℕ) : trig (C.image (wval w)) (fun _ => (c:ℂ)) ((t:ℝ)/N) = c*FF C z (fun _ => 1) t := by
    unfold trig FF
    rw [sum_image (fun _ _ _ _ h => inj h), ← mul_sum]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    simp only [one_mul]
    show _ = ∏ i ∈ S, (Complex.exp (2*Real.pi*Complex.I/(M i)))^t
    simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum]
    congr 1
    unfold wval
    push_cast
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hM0 : (M i:ℂ) ≠ 0 := by exact_mod_cast (hMp i).ne_zero
    have hw0 : (w i:ℂ) ≠ 0 := by
      intro h
      have h' : w i = 0 := by exact_mod_cast h
      have := hMw i
      rw [h', mul_zero] at this
      omega
    have : (N:ℂ) = M i*w i := by exact_mod_cast (hMw i).symm
    rw [this]
    field_simp
  have norm1 : ∑ n ∈ C.image (wval w), ‖(c:ℂ)‖^2 = 1 := by
    rw [sum_const, card_image_of_injective _ inj, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc2]
    field_simp
  refine ⟨N, hN, C.image (wval w), small, ?_, fun _ => (c:ℂ), norm1, ?_, ?_⟩
  · exact fun V h hV => depth (by omega) M w hw hd h3 C hC V h hV
  · rw [parseval hN small, norm1, mul_one]
  · simp_rw [tr, norm_mul]
    rw [← mul_sum, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have h1 := mul_le_mul_of_nonneg_left (c1 (fun _ => 1) fun _ => Or.inl rfl) hc.le
    refine h1.trans ?_
    have h2 : c*(Real.sqrt 2*(15/16))^k ≤ (3/4)^D := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h4 : (2:ℝ)^k ≤ 2^(16*D)*C.card := by exact_mod_cast c2
      have h5 : (1:ℝ)/C.card*2^k ≤ 2^(16*D) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCr]; exact h4
      have h6 : ((Real.sqrt 2*(15/16))^k)^2 = 2^k*(225/256)^k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num), ← mul_pow]
        norm_num
      rw [mul_pow, hc2, h6, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
      rw [hk, pow_mul, pow_mul, ← mul_pow, ← pow_mul, mul_comm D 2, pow_mul (3/4:ℝ) 2 D]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    calc _ = (N:ℝ)*(c*(Real.sqrt 2*(15/16))^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

theorem depth_moments
    (parseval : ∀ {N : ℕ}, 0 < N → ∀ {T : Finset ℤ}, (∀ n ∈ T, 2*|(n:ℝ)| < N) → ∀ a : ℤ → ℂ,
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^2) = (N:ℝ)*(∑ n ∈ T, ‖a n‖ ^ 2)) :
    ∃ d : ℕ, ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
  refine ⟨129, fun j A hA => ?_⟩
  let B : ℝ := (2*A+1)^(j+1)
  have hB : 0 < B := by positivity
  have hBs : B^(1/((j:ℝ)+1)) = 2*A+1 := by
    have := Real.pow_rpow_inv_natCast (x := 2*A+1) (by linarith) (Nat.succ_ne_zero j)
    rw [one_div]
    push_cast at this
    exact this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(2*B) by positivity) (show (3/4:ℝ) < 1 by norm_num)
  obtain ⟨N, hN, T, ht, hT, a, ha, h2, h1⟩ := bad_code parseval (n+1) (by omega)
  refine ⟨N, hN, T, ht, hT, a, ha.le, ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h3 := sum_le_sum fun (k : ℕ) (_ : k ∈ range N) =>
    point_ineq (norm_nonneg (trig T a ((k:ℝ)/N))) hB (show (0:ℝ) < 1/((j:ℝ)+1) by positivity)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h2, hBs] at h3
  have h4 : B*(∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖) ≤ N/2 := by
    have h5 : (3/4:ℝ)^(n+1) ≤ 1/(2*B) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans hn.le
    calc _ ≤ B*(N*(1/(2*B))) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h5 hNr.le)) hB.le
      _ = _ := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*A+1 by linarith)
  nlinarith

end OMA.P_true_2_sets_p_0110_R1_H1

theorem OMA.solution : OMA.R_true_2_sets_p_0110_R1.H1 :=
  OMA.R_true_2_sets_p_0110_R1.H1_iff_depth.mpr
    (OMA.P_true_2_sets_p_0110_R1_H1.depth_moments
      (fun hn _ ht a => OMA.R_true_2_sets_p_0110_R1.LBlock.grid_parseval hn ht a))
