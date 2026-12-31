import OMAStatements.S_oeis_a177356

/-!
# A dyadic family of terminating bases and a reduction to adjacent checkpoints

For T = 2^m ≥ 8, start u₀ = 1 and set uⱼ₊₁ = −(j+1)uⱼ/2 + floor(uⱼ/2).
Then −2u_T = 2k+1 with k positive, and at base b = Tk all seeds started
before modulus 2b are zero at modulus 2b+T. The proof tracks an exact
rational formula for the intermediate remainders and proves that each is
inside the required interval. The last remainder is a multiple of 2k+1.

The initial four examples and the binary-carry denominator argument are
due to Woomou. See the two linked project notes and
https://gist.github.com/Woomou/bd015c49e6c836761e1e24b81372810a .
-/
-- uses note #1709812
-- uses note #1714146

namespace OMA.R_oeis_a177356_R3

theorem growth_supplies (u : ℕ → ℚ) (hz : u 0 = 1)
    (hu : ∀ j, u (j+1) = -((j:ℚ)+1)*u j/2 + (⌊u j/2⌋:ℤ)) {T : ℕ} (hT : 8 ≤ T) (he : Even T) :
    1 < u (T - 1) ∧ ∀ j < T, |u j| ≤ u (T - 1) := by
  have start0 : u 0 = 1 := hz

  have start1 : u 1 = -1 / 2 := by
    rw [show 1 = 0 + 1 by decide, hu, start0]
    norm_num

  have start2 : u 2 = -1 / 2 := by
    rw [show 2 = 1 + 1 by decide, hu, start1]
    norm_num

  have start3 : u 3 = -1 / 4 := by
    rw [show 3 = 2 + 1 by decide, hu, start2]
    norm_num

  have start4 : u 4 = -1 / 2 := by
    rw [show 4 = 3 + 1 by decide, hu, start3]
    norm_num

  have start5 : u 5 = 1 / 4 := by
    rw [show 5 = 4 + 1 by decide, hu, start4]
    norm_num

  have start6 : u 6 = -3 / 4 := by
    rw [show 6 = 5 + 1 by decide, hu, start5]
    norm_num

  have u_seven : u 7 = 13 / 8 := by
    rw [show 7 = 6 + 1 by decide, hu, start6]
    norm_num

  have u_step_fract (j : ℕ) :
      u (j + 1) = -(j : ℚ) * u j / 2 - Int.fract (u j / 2) := by
    rw [hu, Int.fract]
    ring

  have up_from_negative {j : ℕ} (hj : 7 ≤ j) (h : u j ≤ -1) :
      |u j| + 1 ≤ u (j + 1) := by
    have hJ : (7 : ℚ) ≤ j := by exact_mod_cast hj
    rw [u_step_fract, abs_of_nonpos (by linarith : u j ≤ 0)]
    have hf := Int.fract_lt_one (u j / 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ -u j by linarith)]

  have down_from_positive {j : ℕ} (hj : 7 ≤ j) (h : 1 ≤ u j) :
      u (j + 1) ≤ -(u j + 1) := by
    have hJ : (7 : ℚ) ≤ j := by exact_mod_cast hj
    rw [u_step_fract]
    have hf := Int.fract_nonneg (u j / 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ u j by linarith)]

  have odd_peaks (k : ℕ) :
      1 + (k : ℚ) < u (7 + 2 * k) ∧ ∀ j ≤ 7 + 2 * k, |u j| ≤ u (7 + 2 * k) := by
    induction k with
    | zero =>
      norm_num only [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, add_zero]
      constructor
      · rw [u_seven]; norm_num
      · intro j hj
        interval_cases j <;> norm_num [start0, start1, start2, start3, start4, start5, start6, u_seven]
    | succ k ih =>
      obtain ⟨hpos, hprev⟩ := ih
      let m := 7 + 2 * k
      change 1 + (k : ℚ) < u m at hpos
      change ∀ j ≤ m, |u j| ≤ u m at hprev
      have hn : 7 ≤ m := by dsimp [m]; omega
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg _
      have h1 := down_from_positive hn (by linarith)
      have h2 := up_from_negative (show 7 ≤ m + 1 by omega) (by linarith)
      have hn1 : u (m + 1) ≤ 0 := by linarith
      rw [abs_of_nonpos hn1] at h2
      rw [show 7 + 2 * (k + 1) = m + 1 + 1 by dsimp [m]; omega]
      constructor
      · push_cast; linarith
      · intro j hj
        rcases le_or_gt j m with hjm | hjm
        · exact (hprev j hjm).trans (by linarith)
        · have hj' : j = m + 1 ∨ j = m + 1 + 1 := by omega
          rcases hj' with rfl | rfl
          · rw [abs_of_nonpos hn1]; linarith
          · rw [abs_of_nonneg (by linarith : 0 ≤ u (m + 1 + 1))]

  obtain ⟨r, hr⟩ := he
  have hidx : 7 + 2 * (r - 4) = T - 1 := by omega
  obtain ⟨h, hmax⟩ := odd_peaks (r - 4)
  rw [hidx] at h hmax
  exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) (r - 4)], fun j hj => hmax j (by omega)⟩

/-- Binary carries and odd scaled coordinates follow the argument in Woomou's
RumorBinaryDenominator.lean (gist bd015c49e6c836761e1e24b81372810a). -/
theorem dyadic_supplies (u : ℕ → ℚ) (hz : u 0 = 1)
    (hu : ∀ j, u (j+1) = -((j:ℚ)+1)*u j/2 + (⌊u j/2⌋:ℤ)) (m : ℕ) :
    (∀ j < 2^m, ∃ a : ℤ, ((2^m:ℕ):ℚ)*u j = a ∧ ∀ k : ℤ, u j ≠ 2*(k:ℚ)) ∧
    (∀ j < 2^m-1, ∃ a : ℤ, ((2^m:ℕ):ℚ)*u j/2 = a) ∧
    (∃ a : ℤ, Odd a ∧ ((2^m:ℕ):ℚ)*u (2^m-1) = a) ∧
    (∃ A : ℤ, Odd A ∧ -2*u (2^m) = A) := by
  let wt (n : ℕ) : ℕ := n.bitIndices.length
  have wt0 : wt 0 = 0 := by simp [wt]
  have wt_even (k : ℕ) : wt (2*k) = wt k := by simp [wt]
  have wt_odd (k : ℕ) : wt (2*k+1) = wt k+1 := by simp [wt]
  have carry (j : ℕ) : ∃ d r : ℕ,
      wt (j+1) = d+1 ∧ (j+1) * 2^d = (2*r+1) * 2^(wt j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he | ho
      · let k := j/2
        have h : j = 2*k := he
        refine ⟨wt k, k, ?_, ?_⟩ <;> conv_lhs => rw [h]
        · exact wt_odd k
        · rw [h, wt_even]
      · let k := j/2
        have h : j = 2*k+1 := ho
        have hs : j+1 = 2*(k+1) := by omega
        obtain ⟨d,r,hd,hr⟩ := ih k (by omega)
        refine ⟨d,r,hs ▸ (wt_even _).trans hd, ?_⟩
        calc
          (j + 1) * 2^d = 2 * ((k+1)*2^d) := by rw [hs]; ring
          _ = 2 * ((2*r+1)*2^(wt k)) := by rw [hr]
          _ = (2*r+1) * 2^(wt j) := by
            conv_rhs => rw [h, wt_odd, pow_succ]
            ring

  have odd_scaled (j : ℕ) :
      ∃ t : ℤ, (2:ℚ)^(wt j)*u j = ((2*t+1:ℤ):ℚ) := by
    induction j with
    | zero => exact ⟨0, by norm_num [wt0,hz]⟩
    | succ j ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨d,r,hd,hr⟩ := carry j
      have hc := congrArg (fun n : ℕ => (n:ℚ)) hr
      push_cast at hc
      refine ⟨(2:ℤ)^d * ⌊u j/2⌋ - (r*(2*t+1)+t+1), ?_⟩
      calc
        (2:ℚ)^(wt (j+1))*u (j+1) =
            -(((j:ℚ)+1)*2^d)*u j + 2*(2^d * (⌊u j/2⌋:ℤ)) := by
              rw [hu, hd, pow_succ]; ring
        _ = -(2*(r:ℚ)+1)*((2:ℚ)^(wt j)*u j) + 2*(2^d * (⌊u j/2⌋:ℤ)) := by
              rw [hc]; ring
        _ = _ := by rw [ht]; push_cast; ring

  have weight_bound (m j : ℕ) (hj : j < 2^m) :
      wt j ≤ m ∧ (wt j = m ↔ j+1 = 2^m) := by
    induction m generalizing j with
    | zero =>
      have h : j=0 := by simpa using hj
      simp [h,wt0]
    | succ m ih =>
      rw [pow_succ] at hj ⊢
      let k := j/2
      have hk : k < 2^m := by dsimp [k]; omega
      obtain ⟨hlt,heq⟩ := ih k hk
      rcases (show j=2*k ∨ j=2*k+1 by dsimp [k]; omega) with h | h
      · have hw : wt j = wt k := by conv_lhs => rw [h,wt_even]
        omega
      · have hw : wt j = wt k+1 := by conv_lhs => rw [h,wt_odd]
        omega

  have weight_pow (m : ℕ) : wt (2^m) = 1 := by
    induction m with
    | zero => simpa [wt0] using wt_odd 0
    | succ m ih => rw [pow_succ, mul_comm, wt_even, ih]

  have dyadic_grid {m j : ℕ} (hj : j < 2^m) :
      ∃ a : ℤ, ((2^m:ℕ):ℚ)*u j = a ∧ ∀ k : ℤ, u j ≠ 2*(k:ℚ) := by
    obtain ⟨t,ht⟩ := odd_scaled j
    have hw := (weight_bound m j hj).1
    let d := m-wt j
    have hd : m=d+wt j := by dsimp [d]; omega
    refine ⟨(2:ℤ)^d*(2*t+1), ?_, ?_⟩
    · push_cast
      conv_lhs => rw [hd,pow_add,mul_assoc,ht]
      push_cast
      ring
    · intro k hk
      rw [hk] at ht
      have contra : 2*((2:ℤ)^(wt j)*k)=2*t+1 := by
        exact_mod_cast (show 2*((2:ℚ)^(wt j)*(k:ℚ))=((2*t+1:ℤ):ℚ) by
          calc
            _ = 2^(wt j)*(2*(k:ℚ)) := by ring
            _ = _ := ht)
      omega

  have dyadic_half {m j : ℕ} (hj : j < 2^m-1) :
      ∃ a : ℤ, ((2^m:ℕ):ℚ)*u j/2 = a := by
    obtain ⟨t,ht⟩ := odd_scaled j
    obtain ⟨hw,he⟩ := weight_bound m j (by omega)
    let d := m - wt j - 1
    have hd : m = (d + wt j) + 1 := by dsimp [d]; omega
    refine ⟨(2:ℤ)^d*(2*t+1), ?_⟩
    push_cast
    conv_lhs => rw [hd,pow_succ,pow_add]
    calc
      _ = (2:ℚ)^d * ((2:ℚ)^(wt j)*u j) := by ring
      _ = _ := by rw [ht]; push_cast; ring

  have dyadic_last (m : ℕ) :
      ∃ a : ℤ, Odd a ∧ ((2^m:ℕ):ℚ)*u (2^m-1) = a := by
    have hp : 0 < 2^m := by positivity
    have hw := (weight_bound m (2^m-1) (by omega)).2.mpr (by omega)
    obtain ⟨t,ht⟩ := odd_scaled (2^m-1)
    refine ⟨2*t+1, ⟨t,rfl⟩, ?_⟩
    rw [hw] at ht
    simpa using ht

  have dyadic_endpoint (m : ℕ) :
      ∃ A : ℤ, Odd A ∧ -2*u (2^m) = A := by
    obtain ⟨t,ht⟩ := odd_scaled (2^m)
    rw [weight_pow, pow_one] at ht
    refine ⟨-(2*t+1), ⟨-t-1, by ring⟩, ?_⟩
    push_cast at ht ⊢
    linarith

  exact ⟨fun _ hj => dyadic_grid hj, fun _ hj => dyadic_half hj, dyadic_last m, dyadic_endpoint m⟩


open OMA.S_oeis_a177356

theorem remainder_of_split {a M : ℕ} {z : ℚ} {q : ℤ}
    (hM : 0 < M) (hz : 0 ≤ z) (hzt : z < M)
    (he : (a : ℚ) = M * (q : ℚ) + z) : ((a % M : ℕ) : ℚ) = z := by
  have hr : ((a % M : ℕ) : ℚ) < M := by exact_mod_cast Nat.mod_lt a hM
  have hn : 0 ≤ ((a % M : ℕ) : ℚ) := by positivity
  have H : ((a % M : ℕ) : ℚ) + M * ((a / M : ℕ) : ℚ) = a := by
    exact_mod_cast Nat.mod_add_div a M
  have hp : (0 : ℚ) < M := by exact_mod_cast hM
  let D : ℕ := a / M
  change ((a % M : ℕ) : ℚ) + M * (D : ℚ) = a at H
  rcases lt_trichotomy q (D : ℤ) with h | h | h
  · have hh : (q : ℚ) + 1 ≤ (D : ℚ) := by
      simpa using (Int.cast_le (R:=ℚ)).2 (show q + 1 ≤ (D : ℤ) by omega)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]
  · have hh : (q : ℚ) = (D : ℚ) := by simpa using congrArg (fun x : ℤ => (x:ℚ)) h
    rw [hh] at he
    linarith
  · have hh : (D : ℚ) + 1 ≤ (q : ℚ) := by
      simpa using (Int.cast_le (R:=ℚ)).2 (show (D : ℤ) + 1 ≤ q by omega)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

theorem residue_gap {w : ℕ → ℚ} {j T : ℕ} (hT : 0 < T)
    (hgrid : ∃ a : ℤ, (T : ℚ) * w j = a ∧ ∀ k : ℤ, w j ≠ 2 * (k : ℚ)) :
    1 ≤ (T : ℚ) * (w j - 2 * (⌊w j / 2⌋ : ℤ)) ∧ 1 ≤ (T : ℚ) * (2 - (w j - 2 * (⌊w j / 2⌋ : ℤ))) := by
  obtain ⟨a, ha, hne⟩ := hgrid
  let k := ⌊w j / 2⌋
  have h1 : (k : ℚ) ≤ w j / 2 := Int.floor_le _
  have h2 : w j / 2 < (k : ℚ) + 1 := Int.lt_floor_add_one _
  have h3 := hne k
  have h4 : 0 < (w j - 2 * (⌊w j / 2⌋ : ℤ)) := by change 0 < w j - 2 * (k : ℚ); grind
  have h5 : (w j - 2 * (⌊w j / 2⌋ : ℤ)) < 2 := by change w j - 2 * (k : ℚ) < 2; linarith
  have hp : (0 : ℚ) < T := by exact_mod_cast hT
  have e : (T : ℚ) * (w j - 2 * (⌊w j / 2⌋ : ℤ)) = ((a - 2 * (T : ℤ) * k : ℤ) : ℚ) := by
    change (T : ℚ) * (w j - 2 * (k : ℚ)) = _
    push_cast
    linear_combination ha
  have e' : (T : ℚ) * (2 - (w j - 2 * (⌊w j / 2⌋ : ℤ))) =
      ((2 * (T : ℤ) - (a - 2 * (T : ℤ) * k) : ℤ) : ℚ) := by
    push_cast at e ⊢
    linear_combination -e
  constructor
  · have h := mul_pos hp h4
    rw [e] at h ⊢
    exact_mod_cast (show 1 ≤ a - 2 * (T : ℤ) * k by exact_mod_cast (show (0:ℤ) < _ from by exact_mod_cast h))
  · have h := mul_pos hp (sub_pos.mpr h5)
    rw [e'] at h ⊢
    exact_mod_cast (show 1 ≤ 2 * (T : ℤ) - (a - 2 * (T : ℤ) * k) by exact_mod_cast (show (0:ℤ) < _ from by exact_mod_cast h))

set_option maxHeartbeats 1200000 in
/-- The diagonal orbit at level 2b dies within T steps when the auxiliary
rational sequence meets the dyadic grid, growth, and parity conditions below. -/
theorem checkpoint_of_grid (w : ℕ → ℚ) (T k : ℕ) (hT : 8 ≤ T)
    (hw0 : w 0 = 1)
    (hw : ∀ j, w (j+1) = -((j : ℚ)+1)*w j/2 + (⌊w j/2⌋ : ℤ))
    (hend : -2 * w T = 2 * (k : ℚ) + 1)
    (hg : 1 < w (T-1) ∧ ∀ j < T, |w j| ≤ w (T-1))
    (grid : ∀ j < T, ∃ a : ℤ, (T : ℚ) * w j = a ∧ ∀ l : ℤ, w j ≠ 2 * (l : ℚ))
    (half : ∀ j < T-1, ∃ a : ℤ, (T : ℚ) * w j / 2 = a)
    (last : ∃ a : ℤ, Odd a ∧ (T : ℚ) * w (T-1) = a) :
    rumorSeq (T*k) (2*(T*k)) (T*k) T = 0 := by
  let candidate (w : ℕ → ℚ) (b j : ℕ) : ℚ :=
    b * w j - (2 * (b : ℚ) + j) * (⌊w j / 2⌋ : ℤ)
  let residue (w : ℕ → ℚ) (j : ℕ) : ℚ := w j - 2 * (⌊w j / 2⌋ : ℤ)
  let b := T*k
  let s := T-1
  let A : ℚ := 2*(k:ℚ)+1
  have hs : s+1 = T := by dsimp [s]; omega
  have hs' : (s:ℚ)+1 = T := by exact_mod_cast hs
  have hTp : (0 : ℚ) < T := by exact_mod_cast (show 0<T by omega)
  have hsp : (0 : ℚ) < s := by exact_mod_cast (show 0<s by omega)
  have bDef : (b:ℚ) = (T:ℚ)*k := by simp [b]
  have hM : 2*(b:ℚ)+T = (T:ℚ)*A := by dsimp [A]; rw [bDef]; ring
  have gap := residue_gap (w:=w) (show 0<T by omega) (grid s (by omega))
  change 1 ≤ (T:ℚ)*residue w s ∧ 1 ≤ (T:ℚ)*(2-residue w s) at gap
  have vpos : 0 < residue w s := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hTp.le h]
  have vlt : residue w s < 2 := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hTp.le (sub_nonpos.mpr h)]
  have hA : A = (s:ℚ)* w s + residue w s := by
    have h := hw s
    rw [hs] at h
    dsimp only [residue]
    dsimp [A]
    linear_combination -hend - 2*h
  have hsg : 1 < w s := hg.1
  have hs1 : (1:ℚ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hA1 : 1 < A := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (by linarith : 0 ≤ w s)]
  have hbp : 0 < b := by
    have : k ≠ 0 := by intro h; simp [A,h] at hA1
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨a, ⟨r, hr⟩, ha⟩ := last
  let m : ℤ := r - (T:ℤ)*⌊w s / 2⌋
  have heven : (T:ℚ)*residue w s = 2*(m:ℚ)+1 := by
    dsimp [residue, m]
    rw [hr] at ha
    push_cast at ha ⊢
    linear_combination ha
  have hml : 0 ≤ m := by
    have : (0:ℚ) ≤ m := by linarith [gap.1]
    exact_mod_cast this
  have hmu : (m:ℚ) ≤ (T:ℚ)-1 := by linarith [gap.2]
  have hZs : candidate w b s = A*(m:ℚ) := by
    dsimp [candidate]
    have hv : residue w s = w s - 2*(⌊w s/2⌋ : ℤ) := rfl
    have hM' : 2*(b:ℚ)+s+1 = (T:ℚ)*A := by linarith [hM,hs']
    have hA' : ((s:ℚ)+1)*w s/2 - (⌊w s/2⌋:ℤ) = A/2 := by linarith [hA,hv]
    calc
      _ = (2*(b:ℚ)+s+1)*(w s/2-(⌊w s/2⌋:ℤ)) -
          (((s:ℚ)+1)*w s/2-(⌊w s/2⌋:ℤ)) := by ring
      _ = A*((T:ℚ)*residue w s)/2-A/2 := by rw [hM', hA', hv]; ring
      _ = A*(m:ℚ) := by rw [heven]; ring
  have hRange (j : ℕ) (hj : j ≤ s) :
      0 ≤ candidate w b j ∧ candidate w b j < 2*(b:ℚ)+j := by
    rcases eq_or_lt_of_le hj with rfl | hj
    · rw [hZs]
      constructor
      · exact mul_nonneg (by linarith) (by exact_mod_cast hml)
      · nlinarith [mul_nonneg (by linarith : 0 ≤ A) (sub_nonneg.mpr hmu)]
    have gaps := residue_gap (w:=w) (show 0<T by omega) (grid j (by omega))
    change 1 ≤ (T:ℚ)*residue w j ∧ 1 ≤ (T:ℚ)*(2-residue w j) at gaps
    have hh := abs_le.mp (hg.2 j (by omega))
    have hjs : (j:ℚ)+1 ≤ s := by exact_mod_cast hj
    have hjA : (j:ℚ)*w s < A-1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hjs) (by linarith : 0 ≤ w s)]
    have H (x : ℚ) (hx : 1 ≤ (T:ℚ)*x) :
        (j:ℚ)*w s < (2*(b:ℚ)+j)*x := by
      have hx0 : 0 ≤ x := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hTp.le hn.le]
      have hh' := mul_nonneg (show 0 ≤ A-1 by linarith) (sub_nonneg.mpr hx)
      have hxM : 2*(b:ℚ) = (T:ℚ)*(A-1) := by linarith [hM]
      rw [hxM]
      nlinarith [mul_nonneg (show 0 ≤ (j:ℚ) by positivity) hx0]
    have e : 2*candidate w b j = (2*(b:ℚ)+j)*residue w j - j*w j := by
      dsimp only [candidate, residue]
      ring
    have p := H _ gaps.1
    have q := H _ gaps.2
    constructor
    · nlinarith only [p, e, mul_nonneg (show 0 ≤ (j:ℚ) by positivity) (sub_nonneg.mpr hh.2)]
    · nlinarith only [q, e, mul_nonneg (show 0 ≤ (j:ℚ) by positivity) (sub_nonneg.mpr hh.1)]
  have orbit (j : ℕ) (hj : j ≤ s) :
      (rumorSeq b (2*b) b j : ℚ) = candidate w b j := by
    induction j with
    | zero => simp [candidate, rumorSeq, hw0]; norm_num
    | succ j ih =>
      obtain ⟨c, hc⟩ := half j (by omega)
      have hcb : (b:ℚ)*w j/2 = (k:ℚ)*(c:ℚ) := by
        rw [bDef]; linear_combination (k:ℚ)*hc
      have ee := hw j
      have hh := ih (by omega)
      have pg := hRange (j+1) hj
      rw [rumorSeq]
      apply remainder_of_split (q := (k:ℤ)*c - (b:ℤ)*⌊w j/2⌋ + ⌊w (j+1)/2⌋)
      · omega
      · exact pg.1
      · have pg2 := pg.2
        push_cast at pg2 ⊢
        linarith only [pg2]
      · push_cast
        rw [hh]
        dsimp [candidate]
        push_cast
        linear_combination ((j:ℚ)+1+2*b)*hcb - (b:ℚ)*ee
  have hh := orbit s (by omega)
  rw [hZs] at hh
  have hn : rumorSeq b (2*b) b s = (2*k+1)*m.toNat := by
    have eq : (m.toNat:ℚ) = (m:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hml
    dsimp [A] at hh
    rw [←eq] at hh
    exact_mod_cast hh
  change rumorSeq b (2*b) b T = 0
  rw [←hs, rumorSeq, hn]
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨k*m.toNat, ?_⟩
  have hN : s+1+2*b = T*(2*k+1) := by rw [hs]; dsimp [b]; ring
  rw [hN]
  dsimp [b]
  ring


theorem before_checkpoint (b T n z : ℕ) (hn : n < 2*b)
    (hit : rumorSeq b (2*b) b T = 0) :
    rumorSeq b n z (2*b - n + T) = 0 := by
  have shift (k t : ℕ) :
      rumorSeq b n z (k+t) = rumorSeq b (n+k) (rumorSeq b n z k) t := by
    induction t with
    | zero => simp [rumorSeq]
    | succ t ih =>
      change (b*rumorSeq b n z (k+t)) % (k+t+1+n) = _
      rw [ih,rumorSeq]
      congr 1; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*b-n ≠ 0 by omega)
  have hm : j+1+n = 2*b := by omega
  have e : rumorSeq b n z (2*b-n) = b*(rumorSeq b n z j % 2) := by
    rw [hj,rumorSeq,hm,Nat.mul_comm 2 b,Nat.mul_mod_mul_left]
  rw [shift,e,show n+(2*b-n)=2*b by omega]
  have hz : ∀ t, rumorSeq b (2*b) 0 t = 0 := by
    intro t; induction t <;> simp_all [rumorSeq]
  rcases Nat.mod_two_eq_zero_or_one (rumorSeq b n z j) with h|h <;> simp_all


/-- Exact construction of a terminating base for each dyadic time. -/
theorem family_at_power (m : ℕ) (hm : 3 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ -2 * (Nat.rec (1:ℚ) (fun (j:ℕ) (x:ℚ) => -((j:ℚ)+1)*x/2 + (⌊x/2⌋:ℤ)) (2^m)) = 2 * (k : ℚ) + 1 ∧
      rumorSeq (2^m*k) (2*(2^m*k)) (2^m*k) (2^m) = 0 ∧
      ∀ n z : ℕ, n < 2*(2^m*k) →
        rumorSeq (2^m*k) n z (2*(2^m*k)-n+2^m) = 0 := by
  let u := Nat.rec (motive := fun _ => ℚ) 1 (fun j x =>
    -((j:ℚ)+1)*x/2 + (⌊x/2⌋:ℤ))
  have hz : u 0 = 1 := rfl
  have hw (j : ℕ) : u (j+1) = -((j:ℚ)+1)*u j/2 + (⌊u j/2⌋:ℤ) := rfl
  let T :=  2^m
  have hT : 8 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have he : Even T := Even.pow_of_ne_zero (by decide : Even 2) (by omega : m ≠ 0)
  obtain ⟨hu,hmax⟩ := growth_supplies u hz hw hT he
  let s := T-1
  have hs : s+1=T := by dsimp [s]; omega
  have hsQ : (1:ℚ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hstep : u (s+1) = -(s:ℚ)*u s/2 - Int.fract (u s/2) := by rw [hw, Int.fract]; ring
  rw [hs] at hstep
  have hprod : u s ≤ (s:ℚ)*u s :=
    le_mul_of_one_le_left (show 0≤u s by linarith only [hu]) hsQ
  have hendPos : 1 < -2*u T := by
    change 1 < u s at hu
    linarith [Int.fract_nonneg (u s/2)]
  obtain ⟨grid, half, last, A, ⟨r, hA⟩, hend⟩ := dyadic_supplies u hz hw m
  change -2 * u T = (A:ℚ) at hend
  rw [hA] at hend
  push_cast at hend
  have hr : 0 < r := by exact_mod_cast (show (0:ℚ) < r by linarith)
  let k := r.toNat
  have hkZ : (k:ℤ) = r := Int.toNat_of_nonneg hr.le
  have hkQ : (k:ℚ) = (r:ℚ) := by exact_mod_cast hkZ
  have hk : 0 < k := by omega
  have hendK : -2 * u T = 2*(k:ℚ)+1 := by rw [hkQ]; exact hend
  refine ⟨k,hk,hendK,?_⟩
  have hit := checkpoint_of_grid u T k hT rfl (fun _ => rfl) hendK ⟨hu,hmax⟩
      grid half last
  refine ⟨hit, ?_⟩
  intro n z hn
  exact before_checkpoint (T*k) T n z hn hit


/-- For every T = 2^m at least eight, the auxiliary sequence supplies an
odd integer -2u_T = 2k+1. The corresponding base Tk has a certified diagonal. -/
theorem family_diagonal (m k : ℕ) (hm : 3 ≤ m)
    (h : -2 * (Nat.rec (1:ℚ) (fun (j:ℕ) (x:ℚ) =>
      -((j:ℚ)+1)*x/2 + (⌊x/2⌋:ℤ)) (2^m)) = 2*(k:ℚ)+1) :
    rumorSeq (2^m*k) (2*(2^m*k)) (2^m*k) (2^m) = 0 := by
  obtain ⟨k', _, he, hd, _⟩ := family_at_power m hm
  have h' : (k':ℚ) = k := by linarith only [he, h]
  have hk : k' = k := by exact_mod_cast h'
  subst k'
  exact hd



/-- Diagonal termination at bases outside the explicit family. -/
def H1 : Prop := ∀ b : ℕ, 1 < b →
  (∀ m k : ℕ, 3 ≤ m →
    -2 * (Nat.rec (1 : ℚ) (fun (j : ℕ) (x : ℚ) =>
      -((j : ℚ) + 1) * x / 2 + (⌊x / 2⌋ : ℤ)) (2^m)) = 2*(k : ℚ)+1 →
    b ≠ 2^m*k) →
  ∃ d : ℕ, rumorSeq b (2*b) b d = 0

/-- Every orbit starting at the next checkpoint eventually joins an orbit
from the preceding checkpoint, at the same running modulus. -/
def H2 : Prop := ∀ b c r : ℕ, 1 < b → 2 ≤ c → r < c+1 →
  ∃ s t : ℕ, s < c ∧
    rumorSeq b ((c+1)*b) (b*r) t = rumorSeq b (c*b) (b*s) (b+t)

theorem shift (b n z k t : ℕ) :
    rumorSeq b n z (k + t) = rumorSeq b (n + k) (rumorSeq b n z k) t := by
  induction t with
  | zero => simp [rumorSeq]
  | succ t ih =>
    change (b*rumorSeq b n z (k+t)) % (k+t+1+n) = _
    rw [ih, rumorSeq]
    congr 1
    omega

theorem zero_tail (b n t : ℕ) : rumorSeq b n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rumorSeq, ih]

theorem from_checkpoints
    (hdiag : ∀ b : ℕ, 1 < b → ∃ d : ℕ, rumorSeq b (2*b) b d = 0)
    (hcoal : H2) : type_of% @OMA.S_oeis_a177356.main := by
  intro b n z hb _
  have checkpoints (c : ℕ) (hc : 2 ≤ c) :
      ∀ r < c, ∃ d : ℕ, rumorSeq b (c*b) (b*r) d = 0 := by
    induction c, hc using Nat.le_induction with
    | base =>
      intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · exact ⟨0, by simp [rumorSeq]⟩
      · simpa only [Nat.mul_one] using hdiag b hb
    | succ c hc ih =>
      intro r hr
      obtain ⟨s, t, hs, hjoin⟩ := hcoal b c r hb hc hr
      obtain ⟨d, hd⟩ := ih s hs
      have go : rumorSeq b ((c+1)*b) (b*r) (t+d) =
          rumorSeq b (c*b) (b*s) ((b+t)+d) := by
        rw [shift, shift b (c*b) (b*s), hjoin]
        congr 1
        ring
      refine ⟨t+d, ?_⟩
      rw [go, show b+t+d = d+(b+t) by omega, shift, hd, zero_tail]
  let c := max 2 (n / b + 1)
  have hc : 2 ≤ c := le_max_left _ _
  have hNb : n < c*b := by
    have h := Nat.lt_mul_div_succ n (show 0 < b by omega)
    rw [Nat.mul_comm] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right b (le_max_right _ _))
  let i := c*b - n - 1
  have hmod : i+1+n = c*b := by dsimp [i]; omega
  let r := rumorSeq b n z i % c
  have hr : r < c := Nat.mod_lt _ (by omega)
  have hstep : rumorSeq b n z (i+1) = b*r := by
    rw [rumorSeq, hmod, Nat.mul_comm c b, Nat.mul_mod_mul_left]
  obtain ⟨d, hd⟩ := checkpoints c hc r hr
  refine ⟨i+1+d, ?_⟩
  rw [shift, hstep, show n+(i+1) = c*b by omega]
  exact hd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro hdiag hcoal
  apply from_checkpoints _ hcoal
  intro b hb
  by_cases outside : ∀ m k : ℕ, 3 ≤ m →
      -2 * (Nat.rec (1 : ℚ) (fun (j : ℕ) (x : ℚ) =>
        -((j : ℚ) + 1) * x / 2 + (⌊x / 2⌋ : ℤ)) (2^m)) = 2*(k : ℚ)+1 →
      b ≠ 2^m*k
  · exact hdiag b hb outside
  · push Not at outside
    obtain ⟨m, k, hm, he, rfl⟩ := outside
    exact ⟨2^m, family_diagonal m k hm he⟩

end OMA.R_oeis_a177356_R3
