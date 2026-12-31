import OMAReductions.R_oeis_a218086_R1_H1_R1_H1_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: A218086 by @mradon1337. We use @MonMothma1ABY's index_40576 in the parent reduction.
-- Source: The prime-count induction is adapted from our proof for A246789 (#406520).

namespace OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H1

/-!
The two terms containing log(log k)/log k need rather tight bounds.
Use tangents in both directions at four anchors of the form 2^i * 3^j.
A second pair of tangents at 8 and 9 gives increasing rational functions
of log k. Clearing denominators leaves two integer checks per prime.
-/

private def anchor (k : ℕ) : ℕ × ℕ :=
  if k ≤ 4650 then (4096,83177) else if k ≤ 5900 then (5184,85533)
  else if k ≤ 7550 then (6912,88410) else (8192,90109)

private def band (k p : ℕ) : Prop :=
  let b := (anchor k).1
  let a := (anchor k).2
  let u := (a - 9999)*b + 10000*k
  let w := 10000*b
  let t := (a+10000)*k - 10000*b
  let z := 10000*k
  k * (100000*u^2 + 27757*u*w) ≤ 90000*p*u*w + 81243*k*w^2 ∧
    10000*p*t^2*z + k*(64206*t*z^2 + 80000*z^3) ≤ k*(10000*t^3 + 20794*t^2*z)

private instance (k p : ℕ) : Decidable (band k p) := by
  unfold band
  infer_instance

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | f+1, p, c, d =>
    if p.gcd (Nat.factorial 296) = 1 then
      decide (band (c+1) p) && scan f (p+2) (c+1) d
    else scan f (p+2) c d

private lemma trial {p : ℕ} (hl : 40577 ≤ p) (hu : p < 87616) :
    p.gcd (Nat.factorial 296) = 1 ↔ p.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have h : p.minFac ≤ 296 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) h)
    rw [hc] at hd
    exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
  · intro hp
    exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := hp.dvd_factorial.mp d; omega)).gcd_eq_one

private def checked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧
  ∀ k : ℕ, 4252 < k → k ≤ c → band k (Nat.nth Nat.Prime (k-1))

private lemma advance (f p c d : ℕ) (low : 40577 ≤ p) (odd : p%2 = 1)
    (lim : p+2*f ≤ 87616) (ok : checked p c)
    (h : scan f p c d = true) : checked (p+2*f) d := by
  induction f generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    simpa using (h ▸ ok : checked p d)
  | succ f ih =>
    rw [scan] at h
    rw [show p+2*(f+1) = p+2+2*f by omega]
    have evenNext : ¬ (p+1).Prime := fun h' =>
      (by have := h'.eq_two_or_odd; omega)
    split at h
    next ht =>
      have hp := (trial low (by omega)).mp ht
      obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+2) (c+1) (by omega) (by omega) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, if_neg evenNext, Nat.add_zero, Nat.count_succ, ok.1,
        if_pos hp], ?_⟩
      intro k lo hk
      by_cases hkc : k ≤ c
      · exact ok.2 k lo hkc
      have he : k = c+1 := by omega
      have hprime : Nat.nth Nat.Prime (c+1-1) = p := by
        simpa only [Nat.add_sub_cancel, ok.1] using Nat.nth_count hp
      rw [he, hprime]
      exact of_decide_eq_true hb
    next ht =>
      have hp := mt (trial low (by omega)).mpr ht
      apply ih (p+2) c (by omega) (by omega) (by omega) _ h
      exact ⟨by rw [Nat.count_succ, if_neg evenNext, Nat.add_zero, Nat.count_succ,
        ok.1, if_neg hp, Nat.add_zero], ok.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep1 : scan 1000 40577 4252 4452 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep2 : scan 1000 42577 4452 4633 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep3 : scan 1000 44577 4633 4813 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep4 : scan 1000 46577 4813 4997 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep5 : scan 1000 48577 4997 5186 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep6 : scan 1000 50577 5186 5369 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep7 : scan 1000 52577 5369 5553 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep8 : scan 1000 54577 5553 5737 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep9 : scan 1000 56577 5737 5928 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep10 : scan 1000 58577 5928 6104 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep11 : scan 1000 60577 6104 6281 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep12 : scan 1000 62577 6281 6456 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep13 : scan 1000 64577 6456 6638 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep14 : scan 1000 66577 6638 6818 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep15 : scan 1000 68577 6818 6992 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep16 : scan 1000 70577 6992 7177 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep17 : scan 1000 72577 7177 7356 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep18 : scan 1000 74577 7356 7532 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep19 : scan 1000 76577 7532 7710 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep20 : scan 1000 78577 7710 7884 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep21 : scan 1000 80577 7884 8073 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep22 : scan 1000 82577 8073 8244 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep23 : scan 1000 84577 8244 8418 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep24 : scan 506 86577 8418 8504 = true := by decide +kernel

private theorem certified (k : ℕ) (lo : 4252 < k) (hi : k ≤ 8504)
    (hbase : Nat.primeCounting 40576 = 4252) : band k (Nat.nth Nat.Prime (k-1)) := by
  have h0 : checked 40577 4252 := ⟨hbase, by intros; omega⟩
  have h1 : checked 42577 4452 := advance 1000 40577 4252 4452 (by decide) (by decide) (by decide) h0 sweep1
  have h2 : checked 44577 4633 := advance 1000 42577 4452 4633 (by decide) (by decide) (by decide) h1 sweep2
  have h3 : checked 46577 4813 := advance 1000 44577 4633 4813 (by decide) (by decide) (by decide) h2 sweep3
  have h4 : checked 48577 4997 := advance 1000 46577 4813 4997 (by decide) (by decide) (by decide) h3 sweep4
  have h5 : checked 50577 5186 := advance 1000 48577 4997 5186 (by decide) (by decide) (by decide) h4 sweep5
  have h6 : checked 52577 5369 := advance 1000 50577 5186 5369 (by decide) (by decide) (by decide) h5 sweep6
  have h7 : checked 54577 5553 := advance 1000 52577 5369 5553 (by decide) (by decide) (by decide) h6 sweep7
  have h8 : checked 56577 5737 := advance 1000 54577 5553 5737 (by decide) (by decide) (by decide) h7 sweep8
  have h9 : checked 58577 5928 := advance 1000 56577 5737 5928 (by decide) (by decide) (by decide) h8 sweep9
  have h10 : checked 60577 6104 := advance 1000 58577 5928 6104 (by decide) (by decide) (by decide) h9 sweep10
  have h11 : checked 62577 6281 := advance 1000 60577 6104 6281 (by decide) (by decide) (by decide) h10 sweep11
  have h12 : checked 64577 6456 := advance 1000 62577 6281 6456 (by decide) (by decide) (by decide) h11 sweep12
  have h13 : checked 66577 6638 := advance 1000 64577 6456 6638 (by decide) (by decide) (by decide) h12 sweep13
  have h14 : checked 68577 6818 := advance 1000 66577 6638 6818 (by decide) (by decide) (by decide) h13 sweep14
  have h15 : checked 70577 6992 := advance 1000 68577 6818 6992 (by decide) (by decide) (by decide) h14 sweep15
  have h16 : checked 72577 7177 := advance 1000 70577 6992 7177 (by decide) (by decide) (by decide) h15 sweep16
  have h17 : checked 74577 7356 := advance 1000 72577 7177 7356 (by decide) (by decide) (by decide) h16 sweep17
  have h18 : checked 76577 7532 := advance 1000 74577 7356 7532 (by decide) (by decide) (by decide) h17 sweep18
  have h19 : checked 78577 7710 := advance 1000 76577 7532 7710 (by decide) (by decide) (by decide) h18 sweep19
  have h20 : checked 80577 7884 := advance 1000 78577 7710 7884 (by decide) (by decide) (by decide) h19 sweep20
  have h21 : checked 82577 8073 := advance 1000 80577 7884 8073 (by decide) (by decide) (by decide) h20 sweep21
  have h22 : checked 84577 8244 := advance 1000 82577 8073 8244 (by decide) (by decide) (by decide) h21 sweep22
  have h23 : checked 86577 8418 := advance 1000 84577 8244 8418 (by decide) (by decide) (by decide) h22 sweep23
  have h24 : checked 87589 8504 := advance 506 86577 8418 8504 (by decide) (by decide) (by decide) h23 sweep24
  exact h24.2 k lo hi

open Real

private lemma tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log u - log v ≤ u/v - 1 := by
  rw [← log_div hu.ne' hv.ne']
  exact log_le_sub_one_of_pos (div_pos hu hv)

private lemma logs (k : ℕ) :
    0 < (anchor k).1 ∧ 9999 ≤ (anchor k).2 ∧
    ((anchor k).2 : ℝ)/10000 ≤ log (anchor k).1 ∧
    log (anchor k).1 ≤ ((anchor k).2 + (1 : ℝ))/10000 := by
  have aux (i j : ℕ) : log ((2 : ℝ)^i * 3^j) = i * log 2 + j * log 3 := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h₁ := aux 12 0
  have h₂ := aux 6 4
  have h₃ := aux 8 3
  have h₄ := aux 13 0
  norm_num at h₁ h₂ h₃ h₄
  unfold anchor
  split_ifs <;> norm_num <;> constructor <;>
    linarith only [h₁,h₂,h₃,h₄,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

-- Lower and upper envelopes for the two second-order expressions.
private lemma loglog {t x u : ℝ} (ht : 0 < t) (hl : t ≤ x) (hu : x ≤ u) :
    x + log x - 1 + (log x - 21/10)/x ≤ (10/9)*u + 27757/90000 - 81243/90000/u ∧
    t + 20794/10000 - 64206/10000/t - 8/t^2 ≤ x + log x - 1 + (log x - 3/2)/x := by
  have hx := ht.trans_le hl
  have h8 : (20794 : ℝ)/10000 ≤ log 8 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have h9 : log 9 ≤ (21973 : ℝ)/10000 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, log_pow]
    norm_num
    linarith [log_three_lt_d9]
  constructor
  · have hv : log x ≤ 21973/10000 + x/9 - 1 := by
      linarith only [h9,tangent hx (by norm_num : (0 : ℝ) < 9)]
    calc
      _ ≤ 10/9*x + 27757/90000 - 81243/90000/x := by
        field_simp
        linarith only [hv,mul_le_mul_of_nonneg_left hv hx.le]
      _ ≤ _ := by
        have hm := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 81243/90000) hx hu
        linarith only [hu,hm]
  · have hv : 20794/10000 + 1 - 8/x ≤ log x := by
      linarith only [h8,tangent (by norm_num : (0 : ℝ) < 8) hx]
    calc
      _ ≤ x + 20794/10000 - 64206/10000/x - 8/x^2 := by
        have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 64206/10000) ht hl
        have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)
          (pow_pos ht 2) (pow_le_pow_left₀ ht.le hl 2)
        linarith only [hl,h₁,h₂]
      _ ≤ _ := by
        field_simp at hv ⊢
        linarith only [hv,mul_le_mul_of_nonneg_left hv hx.le]

private lemma log_band {k b a : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : a/10000 ≤ log b) (ha' : log b ≤ (a+1)/10000) :
    ((a+10000)*k - 10000*b)/(10000*k) ≤ log k ∧
    log k ≤ ((a-9999)*b+10000*k)/(10000*b) := by
  constructor
  · have h := tangent hb hk
    field_simp at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ha hk.le]
  · have h := tangent hk hb
    field_simp at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ha' hb.le]

private theorem transfer (k p u w t z : ℝ) (hk : 0 < k) (hw : 0 < w)
    (ht : 0 < t) (hz : 0 < z)
    (lo : t/z ≤ log k) (hi : log k ≤ u/w)
    (h₁ : k * (100000*u^2 + 27757*u*w) ≤ 90000*p*u*w + 81243*k*w^2)
    (h₂ : 10000*p*t^2*z + k*(64206*t*z^2 + 80000*z^3) ≤ k*(10000*t^3 + 20794*t^2*z)) :
    k * (log k + log (log k) - 1 + (log (log k) - 21/10)/log k) ≤ p ∧
    p ≤ k * (log k + log (log k) - 1 + (log (log k) - 3/2)/log k) := by
  have hpos : 0 < u := (div_pos_iff_of_pos_right hw).mp ((div_pos ht hz).trans_le (lo.trans hi))
  obtain ⟨a,b⟩ := loglog (div_pos ht hz) lo hi
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left a hk.le)
    field_simp
    linarith only [h₁]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left b hk.le)
    field_simp
    linarith only [h₂]


private theorem convert_band {k p : ℕ} (hk : 4252 < k) (h : band k p) :
    (k : ℝ) * (log k + log (log k) - 1 + (log (log k) - 21/10)/log k) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (k : ℝ) * (log k + log (log k) - 1 + (log (log k) - 3/2)/log k) := by
  let a := (anchor k).2
  let b := (anchor k).1
  let u := (a-9999)*b + 10000*k
  let w := 10000*b
  let t := (a+10000)*k - 10000*b
  let z := 10000*k
  obtain ⟨hb,ha,h₁,h₂⟩ := logs k
  have hk' : (0:ℝ) < k := by positivity
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hw : 0 < w := Nat.mul_pos (by decide) hb
  have hz : 0 < z := Nat.mul_pos (by decide) (by omega)
  have hgap : 10000*b < (a+10000)*k := by
    dsimp [a,b,anchor]
    split_ifs <;> simp <;> omega
  have ht : 0 < t := Nat.sub_pos_of_lt hgap
  have hu' : (u : ℝ) = ((a:ℝ)-9999)*b + 10000*k := by
    unfold u
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 9999 ≤ a from ha)]
    push_cast
    rfl
  have ht' : (t : ℝ) = ((a:ℝ)+10000)*k - 10000*b := by
    simp [t,Nat.cast_sub hgap.le]
  have hl := log_band hk' hb' h₁ h₂
  obtain ⟨hm,hn⟩ := h
  apply transfer (k : ℝ) (p : ℝ) u w t z hk' (by exact_mod_cast hw) (by exact_mod_cast ht)
    (by exact_mod_cast hz)
  · rw [ht', show (z : ℝ) = 10000*k by simp [z]]
    exact hl.1
  · rw [hu', show (w : ℝ) = 10000*b by simp [w]]
    exact hl.2
  · exact_mod_cast hm
  · exact_mod_cast hn

theorem interval (hbase : Nat.primeCounting 40576 = 4252) (k : ℕ)
    (hk : 4252 < k) (hu : k ≤ 8504) :
    let L := log k
    let v := log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    (k : ℝ) * (L + v - 1 + (v - 21/10)/L) ≤ p ∧
      p ≤ (k : ℝ) * (L + v - 1 + (v - 3/2)/L) :=
  convert_band hk (certified k hk hu hbase)

end OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a218086_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H1.interval OMA.R_oeis_a218086_R1_H1_R1.index_40576
