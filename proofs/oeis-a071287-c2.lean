import OMAStatements.S_oeis_a071287_c2

open OMA.S_oeis_a071287_c2

private def coeffs : List ℕ :=
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5,
    2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1]

private def weight (i k : ℕ) : ℕ :=
  if k ≤ i ∧ (i - k) % 21 = 0 then (i - k) / 21 + 1 else 0

private theorem gf_expand (q r : ℕ) (hr : r < 21) :
    gfCoeff 21 coeffs (21*q+r) = coeffs[r]! * (q+1) + coeffs[r+21]! * q := by
  let i := 21*q+r
  let f := fun k => coeffs[k]! * weight i k
  have hleft : gfCoeff 21 coeffs i = ∑ k ∈ Finset.range (i+1), f k := by
    unfold gfCoeff
    apply Finset.sum_congr rfl
    intro k hk
    have : k ≤ i := by simpa using Finset.mem_range.mp hk
    simp [f, weight, this]
  let s := Finset.range (max (i+1) 42)
  have ha : (∑ k ∈ Finset.range (i+1), f k) = ∑ k ∈ s, f k := by
    apply Finset.sum_subset
    · exact Finset.range_mono (le_max_left _ _)
    · intro k _ hk
      have : ¬ k ≤ i := by simpa using hk
      simp [f, weight, this]
  have hb : (∑ k ∈ Finset.range 42, f k) = ∑ k ∈ s, f k := by
    apply Finset.sum_subset
    · exact Finset.range_mono (le_max_right _ _)
    · intro k _ hk
      have hh : coeffs.length ≤ k := by
        change 42 ≤ k
        simpa using hk
      simp [f, getElem!_neg, Nat.not_lt.mpr hh]
  have hc : (∑ k ∈ ({r,r+21} : Finset ℕ), f k) = ∑ k ∈ Finset.range 42, f k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at *
      omega
    · intro k hk hn
      have hk' := Finset.mem_range.mp hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hz : ¬ (k ≤ i ∧ (i-k)%21=0) := by dsimp [i]; omega
      simp [f, weight, hz]
  have hw : weight i r = q+1 := by
    have hd : (i-r)/21 = q := by dsimp [i]; omega
    have hm : r ≤ i ∧ (i-r)%21=0 := by dsimp [i]; omega
    simp [weight, hm, hd]
  have hw' : weight i (r+21) = q := by
    by_cases hq : q = 0
    · have hn : ¬ (r+21 ≤ i ∧ (i-(r+21))%21=0) := by dsimp [i]; omega
      simp [weight, hn, hq]
    · have hd : (i-(r+21))/21+1 = q := by dsimp [i]; omega
      have hm : r+21 ≤ i ∧ (i-(r+21))%21=0 := by dsimp [i]; omega
      simp [weight, hm, hd]
  change gfCoeff 21 coeffs i = _
  rw [hleft, ha, ← hb, ← hc, Finset.sum_insert, Finset.sum_singleton]
  · simp [f, hw, hw']
  · simp

private theorem step2 (i : ℕ) : peirce 2 i = expandStream 1 (peirce 1) i := rfl
private theorem step3 (i : ℕ) : peirce 3 i = expandStream 2 (peirce 2) i := rfl
private theorem step4 (i : ℕ) : peirce 4 i = expandStream 3 (peirce 3) i := rfl
private theorem step5 (i : ℕ) : peirce 5 i = expandStream 4 (peirce 4) i := rfl
private theorem step6 (i : ℕ) : peirce 6 i = expandStream 5 (peirce 5) i := rfl
private theorem step1 (i : ℕ) : peirce 1 i = (if i%2=0 then Symbol.frac (i/2) 1 else Symbol.sep) := rfl

private theorem mod42_7 (q r : ℕ) : (q*42+r)%7 = r%7 := by omega
private theorem mod42_7z (q : ℕ) : (q*42)%7 = 0 := by omega
private theorem div42_7 (q r : ℕ) : (q*42+r)/7 = q*6+r/7 := by omega
private theorem div42_7z (q : ℕ) : (q*42)/7 = q*6 := by omega
private theorem mod30_6 (q r : ℕ) : (q*30+r)%6 = r%6 := by omega
private theorem mod30_6z (q : ℕ) : (q*30)%6 = 0 := by omega
private theorem div30_6 (q r : ℕ) : (q*30+r)/6 = q*5+r/6 := by omega
private theorem div30_6z (q : ℕ) : (q*30)/6 = q*5 := by omega
private theorem mod20_5 (q r : ℕ) : (q*20+r)%5 = r%5 := by omega
private theorem mod20_5z (q : ℕ) : (q*20)%5 = 0 := by omega
private theorem div20_5 (q r : ℕ) : (q*20+r)/5 = q*4+r/5 := by omega
private theorem div20_5z (q : ℕ) : (q*20)/5 = q*4 := by omega
private theorem mod12_4 (q r : ℕ) : (q*12+r)%4 = r%4 := by omega
private theorem mod12_4z (q : ℕ) : (q*12)%4 = 0 := by omega
private theorem div12_4 (q r : ℕ) : (q*12+r)/4 = q*3+r/4 := by omega
private theorem div12_4z (q : ℕ) : (q*12)/4 = q*3 := by omega
private theorem mod6_3 (q r : ℕ) : (q*6+r)%3 = r%3 := by omega
private theorem mod6_3z (q : ℕ) : (q*6)%3 = 0 := by omega
private theorem div6_3 (q r : ℕ) : (q*6+r)/3 = q*2+r/3 := by omega
private theorem div6_3z (q : ℕ) : (q*6)/3 = q*2 := by omega
private theorem mod2_2 (q r : ℕ) : (q*2+r)%2 = r%2 := by omega
private theorem mod2_2z (q : ℕ) : (q*2)%2 = 0 := by omega
private theorem div2_2 (q r : ℕ) : (q*2+r)/2 = q*1+r/2 := by omega
private theorem div2_2z (q : ℕ) : (q*2)/2 = q*1 := by omega
private theorem mod30_2 (q r : ℕ) : (q*30+r)%2 = r%2 := by omega
private theorem mod30_2z (q : ℕ) : (q*30)%2 = 0 := by omega
private theorem mod20_2 (q r : ℕ) : (q*20+r)%2 = r%2 := by omega
private theorem mod20_2z (q : ℕ) : (q*20)%2 = 0 := by omega
private theorem mod12_2 (q r : ℕ) : (q*12+r)%2 = r%2 := by omega
private theorem mod12_2z (q : ℕ) : (q*12)%2 = 0 := by omega
private theorem mod6_2 (q r : ℕ) : (q*6+r)%2 = r%2 := by omega
private theorem mod6_2z (q : ℕ) : (q*6)%2 = 0 := by omega

private theorem sub_one (q n r : ℕ) (hr : 0 < r) : q*n+r-1 = q*n+(r-1) := by omega

private theorem stream_expand (q r : ℕ) (hr : r < 21) :
    numeratorAt 6 (r+21*q) = coeffs[r]! * (q+1) + coeffs[r+21]! * q := by
  have he : 2 * (r + 21*q) = q*42 + 2*r := by omega
  unfold numeratorAt
  rw [he]
  interval_cases r <;>
    norm_num [step6, step5, step4, step3, step2, step1, expandStream, coeffs,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, sub_one,
      mod42_7, mod42_7z, div42_7, div42_7z, mod30_6,
      mod30_6z, div30_6, div30_6z, mod20_5, mod20_5z,
      div20_5, div20_5z, mod12_4, mod12_4z, div12_4,
      div12_4z, mod6_3, mod6_3z, div6_3, div6_3z,
      mod2_2, mod2_2z, div2_2, div2_2z, mod30_2,
      mod30_2z, mod20_2, mod20_2z, mod12_2, mod12_2z,
      mod6_2, mod6_2z] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a071287_c2.main := by
  constructor
  · intro i
    let q := i/21
    let r := i%21
    have hr : r < 21 := by dsimp [r]; omega
    have h0 : i = r + 21*q := by dsimp [q, r]; omega
    have h1 : i+21 = r + 21*(q+1) := by omega
    have h2 : i+42 = r + 21*(q+2) := by omega
    rw [h2, h1, h0, stream_expand _ _ hr, stream_expand _ _ hr, stream_expand _ _ hr]
    push_cast
    ring
  · intro i
    change numeratorAt 6 i = gfCoeff 21 coeffs i
    let q := i/21
    let r := i%21
    have hr : r < 21 := by dsimp [r]; omega
    have h0 : i = r + 21*q := by dsimp [q, r]; omega
    conv_lhs => rw [h0, stream_expand _ _ hr]
    have h : i = 21*q+r := by omega
    conv_rhs => rw [h, gf_expand _ _ hr]
