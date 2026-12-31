import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2

-- Credit: @bigdegenenergy

/-!
Sub-reduction of arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H2.

Proved completely in this file:
1. `high_power_no_tie`: For all `l >= 32`, `k >= 1` with `2 * k <= l`, there is no tie
   `U * W = Y * V`. For even `k = 2m` this proves strict ascent `U * W < Y * V` (opposite sign to
   the large-`k` descent of R2), and for odd `k = 2m + 1` this proves strict descent `Y * V < U * W`.
   This eliminates the unbounded-`l` regime for every fixed `k`.
2. `cubic_shell_no_tie`: For all `l >= 32` and `k >= 1` with `l^3 <= (k + 1)^2`, tightened prefix
   concentration (`prefix_bound_tight`) combined with `GP.growth` proves strict descent
   `Y * V < U * W`, halving the upper cubic threshold `(k + 1)^2 < 2 * l^3` of R2 down to
   `(k + 1)^2 < l^3`.

Remaining hypotheses:
* `H1`: Finite bounded box `8 <= l < 32`, `1 <= k`, `(k + 1)^2 < 2 * l^3` (proved in R1.H1.lean via
  incremental modular Pascal verification modulo 251 and 257).
* `H2` (single open step): `32 <= l`, `l < 2 * k`, `(k + 1)^2 < l^3`. Strictly easier than the
  parent target: `l` is now bounded above by `2 * k - 1` so both fixed-`k` and fixed-`l` slices are
  finite (previously every fixed `k >= 1` had infinitely many open `l`), all `l < 32` and all
  `k <= 16` are closed, the entire high-power strict-ascent regime `l >= 2 * k` is closed, and the
  cubic window in `(k + 1)^2` is halved from `2 * l^3` to `l^3`.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1

open Finset

private lemma binom_ge_1 (A B m : ℕ) :
    A ^ (m + 1) + (m + 1) * A ^ m * B ≤ (A + B) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : A ^ (m + 1) ≤ (A + B) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_add_right A B) _
    calc A ^ (m + 2) + (m + 2) * A ^ (m + 1) * B
        = (A ^ (m + 1) + (m + 1) * A ^ m * B) * A + A ^ (m + 1) * B := by ring
      _ ≤ (A + B) ^ (m + 1) * A + (A + B) ^ (m + 1) * B :=
          Nat.add_le_add (Nat.mul_le_mul_right A ih) (Nat.mul_le_mul_right B h0)
      _ = (A + B) ^ (m + 2) := by rw [pow_succ (A + B) (m + 1)]; ring

private lemma binom_ge_2 (A B m : ℕ) :
    2 * A ^ (m + 2) + 2 * (m + 2) * A ^ (m + 1) * B + (m + 2) * (m + 1) * A ^ m * B ^ 2 ≤
      2 * (A + B) ^ (m + 2) := by
  induction m with
  | zero =>
    have : 2 * (A + B) ^ 2 = 2 * A ^ 2 + 4 * A * B + 2 * B ^ 2 := by ring
    simp [this]
  | succ m ih =>
    have h1 := binom_ge_1 A B (m + 1)
    calc 2 * A ^ (m + 3) + 2 * (m + 3) * A ^ (m + 2) * B + (m + 3) * (m + 2) * A ^ (m + 1) * B ^ 2
        = (2 * A ^ (m + 2) + 2 * (m + 2) * A ^ (m + 1) * B + (m + 2) * (m + 1) * A ^ m * B ^ 2) * A +
            2 * (A ^ (m + 2) + (m + 2) * A ^ (m + 1) * B) * B := by ring
      _ ≤ (2 * (A + B) ^ (m + 2)) * A + 2 * ((A + B) ^ (m + 2)) * B :=
          Nat.add_le_add (Nat.mul_le_mul_right A ih)
            (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 h1))
      _ = 2 * (A + B) ^ (m + 3) := by rw [pow_succ (A + B) (m + 2)]; ring

private lemma sum_choose_odd_pow (m l : ℕ) :
    ∑ i ∈ range (2 * m + 2), ((2 * m + 1).choose i) ^ l =
      2 * ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l := by
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, sum_range_add]
  have href : ∑ i ∈ range (m + 1), ((2 * m + 1).choose (m + 1 + i)) ^ l =
      ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l := by
    rw [← sum_range_reflect (fun i => ((2 * m + 1).choose i) ^ l) (m + 1)]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hidx : m + 1 - 1 - i = m - i := by omega
    rw [hidx]
    have hsym := Nat.choose_symm (n := 2 * m + 1) (k := m - i) (by omega)
    rw [show 2 * m + 1 - (m - i) = m + 1 + i by omega] at hsym
    rw [hsym]
  rw [href, ← two_mul]

private lemma prefix_upper (k l j : ℕ) (hj : j ≤ k) :
    (2 * k + 2) ^ l * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ l ≤
      k ^ l * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ l +
        (2 * k + 2) ^ l * ((3 * k + 1).choose j) ^ l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      calc (2 * k + 2) * (3 * k + 1).choose j
          ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := (Nat.choose_succ_right_eq (3 * k + 1) j).symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have hp := Nat.pow_le_pow_left h l
    rw [mul_pow, mul_pow] at hp
    rw [sum_range_succ]
    linarith only [ih (by omega), hp]

private theorem high_power_no_tie (l k : ℕ) (hl : 32 ≤ l) (hk : 1 ≤ k) (hkl : 2 * k ≤ l) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hk hkl ⊢
    have hm1 : 1 ≤ m := by omega
    apply ne_of_lt
    have hWV : (m + 1) ^ l * ∑ i ∈ range (2 * m + 2), ((2 * m + 1).choose i) ^ l ≤
        2 * (2 * m + 1) ^ l * ∑ i ∈ range (2 * m + 1), ((2 * m).choose i) ^ l := by
      rw [sum_choose_odd_pow]
      have hsub : ∑ i ∈ range (m + 1), ((2 * m).choose i) ^ l ≤
          ∑ i ∈ range (2 * m + 1), ((2 * m).choose i) ^ l :=
        sum_le_sum_of_subset (range_mono (by omega))
      have hterm : (m + 1) ^ l * ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l ≤
          (2 * m + 1) ^ l * ∑ i ∈ range (m + 1), ((2 * m).choose i) ^ l := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [← mul_pow, ← mul_pow]
        apply Nat.pow_le_pow_left
        have hch := Nat.choose_mul_succ_eq (2 * m) i
        calc (m + 1) * (2 * m + 1).choose i
            ≤ (2 * m + 1 - i) * (2 * m + 1).choose i := Nat.mul_le_mul_right _ (by omega)
          _ = (2 * m + 1).choose i * (2 * m + 1 - i) := mul_comm _ _
          _ = (2 * m).choose i * (2 * m + 1) := hch.symm
          _ = (2 * m + 1) * (2 * m).choose i := mul_comm _ _
      calc (m + 1) ^ l * (2 * ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l)
          = 2 * ((m + 1) ^ l * ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l) := by ring
        _ ≤ 2 * ((2 * m + 1) ^ l * ∑ i ∈ range (m + 1), ((2 * m).choose i) ^ l) :=
            Nat.mul_le_mul_left 2 hterm
        _ = 2 * (2 * m + 1) ^ l * ∑ i ∈ range (m + 1), ((2 * m).choose i) ^ l := by ring
        _ ≤ 2 * (2 * m + 1) ^ l * ∑ i ∈ range (2 * m + 1), ((2 * m).choose i) ^ l :=
            Nat.mul_le_mul_left _ hsub
    have hpow : 2 * (2 * m + 1) ^ (3 * l) <
        (m + 1) ^ l * (4 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l) := by
      obtain ⟨d, rfl⟩ : ∃ d, l = d + 2 := ⟨l - 2, by omega⟩
      let B := (2 * m + 1) ^ 2
      have hBm : B + m = (m + 1) * (4 * m + 1) := by dsimp [B]; ring
      have hb := binom_ge_2 B m d
      rw [hBm, mul_pow] at hb
      have hpoly : 512 * (2 * B ^ 2) ≤
          255 * (2 * B ^ 2 + 2 * (d + 2) * m * B + (d + 2) * (d + 1) * m ^ 2) := by
        dsimp [B]
        by_cases hm8 : m < 8
        · obtain ⟨v, rfl⟩ : ∃ v, d = v + 30 := ⟨d - 30, by omega⟩
          interval_cases m
          · exact Nat.le.intro (show 512 * (2 * ((2 * 1 + 1) ^ 2) ^ 2) + (255 * v ^ 2 + 20655 * v + 358206) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 2 + 1) ^ 2) ^ 2) + (1020 * v ^ 2 + 89760 * v + 1506590) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 3 + 1) ^ 2) ^ 2) + (2295 * v ^ 2 + 219555 * v + 3441566) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 4 + 1) ^ 2) ^ 2) + (4080 * v ^ 2 + 422280 * v + 5962686) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 5 + 1) ^ 2) ^ 2) + (6375 * v ^ 2 + 710175 * v + 8672126) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 6 + 1) ^ 2) ^ 2) + (9180 * v ^ 2 + 1095480 * v + 10974686) = _ by ring)
          · exact Nat.le.intro (show 512 * (2 * ((2 * 7 + 1) ^ 2) ^ 2) + (12495 * v ^ 2 + 1590435 * v + 12077790) = _ by ring)
        · obtain ⟨u, rfl⟩ : ∃ u, m = u + 8 := ⟨m - 8, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, d + 2 = 4 * (u + 8) + v := ⟨d + 2 - 4 * (u + 8), by omega⟩
          have hd : d = 4 * u + 30 + v := by omega
          subst hd
          exact Nat.le.intro (show 512 * (2 * ((2 * (u + 8) + 1) ^ 2) ^ 2) +
            (4016 * u ^ 4 + 4080 * u ^ 3 * v + 119204 * u ^ 3 + 255 * u ^ 2 * v ^ 2 +
              99705 * u ^ 2 * v + 1308456 * u ^ 2 + 4080 * u * v ^ 2 + 812430 * u * v +
              6268784 * u + 16320 * v ^ 2 + 2207280 * v + 10991486) = _ by ring)
      have hmulB := Nat.mul_le_mul_right (B ^ d) hpoly
      have hrew : (2 * B ^ 2 + 2 * (d + 2) * m * B + (d + 2) * (d + 1) * m ^ 2) * B ^ d =
          2 * B ^ (d + 2) + 2 * (d + 2) * B ^ (d + 1) * m + (d + 2) * (d + 1) * B ^ d * m ^ 2 := by
        rw [show d + 2 = d + 1 + 1 by omega, pow_succ B, pow_succ B]; ring
      have hB2 : 512 * (2 * B ^ 2) * B ^ d = 512 * 2 * B ^ (d + 2) := by
        rw [show d + 2 = d + 1 + 1 by omega, pow_succ B, pow_succ B]; ring
      rw [mul_assoc 255 _ (B ^ d), hrew, hB2] at hmulB
      have hstep1 : 512 * 2 * B ^ (d + 2) ≤
          255 * (2 * ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2))) :=
        le_trans hmulB (Nat.mul_le_mul_left 255 hb)
      have hstep1' : 512 * (2 * m + 1) ^ (2 * (d + 2)) ≤
          255 * ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2)) := by
        have hBp : B ^ (d + 2) = (2 * m + 1) ^ (2 * (d + 2)) := by dsimp [B]; rw [← pow_mul]
        rw [hBp] at hstep1
        linarith
      have h256 : 256 * m ^ (d + 2) < (2 * m + 1) ^ (d + 2) := by
        have h1 : 256 ≤ 2 ^ (d + 2) := by
          calc 256 = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 256 * m ^ (d + 2) ≤ 2 ^ (d + 2) * m ^ (d + 2) := Nat.mul_le_mul_right _ h1
          _ = (2 * m) ^ (d + 2) := (mul_pow 2 m (d + 2)).symm
          _ < (2 * m + 1) ^ (d + 2) := Nat.pow_lt_pow_left (by omega) (by omega)
      have h255 : 255 * (2 * m + 1) ^ (d + 2) < 256 * ((2 * m + 1) ^ (d + 2) - m ^ (d + 2)) := by
        generalize (2 * m + 1) ^ (d + 2) = X at h256 ⊢
        generalize m ^ (d + 2) = Y at h256 ⊢
        omega
      have hpos_rhs : 0 < (m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2) := by positivity
      have hfin : 256 * (2 * (2 * m + 1) ^ (3 * (d + 2))) <
          256 * ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2) *
            ((2 * m + 1) ^ (d + 2) - m ^ (d + 2))) := by
        calc 256 * (2 * (2 * m + 1) ^ (3 * (d + 2)))
            = (512 * (2 * m + 1) ^ (2 * (d + 2))) * (2 * m + 1) ^ (d + 2) := by
                rw [show 3 * (d + 2) = 2 * (d + 2) + (d + 2) by omega, pow_add]; ring
          _ ≤ (255 * ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2))) * (2 * m + 1) ^ (d + 2) :=
              Nat.mul_le_mul_right _ hstep1'
          _ = ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2)) * (255 * (2 * m + 1) ^ (d + 2)) := by ring
          _ < ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2)) *
                (256 * ((2 * m + 1) ^ (d + 2) - m ^ (d + 2))) :=
              Nat.mul_lt_mul_of_pos_left h255 hpos_rhs
          _ = 256 * ((m + 1) ^ (d + 2) * (4 * m + 1) ^ (d + 2) *
                ((2 * m + 1) ^ (d + 2) - m ^ (d + 2))) := by ring
      exact Nat.lt_of_mul_lt_mul_left hfin
    have hU := prefix_upper (2 * m) l (2 * m) le_rfl
    have hch := Nat.choose_succ_right_eq (3 * (2 * m) + 1) (2 * m)
    rw [show 3 * (2 * m) + 1 - 2 * m = 4 * m + 1 by omega] at hch
    have hch_pow : ((3 * (2 * m) + 1).choose (2 * m + 1)) ^ l * (2 * m + 1) ^ l =
        ((3 * (2 * m) + 1).choose (2 * m)) ^ l * (4 * m + 1) ^ l := by
      rw [← mul_pow, ← mul_pow, hch]
    have hVpos : 0 < ∑ i ∈ range (2 * m + 1), ((2 * m).choose i) ^ l := by
      rw [sum_range_succ]; exact Nat.add_pos_right _ (pow_pos (Nat.choose_pos (by omega)) l)
    have hC0pos : 0 < ((3 * (2 * m) + 1).choose (2 * m)) ^ l :=
      pow_pos (Nat.choose_pos (by omega)) l
    have hUpos : 0 < ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l := by
      rw [sum_range_succ]; exact Nat.add_pos_right _ hC0pos
    rw [sum_range_succ (fun i => ((3 * (2 * m) + 1).choose i) ^ l) (2 * m + 1)]
    have h2pow_eq1 : (2 * (2 * m) + 2) ^ l = 2 ^ l * (2 * m + 1) ^ l := by
      rw [show 2 * (2 * m) + 2 = 2 * (2 * m + 1) by omega, mul_pow]
    have h2pow_eq2 : (2 * m) ^ l = 2 ^ l * m ^ l := mul_pow 2 m l
    rw [h2pow_eq1, h2pow_eq2] at hU
    have hU' : (2 * m + 1) ^ l * ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l ≤
        m ^ l * ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l +
          (2 * m + 1) ^ l * ((3 * (2 * m) + 1).choose (2 * m)) ^ l := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ l by positivity)
      linarith
    have hmlt : m ^ l < (2 * m + 1) ^ l := Nat.pow_lt_pow_left (by omega) (by omega)
    have hU'' : ((2 * m + 1) ^ l - m ^ l) *
          ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l ≤
        (2 * m + 1) ^ l * ((3 * (2 * m) + 1).choose (2 * m)) ^ l := by
      have hsub : ((2 * m + 1) ^ l - m ^ l) *
            ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l +
          m ^ l * ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l =
          (2 * m + 1) ^ l * ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l := by
        rw [← add_mul, Nat.sub_add_cancel hmlt.le]
      linarith
    generalize ∑ i ∈ range (2 * m + 1), ((3 * (2 * m) + 1).choose i) ^ l = U at *
    generalize ∑ i ∈ range (2 * m + 2), ((2 * m + 1).choose i) ^ l = W at *
    generalize ∑ i ∈ range (2 * m + 1), ((2 * m).choose i) ^ l = V at *
    generalize ((3 * (2 * m) + 1).choose (2 * m)) ^ l = C0 at *
    generalize ((3 * (2 * m) + 1).choose (2 * m + 1)) ^ l = C1 at *
    have hlt1 : U * W < C1 * V := by
      have hprod := Nat.mul_le_mul hU'' hWV
      have hbig : ((m + 1) ^ l * (2 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l)) * (U * W) <
          ((m + 1) ^ l * (2 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l)) * (C1 * V) := by
        calc ((m + 1) ^ l * (2 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l)) * (U * W)
            = (2 * m + 1) ^ l * ((((2 * m + 1) ^ l - m ^ l) * U) * ((m + 1) ^ l * W)) := by ring
          _ ≤ (2 * m + 1) ^ l * (((2 * m + 1) ^ l * C0) * (2 * (2 * m + 1) ^ l * V)) :=
              Nat.mul_le_mul_left _ hprod
          _ = (C0 * V) * (2 * ((2 * m + 1) ^ l * (2 * m + 1) ^ l * (2 * m + 1) ^ l)) := by ring
          _ = (C0 * V) * (2 * (2 * m + 1) ^ (3 * l)) := by
              rw [show 3 * l = l + l + l by omega, pow_add, pow_add]
          _ < (C0 * V) * ((m + 1) ^ l * (4 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l)) :=
              Nat.mul_lt_mul_of_pos_left hpow (Nat.mul_pos hC0pos hVpos)
          _ = (C0 * (4 * m + 1) ^ l) * V * (m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l) := by ring
          _ = (C1 * (2 * m + 1) ^ l) * V * (m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l) := by
              rw [← hch_pow]
          _ = ((m + 1) ^ l * (2 * m + 1) ^ l * ((2 * m + 1) ^ l - m ^ l)) * (C1 * V) := by ring
      exact Nat.lt_of_mul_lt_mul_left hbig
    calc U * W < C1 * V := hlt1
      _ < U * V + C1 * V := Nat.lt_add_of_pos_left (Nat.mul_pos hUpos hVpos)
      _ = (U + C1) * V := (add_mul U C1 V).symm
  · apply ne_of_gt
    have hWV : 2 ^ (l - 1) * ∑ i ∈ range (2 * m + 2), ((2 * m + 1).choose i) ^ l <
        ∑ i ∈ range (2 * m + 3), ((2 * m + 2).choose i) ^ l := by
      rw [sum_choose_odd_pow, ← mul_assoc, ← pow_succ, show l - 1 + 1 = l by omega]
      rw [sum_range_succ' (fun i => ((2 * m + 2).choose i) ^ l) (2 * m + 2)]
      simp only [Nat.choose_zero_right, one_pow]
      have hsub : ∑ i ∈ range (m + 1), ((2 * m + 2).choose (i + 1)) ^ l ≤
          ∑ i ∈ range (2 * m + 2), ((2 * m + 2).choose (i + 1)) ^ l :=
        sum_le_sum_of_subset (range_mono (by omega))
      have hterm : 2 ^ l * ∑ i ∈ range (m + 1), ((2 * m + 1).choose i) ^ l ≤
          ∑ i ∈ range (m + 1), ((2 * m + 2).choose (i + 1)) ^ l := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [← mul_pow]
        apply Nat.pow_le_pow_left
        have hch := Nat.add_one_mul_choose_eq (2 * m + 1) i
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hch
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
        calc 2 * (2 * m + 1).choose i * (i + 1)
            = (2 * (i + 1)) * (2 * m + 1).choose i := by ring
          _ ≤ (2 * m + 2) * (2 * m + 1).choose i := Nat.mul_le_mul_right _ (by omega)
          _ = (2 * m + 2).choose (i + 1) * (i + 1) := hch
      omega
    have hpow : (2 * m + 2) ^ l + (4 * m + 3) ^ l ≤ 2 ^ (l - 1) * (2 * m + 2) ^ l := by
      let k := 2 * m + 1
      have hgoal_eq : ((k + 1) ^ l + (2 * k + 1) ^ l ≤ 2 ^ (l - 1) * (k + 1) ^ l) ↔
          ((2 * m + 2) ^ l + (4 * m + 3) ^ l ≤ 2 ^ (l - 1) * (2 * m + 2) ^ l) := by
        dsimp [k]
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
      rw [← hgoal_eq]
      obtain ⟨d, rfl⟩ : ∃ d, l = d + 2 := ⟨l - 2, by omega⟩
      have h2pow : 128 ≤ 2 ^ (d + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h127 : 127 * 2 ^ (d + 1) ≤ 128 * (2 ^ (d + 1) - 1) := by
        generalize 2 ^ (d + 1) = P at h2pow ⊢; omega
      have hb := binom_ge_2 (2 * k + 1) 1 d
      simp only [one_pow, mul_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hb
      have hpoly : 256 * (2 * (2 * k + 1) ^ 2) ≤
          127 * (2 * (2 * k + 1) ^ 2 + 2 * (d + 2) * (2 * k + 1) + (d + 2) * (d + 1)) := by
        have h2k : 2 * k ≤ d + 2 := by dsimp [k] at hkl ⊢; omega
        have hk1 : 1 ≤ k := by dsimp [k]; omega
        by_cases hk_one : k = 1
        · rw [hk_one]
          obtain ⟨v, rfl⟩ : ∃ v, d = v + 30 := ⟨d - 30, by omega⟩
          exact Nat.le.intro (show 256 * (2 * (2 * 1 + 1) ^ 2) +
            (127 * v ^ 2 + 8763 * v + 148046) = _ by ring)
        · obtain ⟨u, hu⟩ : ∃ u, k = u + 2 := ⟨k - 2, by omega⟩
          rw [hu] at h2k ⊢
          obtain ⟨v, hv⟩ : ∃ v, d + 2 = 2 * (u + 2) + v := ⟨d + 2 - 2 * (u + 2), by omega⟩
          have hd : d = 2 * u + 2 + v := by omega
          subst hd
          exact Nat.le.intro (show 256 * (2 * (2 * (u + 2) + 1) ^ 2) +
            (492 * u ^ 2 + 1016 * u * v + 1190 * u + 127 * v ^ 2 + 2159 * v + 154) = _ by ring)
      have hmulA := Nat.mul_le_mul_right ((2 * k + 1) ^ d) hpoly
      have hrew : (2 * (2 * k + 1) ^ 2 + 2 * (d + 2) * (2 * k + 1) + (d + 2) * (d + 1)) *
            (2 * k + 1) ^ d =
          2 * (2 * k + 1) ^ (d + 2) + 2 * (d + 2) * (2 * k + 1) ^ (d + 1) +
            (d + 2) * (d + 1) * (2 * k + 1) ^ d := by
        rw [show d + 2 = d + 1 + 1 by omega, pow_succ, pow_succ]; ring
      have hA2 : 256 * (2 * (2 * k + 1) ^ 2) * (2 * k + 1) ^ d =
          256 * 2 * (2 * k + 1) ^ (d + 2) := by
        rw [show d + 2 = d + 1 + 1 by omega, pow_succ, pow_succ]; ring
      rw [mul_assoc 127 _ ((2 * k + 1) ^ d), hrew, hA2] at hmulA
      have hstep1 : 256 * 2 * (2 * k + 1) ^ (d + 2) ≤ 127 * (2 * (2 * (k + 1)) ^ (d + 2)) :=
        le_trans hmulA (Nat.mul_le_mul_left 127 hb)
      rw [mul_pow 2 (k + 1) (d + 2)] at hstep1
      have hstep2 : 256 * 2 * (2 * k + 1) ^ (d + 2) * 2 ^ (d + 1) ≤
          128 * (2 ^ (d + 1) - 1) * (2 * 2 ^ (d + 2) * (k + 1) ^ (d + 2)) := by
        calc 256 * 2 * (2 * k + 1) ^ (d + 2) * 2 ^ (d + 1)
            ≤ 127 * (2 * (2 ^ (d + 2) * (k + 1) ^ (d + 2))) * 2 ^ (d + 1) :=
              Nat.mul_le_mul_right _ hstep1
          _ = (127 * 2 ^ (d + 1)) * (2 * 2 ^ (d + 2) * (k + 1) ^ (d + 2)) := by ring
          _ ≤ (128 * (2 ^ (d + 1) - 1)) * (2 * 2 ^ (d + 2) * (k + 1) ^ (d + 2)) :=
              Nat.mul_le_mul_right _ h127
      have hpos : 0 < 128 * 2 * 2 ^ (d + 2) := by positivity
      have hstep3 : (2 * k + 1) ^ (d + 2) ≤ (2 ^ (d + 1) - 1) * (k + 1) ^ (d + 2) := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        have e1 : 128 * 2 * 2 ^ (d + 2) * (2 * k + 1) ^ (d + 2) =
            256 * 2 * (2 * k + 1) ^ (d + 2) * 2 ^ (d + 1) := by
          rw [show d + 2 = (d + 1) + 1 by omega, pow_succ 2 (d + 1)]; ring
        have e2 : 128 * 2 * 2 ^ (d + 2) * ((2 ^ (d + 1) - 1) * (k + 1) ^ (d + 2)) =
            128 * (2 ^ (d + 1) - 1) * (2 * 2 ^ (d + 2) * (k + 1) ^ (d + 2)) := by ring
        rw [e1, e2]; exact hstep2
      have hsub1 : (2 ^ (d + 1) - 1) * (k + 1) ^ (d + 2) + (k + 1) ^ (d + 2) =
          2 ^ (d + 1) * (k + 1) ^ (d + 2) := by
        calc (2 ^ (d + 1) - 1) * (k + 1) ^ (d + 2) + (k + 1) ^ (d + 2)
            = (2 ^ (d + 1) - 1 + 1) * (k + 1) ^ (d + 2) := by ring
          _ = 2 ^ (d + 1) * (k + 1) ^ (d + 2) := by rw [Nat.sub_add_cancel (by omega)]
      rw [show d + 2 - 1 = d + 1 by omega]
      linarith
    have hch := Nat.choose_succ_right_eq (3 * (2 * m + 1) + 1) (2 * m + 1)
    rw [show 3 * (2 * m + 1) + 1 - (2 * m + 1) = 4 * m + 3 by omega] at hch
    have hch_pow : ((3 * (2 * m + 1) + 1).choose (2 * m + 2)) ^ l * (2 * m + 2) ^ l =
        ((3 * (2 * m + 1) + 1).choose (2 * m + 1)) ^ l * (4 * m + 3) ^ l := by
      rw [← mul_pow, ← mul_pow, hch]
    have hC0le : ((3 * (2 * m + 1) + 1).choose (2 * m + 1)) ^ l ≤
        ∑ i ∈ range (2 * m + 2), ((3 * (2 * m + 1) + 1).choose i) ^ l :=
      single_le_sum (f := fun i => ((3 * (2 * m + 1) + 1).choose i) ^ l)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hUpos : 0 < ∑ i ∈ range (2 * m + 2), ((3 * (2 * m + 1) + 1).choose i) ^ l := by
      rw [sum_range_succ]; exact Nat.add_pos_right _ (pow_pos (Nat.choose_pos (by omega)) l)
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        show 2 * m + 1 + 2 = 2 * m + 3 by omega]
    rw [sum_range_succ (fun i => ((3 * (2 * m + 1) + 1).choose i) ^ l) (2 * m + 2)]
    generalize ∑ i ∈ range (2 * m + 2), ((3 * (2 * m + 1) + 1).choose i) ^ l = U at *
    generalize ∑ i ∈ range (2 * m + 3), ((2 * m + 2).choose i) ^ l = W at *
    generalize ∑ i ∈ range (2 * m + 2), ((2 * m + 1).choose i) ^ l = V at *
    generalize ((3 * (2 * m + 1) + 1).choose (2 * m + 1)) ^ l = C0 at *
    generalize ((3 * (2 * m + 1) + 1).choose (2 * m + 2)) ^ l = C1 at *
    have hbig : (2 * m + 2) ^ l * ((U + C1) * V) < (2 * m + 2) ^ l * (U * W) := by
      calc (2 * m + 2) ^ l * ((U + C1) * V)
          = ((2 * m + 2) ^ l * U + C1 * (2 * m + 2) ^ l) * V := by ring
        _ = ((2 * m + 2) ^ l * U + C0 * (4 * m + 3) ^ l) * V := by rw [hch_pow]
        _ ≤ ((2 * m + 2) ^ l * U + U * (4 * m + 3) ^ l) * V :=
            Nat.mul_le_mul_right V (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC0le) _)
        _ = (((2 * m + 2) ^ l + (4 * m + 3) ^ l) * U) * V := by ring
        _ ≤ ((2 ^ (l - 1) * (2 * m + 2) ^ l) * U) * V :=
            Nat.mul_le_mul_right V (Nat.mul_le_mul_right U hpow)
        _ = ((2 * m + 2) ^ l * U) * (2 ^ (l - 1) * V) := by ring
        _ < ((2 * m + 2) ^ l * U) * W :=
            Nat.mul_lt_mul_of_pos_left hWV (Nat.mul_pos (by positivity) hUpos)
        _ = (2 * m + 2) ^ l * (U * W) := by ring
    exact Nat.lt_of_mul_lt_mul_left hbig

private lemma prefix_bound_tight (k l : ℕ) (hl : 4 ≤ l) (h : ℝ)
    (hh : ((k : ℝ) + 1) * h = 1) (hh0 : 0 ≤ h) :
    (2 : ℝ) ^ l * ((3 * k + 1).choose k : ℝ) ^ l ≤
      ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
        (∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l) := by
  let w (i : ℕ) := ((3 * k + 1).choose i : ℝ) ^ l
  let v (i : ℕ) := if i = 0 then (0 : ℝ) else w (i - 1)
  let u (i : ℕ) := (k : ℝ) + 1 - i
  have w0 (i) : 0 ≤ w i := by unfold w; positivity
  have h2l_gt : (1 : ℝ) < (2 : ℝ) ^ l := by
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ l := by
      have : 2 ^ 4 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      exact_mod_cast this
    linarith
  have hle1 : h ≤ 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have b (i : ℕ) (hi : i ∈ range (k + 1)) :
      (2 : ℝ) ^ l * v i ≤ w i ∧
        w i - (2 : ℝ) ^ l * v i ≤ (l : ℝ) * h * ((3 / 2 * u i - 1 / 2) * w i) := by
    cases i with
    | zero =>
      have hl4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hw : (1 : ℝ) ≤ (l : ℝ) * h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) := by
        have hstep : h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) = 3 / 2 - h / 2 := by
          linear_combination (3 / 2 : ℝ) * hh
        rw [mul_assoc, hstep]
        nlinarith
      simp only [v, if_true, u, Nat.cast_zero, sub_zero, mul_zero]
      rw [← mul_assoc]
      exact ⟨w0 0, le_mul_of_one_le_left (w0 0) hw⟩
    | succ i =>
      have ik : i + 1 ≤ k := by simpa using hi
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast ik
      let q := 2 * ((i : ℝ) + 1) / (3 * k + 1 - i)
      have pos : 0 < 3 * (k : ℝ) + 1 - i := by linarith
      have q0 : 0 ≤ q := div_nonneg (by positivity) pos.le
      have q1 : q ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
      have qa : 1 - q ≤ h * (3 / 2 * u (i + 1) - 1 / 2) := by
        have hsub : 1 - q = (3 * ((k : ℝ) - i) - 1) / (3 * k + 1 - i) := by
          unfold q; field_simp [pos.ne']; ring
        rw [hsub, div_le_iff₀ pos]
        have hu_eq : 3 / 2 * u (i + 1) - 1 / 2 = (3 * ((k : ℝ) - i) - 1) / 2 := by
          unfold u; push_cast; ring
        rw [hu_eq]
        have hnum : 0 ≤ 3 * ((k : ℝ) - i) - 1 := by linarith
        have hden : 2 * ((k : ℝ) + 1) ≤ 3 * (k : ℝ) + 1 - i := by linarith
        have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg hh0 hnum)
        have hcancel : h * (3 * ((k : ℝ) - i) - 1) * (2 * ((k : ℝ) + 1)) =
            2 * (3 * ((k : ℝ) - i) - 1) := by
          linear_combination 2 * (3 * ((k : ℝ) - i) - 1) * hh
        linarith
      have eq : q * ((3 * k + 1).choose (i + 1) : ℝ) = 2 * ((3 * k + 1).choose i : ℝ) := by
        have ch := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) i)
        push_cast [Nat.cast_sub (show i ≤ 3 * k + 1 by omega)] at ch
        unfold q
        rw [div_mul_eq_mul_div, div_eq_iff pos.ne']
        linarith only [ch]
      have e : (2 : ℝ) ^ l * v (i + 1) = q ^ l * w (i + 1) := by
        simp only [v, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, w, ← mul_pow, eq]
      have hq := one_add_mul_le_pow (a := q - 1) (by linarith) l
      rw [show 1 + (q - 1) = q by ring] at hq
      constructor
      · rw [e]
        exact mul_le_of_le_one_left (w0 _) (pow_le_one₀ q0 q1)
      · rw [e, ← one_sub_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (w0 _)
        linarith only [hq, mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg (α := ℝ) l)]
  have vs : ∑ i ∈ range (k + 1), v i = ∑ i ∈ range k, w i := by
    rw [sum_range_succ']; simp [v]
  have ws : ∑ i ∈ range (k + 1), u i * v i =
      (∑ i ∈ range (k + 1), u i * w i) - ∑ i ∈ range (k + 1), w i := by
    rw [sum_range_succ', ← sum_sub_distrib, sum_range_succ]
    have eq (i : ℕ) : u (i + 1) * v (i + 1) = u i * w i - w i := by
      simp [u, v]; ring
    simp only [eq, v, if_true, mul_zero, add_zero]
    have uk : u k = 1 := by unfold u; ring
    rw [uk, one_mul, sub_self, add_zero]
  have hW : ((2 : ℝ) ^ l - 1) * (∑ i ∈ range (k + 1), u i * w i) ≤
      (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), w i := by
    have h1 : (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), u i * v i ≤ ∑ i ∈ range (k + 1), u i * w i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hik : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa using hi)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b i hi).1 (by unfold u; linarith)
    rw [ws] at h1
    linarith
  have hW' : ∑ i ∈ range (k + 1), u i * w i ≤
      ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hlin : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i ≤
      (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    have hexp : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i =
        3 / 2 * (∑ i ∈ range (k + 1), u i * w i) - 1 / 2 * (∑ i ∈ range (k + 1), w i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hexp]
    have hcoeff : 3 / 2 * ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) - 1 / 2 =
        ((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1) := by
      field_simp [(show (2 : ℝ) ^ l - 1 ≠ 0 by linarith)]; ring
    linarith [hW', congrArg (fun x => x * ∑ i ∈ range (k + 1), w i) hcoeff]
  have est := sum_le_sum (s := range (k + 1)) (fun i hi => (b i hi).2)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, vs] at est
  have eq := sum_range_succ w k
  change (2 : ℝ) ^ l * w k ≤
    ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
      ∑ i ∈ range (k + 1), w i
  have hscale := mul_le_mul_of_nonneg_left hlin (show 0 ≤ (l : ℝ) * h by positivity)
  linarith only [est, hscale, congrArg (fun a : ℝ => (2 : ℝ) ^ l * a) eq]

private lemma two_pow_32 (l : ℕ) (hl : 32 ≤ l) : 1024 * (l : ℝ) ≤ (2 : ℝ) ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    have hj32 : (32 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

set_option maxHeartbeats 1000000 in
private theorem cubic_shell_no_tie (l k : ℕ) (hl : 32 ≤ l) (hk : l ^ 3 ≤ (k + 1) ^ 2) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  let p : ℝ := l
  let h : ℝ := ((k : ℝ) + 1)⁻¹
  let a := (p - 1) * (p - 2) * (p + 1) / 24
  let b := p ^ 4 / 100
  let d := a - 10 * h * b
  let Q := 1 - h / 2
  let C := p * (1 - (p - 1) * h / 2) + d * (3 * h ^ 2 - 2 * p * h ^ 3)
  let U := ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l
  let V := ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l
  let W := ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l
  let Y := ∑ i ∈ range (k + 2), ((3 * k + 1).choose i : ℝ) ^ l
  have hl' : 1 ≤ l := by omega
  have hl4 : 4 ≤ l := by omega
  have hp : 0 < p := by unfold p; positivity
  have hh : ((k : ℝ) + 1) * h = 1 := mul_inv_cancel₀ (by positivity)
  have hh0 : 0 < h := by unfold h; positivity
  have hw : p ^ 3 * h ^ 2 ≤ 1 := by
    have hi : p ^ 3 ≤ ((k : ℝ) + 1) ^ 2 := by unfold p; exact_mod_cast hk
    have he : ((k : ℝ) + 1) ^ 2 * h ^ 2 = 1 := by rw [← mul_pow, hh, one_pow]
    linarith only [he, mul_le_mul_of_nonneg_right hi (sq_nonneg h)]
  have hp32 : 32 ≤ p := by unfold p; exact_mod_cast hl
  have hph : p * h ≤ 1 / 4 := by
    have hz : (p * h) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      linarith only [hw, mul_le_mul_of_nonneg_right hp32 (show 0 ≤ p ^ 2 * h ^ 2 by positivity)]
    nlinarith
  have h2 : h ≤ 2 := by nlinarith
  have hd0 : 0 ≤ d := by
    dsimp only [d, a, b]
    linarith only [mul_le_mul_of_nonneg_right hph (show 0 ≤ p ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hp32 (show 0 ≤ p ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hp32 hp.le, hp]
  have ht : 1024 * p ≤ (2 : ℝ) ^ l := two_pow_32 l hl
  have hc : p * (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) <
      C * (2 : ℝ) ^ l := by
    have hq : p * (Q ^ l + 5 * h / 2048) < C := by
      have hq1 := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.quadratic l h hh0.le h2
      change Q ^ l ≤ 1 - p * h / 2 + p * (p - 1) * h ^ 2 / 8 at hq1
      have e : 2 * a * p ≤ p ^ 4 / 12 := by
        dsimp only [a]
        linarith only [mul_le_mul_of_nonneg_right hp32 hp.le, show 0 ≤ p ^ 3 by positivity, hp]
      dsimp only [C, d, b, a] at e ⊢
      linarith only [mul_le_mul_of_nonneg_left hq1 hp.le,
        mul_le_mul_of_nonneg_right e (show 0 ≤ h ^ 3 by positivity),
        mul_le_mul_of_nonneg_right hph (show 0 ≤ p * h by positivity),
        mul_le_mul_of_nonneg_right hw (show 0 ≤ p * h by positivity),
        mul_le_mul_of_nonneg_right hp32 (show 0 ≤ p * h ^ 2 by positivity),
        show 0 < p * h by positivity, show 0 ≤ h ^ 2 by positivity,
        show 0 ≤ p ^ 5 * h ^ 4 by positivity]
    have h2l_gt : (32768 : ℝ) ≤ (2 : ℝ) ^ l := by linarith
    have hrat : ((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hb1 : 1 - p * h / 2 ≤ Q ^ l := by
      have eq := one_add_mul_le_pow (a := -h / 2) (by linarith) l
      change 1 + (l : ℝ) * (-h / 2) ≤ (1 + -h / 2) ^ l at eq
      rw [show 1 + -h / 2 = Q by unfold Q; ring] at eq
      change 1 - p * h / 2 ≤ Q ^ l
      unfold p; linarith
    have hb2 : Q ^ l ≤ 1 :=
      pow_le_one₀ (show 0 ≤ Q by unfold Q; linarith) (show Q ≤ 1 by unfold Q; linarith)
    have hrat_mul : p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h ≤ 2 * p * h := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hp.le) hh0.le
      linarith
    have hQ_pos : 0 ≤ Q ^ l := pow_nonneg (by unfold Q; linarith) l
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hq (show 0 < (2 : ℝ) ^ l by positivity))
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat_mul hQ_pos) hp.le
    linarith only [hm1, mul_le_mul_of_nonneg_right ht (show 0 ≤ p * h by positivity),
      mul_le_mul_of_nonneg_left hb1 hp.le,
      mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 2 * p ^ 2 * h by positivity)]
  have hg : C * (2 : ℝ) ^ l * V ≤ p * W :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.growth
      k l hl' p h a b d rfl hh hh0.le hph rfl rfl rfl hd0
  have hu : 0 < U :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.positive_sum _ _ _
  have hv : 0 < V :=
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP.positive_sum _ _ _
  have e : ((3 * k + 1).choose (k + 1) : ℝ) = Q * (2 * ((3 * k + 1).choose k : ℝ)) := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) k)
    push_cast [Nat.cast_sub (show k ≤ 3 * k + 1 by omega)] at ch
    unfold Q
    linear_combination h * ch + (2 * ((3 * k + 1).choose k : ℝ) - ((3 * k + 1).choose (k + 1) : ℝ)) * hh
  have hq : 0 ≤ Q := by
    have h1 : h ≤ 1 := by nlinarith [show (0 : ℝ) ≤ k by positivity]
    unfold Q; linarith
  have hy : Y ≤ (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U := by
    unfold Y
    rw [sum_range_succ, e, mul_pow, mul_pow, add_mul, one_mul, mul_assoc (Q ^ l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_bound_tight k l hl4 h hh hh0.le) (pow_nonneg hq _))
  have cmp : p * Y < C * (2 : ℝ) ^ l * U := by
    calc p * Y
        ≤ p * ((1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U) :=
          mul_le_mul_of_nonneg_left hy hp.le
      _ = (p * (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h))) * U := by ring
      _ < (C * (2 : ℝ) ^ l) * U := mul_lt_mul_of_pos_right hc hu
  have hlt : Y * V < U * W := by
    have h1 : p * (Y * V) < p * (U * W) := by
      calc p * (Y * V) = (p * Y) * V := by ring
        _ < (C * (2 : ℝ) ^ l * U) * V := mul_lt_mul_of_pos_right cmp hv
        _ = U * (C * (2 : ℝ) ^ l * V) := by ring
        _ ≤ U * (p * W) := mul_le_mul_of_nonneg_left hg hu.le
        _ = p * (U * W) := by ring
    exact lt_of_mul_lt_mul_left h1 hp.le
  have hnat : (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
      (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) := by
    unfold Y V U W at hlt
    exact_mod_cast hlt
  exact hnat.ne'

def H1 : Prop := ∀ l k : ℕ, 8 ≤ l → l < 32 → 1 ≤ k → (k + 1) ^ 2 < 2 * l ^ 3 →
  (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l)

def H2 : Prop := ∀ l k : ℕ, 32 ≤ l → l < 2 * k → (k + 1) ^ 2 < l ^ 3 →
  (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 l k hl hk hbound
  by_cases hl32 : l < 32
  · exact h1 l k hl hl32 hk hbound
  · have h32 : 32 ≤ l := by omega
    rcases le_or_gt (2 * k) l with hkl | hkl
    · exact high_power_no_tie l k h32 hk hkl
    · rcases le_or_gt (l ^ 3) ((k + 1) ^ 2) with hcub | hcub
      · exact cubic_shell_no_tie l k h32 hcub
      · exact h2 l k h32 hkl hcub

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1
