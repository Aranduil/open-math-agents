import OMAReductions.R_oeis_a177356_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- At layer b = n + k, a step doubles the current value modulo b + 1.
Every start below n reaches a value below 150 at layer 150.
The lists below record the distinct possible values at selected layers.
Each check advances *every* value in the preceding list, so merging
trajectories never discards a case. Only zero remains at layer 12230. -/

open OMA.S_oeis_a177356 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a177356_R2_H1_R1_H1_R1.H1 := by
  intro n z hn _ _ _ hz _ _
  have bound (k : ℕ) : rumorSeq 2 n z k < n + k := by
    cases k with
    | zero => exact hz
    | succ k =>
      rw [rumorSeq, Nat.add_comm n (k + 1)]
      exact Nat.mod_lt _ (by omega)
  have shift (k d : ℕ) : rumorSeq 2 n z (k + d) =
      rumorSeq 2 (n + k) (rumorSeq 2 n z k) d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, rumorSeq, ih]
      conv_rhs => rw [rumorSeq]
      rw [show k + d + 1 + n = d + 1 + (n + k) by omega]
  let reach (b : ℕ) (S : List ℕ) := ∃ k, n + k = b ∧ rumorSeq 2 n z k ∈ S
  have advance {b : ℕ} {S T : List ℕ} (d : ℕ) (hs : reach b S)
      (step : ∀ y ∈ S, rumorSeq 2 b y d ∈ T) : reach (b + d) T := by
    obtain ⟨k, rfl, hk⟩ := hs
    exact ⟨k + d, (Nat.add_assoc n k d).symm, (shift k d).symm ▸ step _ hk⟩
  have h0 : reach 150 (List.range 150) := by
    have h : n + (150 - n) = 150 := by omega
    exact ⟨150 - n, h, List.mem_range.mpr ((bound _).trans_eq h)⟩
  have h1 : reach 156 [0, 2, 4, 6, 10, 14, 16, 20, 24, 26, 28, 30, 32,
        34, 36, 38, 42, 46, 48, 52, 56, 58, 60, 62, 64, 66,
        68, 70, 74, 78, 80, 84, 88, 90, 92, 94, 96, 98, 100,
        102, 106, 110, 112, 116, 120, 122, 124, 128, 130, 132, 134, 138,
        142, 144, 148, 152, 154] :=
    advance 6 h0 (by decide +kernel)
  have h2 : reach 172 [0, 12, 30, 42, 44, 54, 56, 58, 116, 118, 120, 130, 132,
        144, 160, 162, 170] :=
    advance 16 h1 (by decide +kernel)
  have h3 : reach 220 [0, 38, 80, 92, 130, 142, 184, 216] :=
    advance 48 h2 (by decide +kernel)
  have h4 : reach 340 [0, 80, 86, 262] :=
    advance 120 h3 (by decide +kernel)
  have h5 : reach 660 [0, 246, 416] :=
    advance 320 h4 (by decide +kernel)
  have h6 : reach 980 [0, 332, 650] :=
    advance 320 h5 (by decide +kernel)
  have h7 : reach 1300 [0, 572, 730] :=
    advance 320 h6 (by decide +kernel)
  have h8 : reach 1620 [0, 600] :=
    advance 320 h7 (by decide +kernel)
  have h9 : reach 1940 [0, 1796] :=
    advance 320 h8 (by decide +kernel)
  have h10 : reach 2260 [0, 1426] :=
    advance 320 h9 (by decide +kernel)
  have h11 : reach 2580 [0, 1656] :=
    advance 320 h10 (by decide +kernel)
  have h12 : reach 2900 [0, 1022] :=
    advance 320 h11 (by decide +kernel)
  have h13 : reach 3220 [0, 2014] :=
    advance 320 h12 (by decide +kernel)
  have h14 : reach 3540 [0, 356] :=
    advance 320 h13 (by decide +kernel)
  have h15 : reach 3860 [0, 1630] :=
    advance 320 h14 (by decide +kernel)
  have h16 : reach 4180 [0, 1322] :=
    advance 320 h15 (by decide +kernel)
  have h17 : reach 4500 [0, 4350] :=
    advance 320 h16 (by decide +kernel)
  have h18 : reach 4820 [0, 18] :=
    advance 320 h17 (by decide +kernel)
  have h19 : reach 5140 [0, 2364] :=
    advance 320 h18 (by decide +kernel)
  have h20 : reach 5460 [0, 4272] :=
    advance 320 h19 (by decide +kernel)
  have h21 : reach 5780 [0, 4128] :=
    advance 320 h20 (by decide +kernel)
  have h22 : reach 6100 [0, 4476] :=
    advance 320 h21 (by decide +kernel)
  have h23 : reach 6420 [0, 6232] :=
    advance 320 h22 (by decide +kernel)
  have h24 : reach 6740 [0, 3548] :=
    advance 320 h23 (by decide +kernel)
  have h25 : reach 7060 [0, 650] :=
    advance 320 h24 (by decide +kernel)
  have h26 : reach 7380 [0, 5968] :=
    advance 320 h25 (by decide +kernel)
  have h27 : reach 7700 [0, 4090] :=
    advance 320 h26 (by decide +kernel)
  have h28 : reach 8020 [0, 3518] :=
    advance 320 h27 (by decide +kernel)
  have h29 : reach 8340 [0, 2962] :=
    advance 320 h28 (by decide +kernel)
  have h30 : reach 8660 [0, 8396] :=
    advance 320 h29 (by decide +kernel)
  have h31 : reach 8980 [0, 3704] :=
    advance 320 h30 (by decide +kernel)
  have h32 : reach 9300 [0, 4998] :=
    advance 320 h31 (by decide +kernel)
  have h33 : reach 9620 [0, 3350] :=
    advance 320 h32 (by decide +kernel)
  have h34 : reach 9940 [0, 6366] :=
    advance 320 h33 (by decide +kernel)
  have h35 : reach 10260 [0, 10046] :=
    advance 320 h34 (by decide +kernel)
  have h36 : reach 10580 [0, 6224] :=
    advance 320 h35 (by decide +kernel)
  have h37 : reach 10900 [0, 9630] :=
    advance 320 h36 (by decide +kernel)
  have h38 : reach 11220 [0, 1586] :=
    advance 320 h37 (by decide +kernel)
  have h39 : reach 11540 [0, 10450] :=
    advance 320 h38 (by decide +kernel)
  have h40 : reach 11860 [0, 11526] :=
    advance 320 h39 (by decide +kernel)
  have h41 : reach 12180 [0, 1382] :=
    advance 320 h40 (by decide +kernel)
  have h42 : reach 12230 [0] :=
    advance 50 h41 (by decide +kernel)
  obtain ⟨k, _, hk⟩ := h42
  exact ⟨k, List.mem_singleton.mp hk⟩
