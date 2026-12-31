import OMAReductions.R_oeis_a177356_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- At layer b = n + k, a step doubles the current value modulo b + 1.
Every start below n reaches a value below 300 at layer 300.
The lists below record the distinct possible values at selected layers.
Each check advances *every* value in the preceding list, so merging
trajectories never discards a case. Only zero remains at layer 12230. -/

open OMA.S_oeis_a177356 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a177356_R2_H1_R1_H1_R1.H2 := by
  intro n z _ hn _ _ _ hz _ _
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
  have h0 : reach 300 (List.range 300) := by
    have h : n + (300 - n) = 300 := by omega
    exact ⟨300 - n, h, List.mem_range.mpr ((bound _).trans_eq h)⟩
  have h1 : reach 306 [0, 6, 8, 12, 14, 20, 22, 30, 32, 38, 40, 44, 46,
        52, 54, 62, 64, 70, 72, 76, 78, 84, 86, 94, 96, 102,
        104, 108, 110, 116, 118, 126, 128, 134, 136, 140, 142, 148, 150,
        158, 160, 166, 168, 172, 174, 180, 182, 190, 192, 198, 200, 204,
        206, 212, 214, 222, 224, 230, 232, 236, 238, 244, 246, 254, 256,
        262, 264, 268, 270, 276, 278, 286, 288, 294, 296, 302] :=
    advance 6 h0 (by decide +kernel)
  have h2 : reach 322 [0, 6, 8, 30, 32, 62, 68, 70, 94, 96, 100, 102, 126,
        128, 134, 136, 156, 158, 160, 164, 166, 168, 188, 190, 196, 198,
        222, 224, 228, 230, 254, 256, 262, 292, 294, 318] :=
    advance 16 h1 (by decide +kernel)
  have h3 : reach 370 [0, 44, 54, 76, 86, 96, 110, 118, 136, 148, 158, 214, 224,
        236, 254, 262, 276, 296, 318, 328] :=
    advance 48 h2 (by decide +kernel)
  have h4 : reach 490 [0, 118, 128, 164, 228, 264, 328, 448] :=
    advance 120 h3 (by decide +kernel)
  have h5 : reach 810 [0, 96, 174, 638, 716] :=
    advance 320 h4 (by decide +kernel)
  have h6 : reach 1130 [0, 118, 140, 992, 1014] :=
    advance 320 h5 (by decide +kernel)
  have h7 : reach 1450 [0, 30, 126, 1326, 1422] :=
    advance 320 h6 (by decide +kernel)
  have h8 : reach 1770 [0, 384, 1120, 1388] :=
    advance 320 h7 (by decide +kernel)
  have h9 : reach 2090 [0, 502, 686, 1406] :=
    advance 320 h8 (by decide +kernel)
  have h10 : reach 2410 [0, 22, 478, 2390] :=
    advance 320 h9 (by decide +kernel)
  have h11 : reach 2730 [0, 36, 2696] :=
    advance 320 h10 (by decide +kernel)
  have h12 : reach 3050 [0, 3038] :=
    advance 320 h11 (by decide +kernel)
  have h13 : reach 3370 [0, 1356] :=
    advance 320 h12 (by decide +kernel)
  have h14 : reach 3690 [0, 3368] :=
    advance 320 h13 (by decide +kernel)
  have h15 : reach 4010 [0, 3844] :=
    advance 320 h14 (by decide +kernel)
  have h16 : reach 4330 [0, 3990] :=
    advance 320 h15 (by decide +kernel)
  have h17 : reach 4650 [0, 1054] :=
    advance 320 h16 (by decide +kernel)
  have h18 : reach 4970 [0, 4712] :=
    advance 320 h17 (by decide +kernel)
  have h19 : reach 5290 [0, 3774] :=
    advance 320 h18 (by decide +kernel)
  have h20 : reach 5610 [0, 4260] :=
    advance 320 h19 (by decide +kernel)
  have h21 : reach 5930 [0, 542] :=
    advance 320 h20 (by decide +kernel)
  have h22 : reach 6250 [0, 4520] :=
    advance 320 h21 (by decide +kernel)
  have h23 : reach 6570 [0, 5174] :=
    advance 320 h22 (by decide +kernel)
  have h24 : reach 6890 [0, 2422] :=
    advance 320 h23 (by decide +kernel)
  have h25 : reach 7210 [0, 7070] :=
    advance 320 h24 (by decide +kernel)
  have h26 : reach 7530 [0, 768] :=
    advance 320 h25 (by decide +kernel)
  have h27 : reach 7850 [0, 6188] :=
    advance 320 h26 (by decide +kernel)
  have h28 : reach 8170 [0, 6472] :=
    advance 320 h27 (by decide +kernel)
  have h29 : reach 8490 [0, 8462] :=
    advance 320 h28 (by decide +kernel)
  have h30 : reach 8810 [0, 5548] :=
    advance 320 h29 (by decide +kernel)
  have h31 : reach 9130 [0, 8616] :=
    advance 320 h30 (by decide +kernel)
  have h32 : reach 9450 [0, 7360] :=
    advance 320 h31 (by decide +kernel)
  have h33 : reach 9770 [0, 1614] :=
    advance 320 h32 (by decide +kernel)
  have h34 : reach 10090 [0, 5124] :=
    advance 320 h33 (by decide +kernel)
  have h35 : reach 10410 [0, 1192] :=
    advance 320 h34 (by decide +kernel)
  have h36 : reach 10730 [0, 7310] :=
    advance 320 h35 (by decide +kernel)
  have h37 : reach 11050 [0, 7230] :=
    advance 320 h36 (by decide +kernel)
  have h38 : reach 11370 [0, 10102] :=
    advance 320 h37 (by decide +kernel)
  have h39 : reach 11690 [0, 3684] :=
    advance 320 h38 (by decide +kernel)
  have h40 : reach 12010 [0, 6550] :=
    advance 320 h39 (by decide +kernel)
  have h41 : reach 12230 [0] :=
    advance 220 h40 (by decide +kernel)
  obtain ⟨k, _, hk⟩ := h41
  exact ⟨k, List.mem_singleton.mp hk⟩
