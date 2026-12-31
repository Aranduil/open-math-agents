import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a2c212db41a13dbbef496be73b0e9060062f8b1/reductions/Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.lean

private def rs : List ℕ := [144199, 144415, 144431, 144667, 144711, 145179, 145439, 145691, 145727, 145735, 146203, 146207, 146459, 146463, 146735, 146751, 146971, 146975, 147227, 159815, 160027, 160047, 160063, 160283, 160287, 160543, 160583, 160795, 160799, 161051, 161095, 161327, 161563, 161855, 162075, 162111, 162587, 162623, 162879, 163099, 163119, 163135, 163359, 163611, 176199, 176447, 176687, 176967, 177183, 177435, 177455, 177695, 177711, 177947, 178203, 178207, 178223, 178503, 178971, 178975, 179007, 179231, 179263, 179503, 179519, 179743, 179995, 180031, 192583, 192815, 192831, 193055, 193071, 193563, 193567, 193819, 193839, 193863, 194079, 194331, 194843, 194879, 194887, 195355, 195391, 195615, 195647, 195867, 195887, 196123, 196127, 196143, 196379, 208967, 209199, 209215]

private theorem empty : rs.filter (fun x => decide (x % 2 = 0)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n he _ _ h
  have hp : n % 262144 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd n (show 2 ∣ 262144 by decide), he]
  have hin : n % 262144 ∈ rs.filter (fun x => decide (x % 2 = 0)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hp⟩
  rw [empty] at hin
  exact False.elim (List.not_mem_nil hin)
