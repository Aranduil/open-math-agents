import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  OMA.R_mo_191889_R3_H4_R1.block
  OMA.R_mo_191889_R3_H4_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H4_R1

private abbrev B := OMA.R_mo_191889_R3_H4_R1.block OMA.R_mo_191889_R3_H4_R1.atShape
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H4_R1.atShape i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H4_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 46802 6 = true := by decide +kernel
private theorem c1 : B 46866 6 = true := by decide +kernel
private theorem c2 : B 46930 6 = true := by decide +kernel
private theorem c3 : B 46994 6 = true := by decide +kernel
private theorem c4 : B 47058 6 = true := by decide +kernel
private theorem c5 : B 47122 6 = true := by decide +kernel
private theorem c6 : B 47186 6 = true := by decide +kernel
private theorem c7 : B 47250 6 = true := by decide +kernel
private theorem c8 : B 47314 6 = true := by decide +kernel
private theorem c9 : B 47378 6 = true := by decide +kernel
private theorem c10 : B 47442 6 = true := by decide +kernel
private theorem c11 : B 47506 6 = true := by decide +kernel
private theorem c12 : B 47570 6 = true := by decide +kernel
private theorem c13 : B 47634 6 = true := by decide +kernel
private theorem c14 : B 47698 6 = true := by decide +kernel
private theorem c15 : B 47762 6 = true := by decide +kernel
private theorem c16 : B 47826 6 = true := by decide +kernel
private theorem c17 : B 47890 6 = true := by decide +kernel
private theorem c18 : B 47954 6 = true := by decide +kernel
private theorem c19 : B 48018 6 = true := by decide +kernel
private theorem c20 : B 48082 6 = true := by decide +kernel
private theorem c21 : B 48146 6 = true := by decide +kernel
private theorem c22 : B 48210 6 = true := by decide +kernel
private theorem c23 : B 48274 6 = true := by decide +kernel
private theorem c24 : B 48338 6 = true := by decide +kernel
private theorem c25 : B 48402 6 = true := by decide +kernel
private theorem c26 : B 48466 6 = true := by decide +kernel
private theorem c27 : B 48530 6 = true := by decide +kernel
private theorem c28 : B 48594 6 = true := by decide +kernel
private theorem c29 : B 48658 6 = true := by decide +kernel
private theorem c30 : B 48722 6 = true := by decide +kernel
private theorem c31 : B 48786 6 = true := by decide +kernel
private theorem c32 : B 48850 6 = true := by decide +kernel
private theorem c33 : B 48914 6 = true := by decide +kernel
private theorem c34 : B 48978 6 = true := by decide +kernel
private theorem c35 : B 49042 6 = true := by decide +kernel
private theorem c36 : B 49106 6 = true := by decide +kernel
private theorem c37 : B 49170 6 = true := by decide +kernel
private theorem c38 : B 49234 6 = true := by decide +kernel
private theorem c39 : B 49298 6 = true := by decide +kernel
private theorem c40 : B 49362 6 = true := by decide +kernel
private theorem c41 : B 49426 6 = true := by decide +kernel
private theorem c42 : B 49490 6 = true := by decide +kernel
private theorem c43 : B 49554 6 = true := by decide +kernel
private theorem c44 : B 49618 6 = true := by decide +kernel
private theorem c45 : B 49682 6 = true := by decide +kernel
private theorem c46 : B 49746 5 = true := by decide +kernel
private theorem c47 : B 49778 2 = true := by decide +kernel
private theorem c48 : B 49782 1 = true := by decide +kernel
private theorem c49 : B 49784 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (seg c9) (joinSeg (seg c10) (seg c11))))) (joinSeg (joinSeg (joinSeg (seg c12) (joinSeg (seg c13) (seg c14))) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))) (joinSeg (joinSeg (seg c18) (joinSeg (seg c19) (seg c20))) (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (seg c24)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c25) (joinSeg (seg c26) (seg c27))) (joinSeg (seg c28) (joinSeg (seg c29) (seg c30)))) (joinSeg (joinSeg (seg c31) (joinSeg (seg c32) (seg c33))) (joinSeg (seg c34) (joinSeg (seg c35) (seg c36))))) (joinSeg (joinSeg (joinSeg (seg c37) (joinSeg (seg c38) (seg c39))) (joinSeg (seg c40) (joinSeg (seg c41) (seg c42)))) (joinSeg (joinSeg (seg c43) (joinSeg (seg c44) (seg c45))) (joinSeg (joinSeg (seg c46) (seg c47)) (joinSeg (seg c48) (seg c49)))))))
