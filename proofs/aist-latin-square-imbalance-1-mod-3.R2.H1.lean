import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R2

-- 88차 순환 라틴 방진의 순열과 역순열. 인덱스 0이 최하위 바이트이다

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R2.H1 :=
  (OMA.R_aist_latin_square_imbalance_1_mod_3_R2.flags_iff (by decide)).mp
    (OMA.R_aist_latin_square_imbalance_1_mod_3_R2.check_code 88
      0x42534f0e01400b24381115050d464712021c2c2a2d04163b0a233a573d452b4441502509491f08541d4b28511e1032354c37264a3e2f170f2956213431140339302e43335513001b48193f204e18074d061a0c522236273c
      0x3c1e133056042c36550b08272e24330f494a3a38155737520d233b00403d184f2602281c14291b172216434539441f2d012535503e031d0c322b2f4610060e0a21414d1a12484e2a20544b05513f343109074c4219475311
      2610 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
