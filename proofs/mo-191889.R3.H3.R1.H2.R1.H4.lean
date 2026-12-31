import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
import Mathlib

-- Credit: @benfavre
-- Kernel evaluation of the prime index over the whole block range, in blocks of

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.onIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.onIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

set_option maxRecDepth 10000 in
private theorem c0 : B 8692308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c1 : B 8696404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c2 : B 8700500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c3 : B 8704596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c4 : B 8708692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c5 : B 8712788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c6 : B 8716884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c7 : B 8720980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c8 : B 8725076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c9 : B 8729172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c10 : B 8733268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c11 : B 8737364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c12 : B 8741460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c13 : B 8745556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c14 : B 8749652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c15 : B 8753748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c16 : B 8757844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c17 : B 8761940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c18 : B 8766036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c19 : B 8770132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c20 : B 8774228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c21 : B 8778324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c22 : B 8782420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c23 : B 8786516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c24 : B 8790612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c25 : B 8794708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c26 : B 8798804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c27 : B 8802900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c28 : B 8806996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c29 : B 8811092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c30 : B 8815188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c31 : B 8819284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c32 : B 8823380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c33 : B 8827476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c34 : B 8831572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c35 : B 8835668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c36 : B 8839764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c37 : B 8843860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c38 : B 8847956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c39 : B 8852052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c40 : B 8856148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c41 : B 8860244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c42 : B 8864340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c43 : B 8868436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c44 : B 8872532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c45 : B 8876628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c46 : B 8880724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c47 : B 8884820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c48 : B 8888916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c49 : B 8893012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c50 : B 8897108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c51 : B 8901204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c52 : B 8905300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c53 : B 8909396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c54 : B 8913492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c55 : B 8917588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c56 : B 8921684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c57 : B 8925780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c58 : B 8929876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c59 : B 8933972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c60 : B 8938068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c61 : B 8942164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c62 : B 8946260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c63 : B 8950356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c64 : B 8954452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c65 : B 8958548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c66 : B 8962644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c67 : B 8966740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c68 : B 8970836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c69 : B 8974932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c70 : B 8979028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c71 : B 8983124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c72 : B 8987220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c73 : B 8991316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c74 : B 8995412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c75 : B 8999508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c76 : B 9003604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c77 : B 9007700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c78 : B 9011796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c79 : B 9015892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c80 : B 9019988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c81 : B 9024084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c82 : B 9028180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c83 : B 9032276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c84 : B 9036372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c85 : B 9040468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c86 : B 9044564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c87 : B 9048660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c88 : B 9052756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c89 : B 9056852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c90 : B 9060948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c91 : B 9065044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c92 : B 9069140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c93 : B 9073236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c94 : B 9077332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c95 : B 9081428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c96 : B 9085524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c97 : B 9089620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c98 : B 9093716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c99 : B 9097812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c100 : B 9101908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c101 : B 9106004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c102 : B 9110100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c103 : B 9114196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c104 : B 9118292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c105 : B 9122388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c106 : B 9126484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c107 : B 9130580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c108 : B 9134676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c109 : B 9138772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c110 : B 9142868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c111 : B 9146964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c112 : B 9151060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c113 : B 9155156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c114 : B 9159252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c115 : B 9163348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c116 : B 9167444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c117 : B 9171540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c118 : B 9175636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c119 : B 9179732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c120 : B 9183828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c121 : B 9187924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c122 : B 9192020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c123 : B 9196116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c124 : B 9200212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c125 : B 9204308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c126 : B 9208404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c127 : B 9212500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c128 : B 9216596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c129 : B 9220692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c130 : B 9224788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c131 : B 9228884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c132 : B 9232980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c133 : B 9237076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c134 : B 9241172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c135 : B 9245268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c136 : B 9249364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c137 : B 9253460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c138 : B 9257556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c139 : B 9261652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c140 : B 9265748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c141 : B 9269844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c142 : B 9273940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c143 : B 9278036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c144 : B 9282132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c145 : B 9286228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c146 : B 9290324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c147 : B 9294420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c148 : B 9298516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c149 : B 9302612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c150 : B 9306708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c151 : B 9310804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c152 : B 9314900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c153 : B 9318996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c154 : B 9323092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c155 : B 9327188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c156 : B 9331284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c157 : B 9335380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c158 : B 9339476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c159 : B 9343572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c160 : B 9347668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c161 : B 9351764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c162 : B 9355860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c163 : B 9359956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c164 : B 9364052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c165 : B 9368148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c166 : B 9372244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c167 : B 9376340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c168 : B 9380436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c169 : B 9384532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c170 : B 9388628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c171 : B 9392724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c172 : B 9396820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c173 : B 9400916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c174 : B 9405012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c175 : B 9409108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c176 : B 9413204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c177 : B 9417300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c178 : B 9421396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c179 : B 9425492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c180 : B 9429588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c181 : B 9433684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c182 : B 9437780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c183 : B 9441876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c184 : B 9445972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c185 : B 9450068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c186 : B 9454164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c187 : B 9458260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c188 : B 9462356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c189 : B 9466452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c190 : B 9470548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c191 : B 9474644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c192 : B 9478740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c193 : B 9482836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c194 : B 9486932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c195 : B 9491028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c196 : B 9495124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c197 : B 9499220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c198 : B 9503316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c199 : B 9507412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c200 : B 9511508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c201 : B 9515604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c202 : B 9519700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c203 : B 9523796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c204 : B 9527892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c205 : B 9531988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c206 : B 9536084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c207 : B 9540180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c208 : B 9544276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c209 : B 9548372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c210 : B 9552468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c211 : B 9556564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c212 : B 9560660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c213 : B 9564756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c214 : B 9568852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c215 : B 9572948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c216 : B 9577044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c217 : B 9581140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c218 : B 9585236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c219 : B 9589332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c220 : B 9593428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c221 : B 9597524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c222 : B 9601620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c223 : B 9605716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c224 : B 9609812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c225 : B 9613908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c226 : B 9618004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c227 : B 9622100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c228 : B 9626196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c229 : B 9630292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c230 : B 9634388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c231 : B 9638484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c232 : B 9642580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c233 : B 9646676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c234 : B 9650772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c235 : B 9654868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c236 : B 9658964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c237 : B 9663060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c238 : B 9667156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c239 : B 9671252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c240 : B 9675348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c241 : B 9679444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c242 : B 9683540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c243 : B 9687636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c244 : B 9691732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c245 : B 9695828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c246 : B 9699924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c247 : B 9704020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c248 : B 9708116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c249 : B 9712212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c250 : B 9716308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c251 : B 9720404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c252 : B 9724500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c253 : B 9728596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c254 : B 9732692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c255 : B 9736788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c256 : B 9740884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c257 : B 9744980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c258 : B 9749076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c259 : B 9753172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c260 : B 9757268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c261 : B 9761364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c262 : B 9765460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c263 : B 9769556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c264 : B 9773652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c265 : B 9777748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c266 : B 9781844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c267 : B 9785940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c268 : B 9790036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c269 : B 9794132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c270 : B 9798228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c271 : B 9802324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c272 : B 9806420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c273 : B 9810516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c274 : B 9814612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c275 : B 9818708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c276 : B 9822804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c277 : B 9826900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c278 : B 9830996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c279 : B 9835092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c280 : B 9839188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c281 : B 9843284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c282 : B 9847380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c283 : B 9851476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c284 : B 9855572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c285 : B 9859668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c286 : B 9863764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c287 : B 9867860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c288 : B 9871956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c289 : B 9876052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c290 : B 9880148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c291 : B 9884244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c292 : B 9888340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c293 : B 9892436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c294 : B 9896532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c295 : B 9900628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c296 : B 9904724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c297 : B 9908820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c298 : B 9912916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c299 : B 9917012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c300 : B 9921108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c301 : B 9925204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c302 : B 9929300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c303 : B 9933396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c304 : B 9937492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c305 : B 9941588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c306 : B 9945684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c307 : B 9949780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c308 : B 9953876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c309 : B 9957972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c310 : B 9962068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c311 : B 9966164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c312 : B 9970260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c313 : B 9974356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c314 : B 9978452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c315 : B 9982548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c316 : B 9986644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c317 : B 9990740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c318 : B 9994836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c319 : B 9998932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c320 : B 10003028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c321 : B 10007124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c322 : B 10011220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c323 : B 10015316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c324 : B 10019412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c325 : B 10023508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c326 : B 10027604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c327 : B 10031700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c328 : B 10035796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c329 : B 10039892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c330 : B 10043988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c331 : B 10048084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c332 : B 10052180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c333 : B 10056276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c334 : B 10060372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c335 : B 10064468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c336 : B 10068564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c337 : B 10072660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c338 : B 10076756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c339 : B 10080852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c340 : B 10084948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c341 : B 10089044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c342 : B 10093140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c343 : B 10097236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c344 : B 10101332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c345 : B 10105428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c346 : B 10109524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c347 : B 10113620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c348 : B 10117716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c349 : B 10121812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c350 : B 10125908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c351 : B 10130004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c352 : B 10134100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c353 : B 10138196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c354 : B 10142292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c355 : B 10146388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c356 : B 10150484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c357 : B 10154580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c358 : B 10158676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c359 : B 10162772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c360 : B 10166868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c361 : B 10170964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c362 : B 10175060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c363 : B 10179156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c364 : B 10183252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c365 : B 10187348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c366 : B 10191444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c367 : B 10195540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c368 : B 10199636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c369 : B 10203732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c370 : B 10207828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c371 : B 10211924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c372 : B 10216020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c373 : B 10220116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c374 : B 10224212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c375 : B 10228308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c376 : B 10232404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c377 : B 10236500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c378 : B 10240596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c379 : B 10244692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c380 : B 10248788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c381 : B 10252884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c382 : B 10256980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c383 : B 10261076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c384 : B 10265172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c385 : B 10269268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c386 : B 10273364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c387 : B 10277460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c388 : B 10281556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c389 : B 10285652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c390 : B 10289748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c391 : B 10293844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c392 : B 10297940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c393 : B 10302036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c394 : B 10306132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c395 : B 10310228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c396 : B 10314324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c397 : B 10318420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c398 : B 10322516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c399 : B 10326612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c400 : B 10330708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c401 : B 10334804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c402 : B 10338900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c403 : B 10342996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c404 : B 10347092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c405 : B 10351188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c406 : B 10355284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c407 : B 10359380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c408 : B 10363476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c409 : B 10367572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c410 : B 10371668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c411 : B 10375764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c412 : B 10379860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c413 : B 10383956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c414 : B 10388052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c415 : B 10392148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c416 : B 10396244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c417 : B 10400340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c418 : B 10404436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c419 : B 10408532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c420 : B 10412628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c421 : B 10416724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c422 : B 10420820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c423 : B 10424916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c424 : B 10429012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c425 : B 10433108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c426 : B 10437204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c427 : B 10441300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c428 : B 10445396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c429 : B 10449492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c430 : B 10453588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c431 : B 10457684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c432 : B 10461780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c433 : B 10465876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c434 : B 10469972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c435 : B 10474068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c436 : B 10478164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c437 : B 10482260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c438 : B 10486356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c439 : B 10490452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c440 : B 10494548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c441 : B 10498644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c442 : B 10502740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c443 : B 10506836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c444 : B 10510932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c445 : B 10515028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c446 : B 10519124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c447 : B 10523220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c448 : B 10527316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c449 : B 10531412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c450 : B 10535508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c451 : B 10539604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c452 : B 10543700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c453 : B 10547796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c454 : B 10551892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c455 : B 10555988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c456 : B 10560084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c457 : B 10564180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c458 : B 10568276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c459 : B 10572372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c460 : B 10576468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c461 : B 10580564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c462 : B 10584660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c463 : B 10588756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c464 : B 10592852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c465 : B 10596948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c466 : B 10601044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c467 : B 10605140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c468 : B 10609236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c469 : B 10613332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c470 : B 10617428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c471 : B 10621524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c472 : B 10625620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c473 : B 10629716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c474 : B 10633812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c475 : B 10637908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c476 : B 10642004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c477 : B 10646100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c478 : B 10650196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c479 : B 10654292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c480 : B 10658388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c481 : B 10662484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c482 : B 10666580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c483 : B 10670676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c484 : B 10674772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c485 : B 10678868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c486 : B 10682964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c487 : B 10687060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c488 : B 10691156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c489 : B 10695252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c490 : B 10699348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c491 : B 10703444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c492 : B 10707540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c493 : B 10711636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c494 : B 10715732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c495 : B 10719828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c496 : B 10723924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c497 : B 10728020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c498 : B 10732116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c499 : B 10736212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c500 : B 10740308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c501 : B 10744404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c502 : B 10748500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c503 : B 10752596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c504 : B 10756692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c505 : B 10760788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c506 : B 10764884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c507 : B 10768980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c508 : B 10773076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c509 : B 10777172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c510 : B 10781268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c511 : B 10785364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c512 : B 10789460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c513 : B 10793556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c514 : B 10797652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c515 : B 10801748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c516 : B 10805844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c517 : B 10809940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c518 : B 10814036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c519 : B 10818132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c520 : B 10822228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c521 : B 10826324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c522 : B 10830420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c523 : B 10834516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c524 : B 10838612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c525 : B 10842708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c526 : B 10846804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c527 : B 10850900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c528 : B 10854996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c529 : B 10859092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c530 : B 10863188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c531 : B 10867284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c532 : B 10871380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c533 : B 10875476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c534 : B 10879572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c535 : B 10883668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c536 : B 10887764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c537 : B 10891860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c538 : B 10895956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c539 : B 10900052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c540 : B 10904148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c541 : B 10908244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c542 : B 10912340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c543 : B 10916436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c544 : B 10920532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c545 : B 10924628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c546 : B 10928724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c547 : B 10932820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c548 : B 10936916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c549 : B 10941012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c550 : B 10945108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c551 : B 10949204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c552 : B 10953300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c553 : B 10957396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c554 : B 10961492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c555 : B 10965588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c556 : B 10969684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c557 : B 10973780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c558 : B 10977876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c559 : B 10981972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c560 : B 10986068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c561 : B 10990164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c562 : B 10994260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c563 : B 10998356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c564 : B 11002452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c565 : B 11006548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c566 : B 11010644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c567 : B 11014740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c568 : B 11018836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c569 : B 11022932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c570 : B 11027028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c571 : B 11031124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c572 : B 11035220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c573 : B 11039316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c574 : B 11043412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c575 : B 11047508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c576 : B 11051604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c577 : B 11055700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c578 : B 11059796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c579 : B 11063892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c580 : B 11067988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c581 : B 11072084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c582 : B 11076180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c583 : B 11080276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c584 : B 11084372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c585 : B 11088468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c586 : B 11092564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c587 : B 11096660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c588 : B 11100756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c589 : B 11104852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c590 : B 11108948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c591 : B 11113044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c592 : B 11117140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c593 : B 11121236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c594 : B 11125332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c595 : B 11129428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c596 : B 11133524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c597 : B 11137620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c598 : B 11141716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c599 : B 11145812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c600 : B 11149908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c601 : B 11154004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c602 : B 11158100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c603 : B 11162196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c604 : B 11166292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c605 : B 11170388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c606 : B 11174484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c607 : B 11178580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c608 : B 11182676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c609 : B 11186772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c610 : B 11190868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c611 : B 11194964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c612 : B 11199060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c613 : B 11203156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c614 : B 11207252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c615 : B 11211348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c616 : B 11215444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c617 : B 11219540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c618 : B 11223636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c619 : B 11227732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c620 : B 11231828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c621 : B 11235924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c622 : B 11240020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c623 : B 11244116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c624 : B 11248212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c625 : B 11252308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c626 : B 11256404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c627 : B 11260500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c628 : B 11264596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c629 : B 11268692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c630 : B 11272788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c631 : B 11276884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c632 : B 11280980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c633 : B 11285076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c634 : B 11289172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c635 : B 11293268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c636 : B 11297364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c637 : B 11301460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c638 : B 11305556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c639 : B 11309652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c640 : B 11313748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c641 : B 11317844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c642 : B 11321940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c643 : B 11326036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c644 : B 11330132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c645 : B 11334228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c646 : B 11338324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c647 : B 11342420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c648 : B 11346516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c649 : B 11350612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c650 : B 11354708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c651 : B 11358804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c652 : B 11362900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c653 : B 11366996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c654 : B 11371092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c655 : B 11375188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c656 : B 11379284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c657 : B 11383380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c658 : B 11387476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c659 : B 11391572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c660 : B 11395668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c661 : B 11399764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c662 : B 11403860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c663 : B 11407956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c664 : B 11412052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c665 : B 11416148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c666 : B 11420244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c667 : B 11424340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c668 : B 11428436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c669 : B 11432532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c670 : B 11436628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c671 : B 11440724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c672 : B 11444820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c673 : B 11448916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c674 : B 11453012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c675 : B 11457108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c676 : B 11461204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c677 : B 11465300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c678 : B 11469396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c679 : B 11473492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c680 : B 11477588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c681 : B 11481684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c682 : B 11485780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c683 : B 11489876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c684 : B 11493972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c685 : B 11498068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c686 : B 11502164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c687 : B 11506260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c688 : B 11510356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c689 : B 11514452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c690 : B 11518548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c691 : B 11522644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c692 : B 11526740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c693 : B 11530836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c694 : B 11534932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c695 : B 11539028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c696 : B 11543124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c697 : B 11547220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c698 : B 11551316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c699 : B 11555412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c700 : B 11559508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c701 : B 11563604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c702 : B 11567700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c703 : B 11571796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c704 : B 11575892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c705 : B 11579988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c706 : B 11584084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c707 : B 11588180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c708 : B 11592276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c709 : B 11596372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c710 : B 11600468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c711 : B 11604564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c712 : B 11608660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c713 : B 11612756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c714 : B 11616852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c715 : B 11620948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c716 : B 11625044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c717 : B 11629140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c718 : B 11633236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c719 : B 11637332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c720 : B 11641428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c721 : B 11645524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c722 : B 11649620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c723 : B 11653716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c724 : B 11657812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c725 : B 11661908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c726 : B 11666004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c727 : B 11670100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c728 : B 11674196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c729 : B 11678292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c730 : B 11682388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c731 : B 11686484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c732 : B 11690580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c733 : B 11694676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c734 : B 11698772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c735 : B 11702868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c736 : B 11706964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c737 : B 11711060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c738 : B 11715156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c739 : B 11719252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c740 : B 11723348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c741 : B 11727444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c742 : B 11731540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c743 : B 11735636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c744 : B 11739732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c745 : B 11743828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c746 : B 11747924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c747 : B 11752020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c748 : B 11756116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c749 : B 11760212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c750 : B 11764308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c751 : B 11768404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c752 : B 11772500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c753 : B 11776596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c754 : B 11780692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c755 : B 11784788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c756 : B 11788884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c757 : B 11792980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c758 : B 11797076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c759 : B 11801172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c760 : B 11805268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c761 : B 11809364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c762 : B 11813460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c763 : B 11817556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c764 : B 11821652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c765 : B 11825748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c766 : B 11829844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c767 : B 11833940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c768 : B 11838036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c769 : B 11842132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c770 : B 11846228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c771 : B 11850324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c772 : B 11854420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c773 : B 11858516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c774 : B 11862612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c775 : B 11866708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c776 : B 11870804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c777 : B 11874900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c778 : B 11878996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c779 : B 11883092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c780 : B 11887188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c781 : B 11891284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c782 : B 11895380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c783 : B 11899476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c784 : B 11903572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c785 : B 11907668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c786 : B 11911764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c787 : B 11915860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c788 : B 11919956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c789 : B 11924052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c790 : B 11928148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c791 : B 11932244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c792 : B 11936340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c793 : B 11940436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c794 : B 11944532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c795 : B 11948628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c796 : B 11952724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c797 : B 11956820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c798 : B 11960916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c799 : B 11965012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c800 : B 11969108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c801 : B 11973204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c802 : B 11977300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c803 : B 11981396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c804 : B 11985492 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c805 : B 11989588 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c806 : B 11993684 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c807 : B 11997780 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c808 : B 12001876 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c809 : B 12005972 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c810 : B 12010068 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c811 : B 12014164 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c812 : B 12018260 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c813 : B 12022356 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c814 : B 12026452 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c815 : B 12030548 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c816 : B 12034644 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c817 : B 12038740 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c818 : B 12042836 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c819 : B 12046932 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c820 : B 12051028 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c821 : B 12055124 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c822 : B 12059220 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c823 : B 12063316 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c824 : B 12067412 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c825 : B 12071508 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c826 : B 12075604 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c827 : B 12079700 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c828 : B 12083796 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c829 : B 12087892 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c830 : B 12091988 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c831 : B 12096084 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c832 : B 12100180 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c833 : B 12104276 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c834 : B 12108372 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c835 : B 12112468 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c836 : B 12116564 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c837 : B 12120660 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c838 : B 12124756 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c839 : B 12128852 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c840 : B 12132948 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c841 : B 12137044 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c842 : B 12141140 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c843 : B 12145236 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c844 : B 12149332 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c845 : B 12153428 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c846 : B 12157524 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c847 : B 12161620 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c848 : B 12165716 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c849 : B 12169812 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c850 : B 12173908 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c851 : B 12178004 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c852 : B 12182100 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c853 : B 12186196 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c854 : B 12190292 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c855 : B 12194388 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c856 : B 12198484 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c857 : B 12202580 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c858 : B 12206676 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c859 : B 12210772 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c860 : B 12214868 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c861 : B 12218964 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c862 : B 12223060 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c863 : B 12227156 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c864 : B 12231252 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c865 : B 12235348 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c866 : B 12239444 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c867 : B 12243540 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c868 : B 12247636 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c869 : B 12251732 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c870 : B 12255828 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c871 : B 12259924 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c872 : B 12264020 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c873 : B 12268116 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c874 : B 12272212 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c875 : B 12276308 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c876 : B 12280404 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c877 : B 12284500 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c878 : B 12288596 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c879 : B 12292692 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c880 : B 12296788 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c881 : B 12300884 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c882 : B 12304980 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c883 : B 12309076 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c884 : B 12313172 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c885 : B 12317268 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c886 : B 12321364 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c887 : B 12325460 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c888 : B 12329556 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c889 : B 12333652 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c890 : B 12337748 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c891 : B 12341844 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c892 : B 12345940 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c893 : B 12350036 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c894 : B 12354132 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c895 : B 12358228 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c896 : B 12362324 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c897 : B 12366420 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c898 : B 12370516 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c899 : B 12374612 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c900 : B 12378708 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c901 : B 12382804 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c902 : B 12386900 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c903 : B 12390996 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c904 : B 12395092 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c905 : B 12399188 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c906 : B 12403284 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c907 : B 12407380 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c908 : B 12411476 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c909 : B 12415572 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c910 : B 12419668 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c911 : B 12423764 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c912 : B 12427860 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c913 : B 12431956 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c914 : B 12436052 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c915 : B 12440148 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c916 : B 12444244 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c917 : B 12448340 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c918 : B 12452436 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c919 : B 12456532 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c920 : B 12460628 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c921 : B 12464724 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c922 : B 12468820 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c923 : B 12472916 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c924 : B 12477012 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c925 : B 12481108 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c926 : B 12485204 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c927 : B 12489300 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c928 : B 12493396 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c929 : B 12497492 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c930 : B 12499540 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c931 : B 12499796 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c932 : B 12499924 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c933 : B 12499988 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem c934 : B 12499996 2 = true := by decide +kernel

private theorem r0 : R 8692308 8696404 := seg c0
private theorem r1 : R 8692308 8700500 := joinSeg r0 (seg c1)
private theorem r2 : R 8692308 8704596 := joinSeg r1 (seg c2)
private theorem r3 : R 8692308 8708692 := joinSeg r2 (seg c3)
private theorem r4 : R 8692308 8712788 := joinSeg r3 (seg c4)
private theorem r5 : R 8692308 8716884 := joinSeg r4 (seg c5)
private theorem r6 : R 8692308 8720980 := joinSeg r5 (seg c6)
private theorem r7 : R 8692308 8725076 := joinSeg r6 (seg c7)
private theorem r8 : R 8692308 8729172 := joinSeg r7 (seg c8)
private theorem r9 : R 8692308 8733268 := joinSeg r8 (seg c9)
private theorem r10 : R 8692308 8737364 := joinSeg r9 (seg c10)
private theorem r11 : R 8692308 8741460 := joinSeg r10 (seg c11)
private theorem r12 : R 8692308 8745556 := joinSeg r11 (seg c12)
private theorem r13 : R 8692308 8749652 := joinSeg r12 (seg c13)
private theorem r14 : R 8692308 8753748 := joinSeg r13 (seg c14)
private theorem r15 : R 8692308 8757844 := joinSeg r14 (seg c15)
private theorem r16 : R 8692308 8761940 := joinSeg r15 (seg c16)
private theorem r17 : R 8692308 8766036 := joinSeg r16 (seg c17)
private theorem r18 : R 8692308 8770132 := joinSeg r17 (seg c18)
private theorem r19 : R 8692308 8774228 := joinSeg r18 (seg c19)
private theorem r20 : R 8692308 8778324 := joinSeg r19 (seg c20)
private theorem r21 : R 8692308 8782420 := joinSeg r20 (seg c21)
private theorem r22 : R 8692308 8786516 := joinSeg r21 (seg c22)
private theorem r23 : R 8692308 8790612 := joinSeg r22 (seg c23)
private theorem r24 : R 8692308 8794708 := joinSeg r23 (seg c24)
private theorem r25 : R 8692308 8798804 := joinSeg r24 (seg c25)
private theorem r26 : R 8692308 8802900 := joinSeg r25 (seg c26)
private theorem r27 : R 8692308 8806996 := joinSeg r26 (seg c27)
private theorem r28 : R 8692308 8811092 := joinSeg r27 (seg c28)
private theorem r29 : R 8692308 8815188 := joinSeg r28 (seg c29)
private theorem r30 : R 8692308 8819284 := joinSeg r29 (seg c30)
private theorem r31 : R 8692308 8823380 := joinSeg r30 (seg c31)
private theorem r32 : R 8692308 8827476 := joinSeg r31 (seg c32)
private theorem r33 : R 8692308 8831572 := joinSeg r32 (seg c33)
private theorem r34 : R 8692308 8835668 := joinSeg r33 (seg c34)
private theorem r35 : R 8692308 8839764 := joinSeg r34 (seg c35)
private theorem r36 : R 8692308 8843860 := joinSeg r35 (seg c36)
private theorem r37 : R 8692308 8847956 := joinSeg r36 (seg c37)
private theorem r38 : R 8692308 8852052 := joinSeg r37 (seg c38)
private theorem r39 : R 8692308 8856148 := joinSeg r38 (seg c39)
private theorem r40 : R 8692308 8860244 := joinSeg r39 (seg c40)
private theorem r41 : R 8692308 8864340 := joinSeg r40 (seg c41)
private theorem r42 : R 8692308 8868436 := joinSeg r41 (seg c42)
private theorem r43 : R 8692308 8872532 := joinSeg r42 (seg c43)
private theorem r44 : R 8692308 8876628 := joinSeg r43 (seg c44)
private theorem r45 : R 8692308 8880724 := joinSeg r44 (seg c45)
private theorem r46 : R 8692308 8884820 := joinSeg r45 (seg c46)
private theorem r47 : R 8692308 8888916 := joinSeg r46 (seg c47)
private theorem r48 : R 8692308 8893012 := joinSeg r47 (seg c48)
private theorem r49 : R 8692308 8897108 := joinSeg r48 (seg c49)
private theorem r50 : R 8692308 8901204 := joinSeg r49 (seg c50)
private theorem r51 : R 8692308 8905300 := joinSeg r50 (seg c51)
private theorem r52 : R 8692308 8909396 := joinSeg r51 (seg c52)
private theorem r53 : R 8692308 8913492 := joinSeg r52 (seg c53)
private theorem r54 : R 8692308 8917588 := joinSeg r53 (seg c54)
private theorem r55 : R 8692308 8921684 := joinSeg r54 (seg c55)
private theorem r56 : R 8692308 8925780 := joinSeg r55 (seg c56)
private theorem r57 : R 8692308 8929876 := joinSeg r56 (seg c57)
private theorem r58 : R 8692308 8933972 := joinSeg r57 (seg c58)
private theorem r59 : R 8692308 8938068 := joinSeg r58 (seg c59)
private theorem r60 : R 8692308 8942164 := joinSeg r59 (seg c60)
private theorem r61 : R 8692308 8946260 := joinSeg r60 (seg c61)
private theorem r62 : R 8692308 8950356 := joinSeg r61 (seg c62)
private theorem r63 : R 8692308 8954452 := joinSeg r62 (seg c63)
private theorem r64 : R 8692308 8958548 := joinSeg r63 (seg c64)
private theorem r65 : R 8692308 8962644 := joinSeg r64 (seg c65)
private theorem r66 : R 8692308 8966740 := joinSeg r65 (seg c66)
private theorem r67 : R 8692308 8970836 := joinSeg r66 (seg c67)
private theorem r68 : R 8692308 8974932 := joinSeg r67 (seg c68)
private theorem r69 : R 8692308 8979028 := joinSeg r68 (seg c69)
private theorem r70 : R 8692308 8983124 := joinSeg r69 (seg c70)
private theorem r71 : R 8692308 8987220 := joinSeg r70 (seg c71)
private theorem r72 : R 8692308 8991316 := joinSeg r71 (seg c72)
private theorem r73 : R 8692308 8995412 := joinSeg r72 (seg c73)
private theorem r74 : R 8692308 8999508 := joinSeg r73 (seg c74)
private theorem r75 : R 8692308 9003604 := joinSeg r74 (seg c75)
private theorem r76 : R 8692308 9007700 := joinSeg r75 (seg c76)
private theorem r77 : R 8692308 9011796 := joinSeg r76 (seg c77)
private theorem r78 : R 8692308 9015892 := joinSeg r77 (seg c78)
private theorem r79 : R 8692308 9019988 := joinSeg r78 (seg c79)
private theorem r80 : R 8692308 9024084 := joinSeg r79 (seg c80)
private theorem r81 : R 8692308 9028180 := joinSeg r80 (seg c81)
private theorem r82 : R 8692308 9032276 := joinSeg r81 (seg c82)
private theorem r83 : R 8692308 9036372 := joinSeg r82 (seg c83)
private theorem r84 : R 8692308 9040468 := joinSeg r83 (seg c84)
private theorem r85 : R 8692308 9044564 := joinSeg r84 (seg c85)
private theorem r86 : R 8692308 9048660 := joinSeg r85 (seg c86)
private theorem r87 : R 8692308 9052756 := joinSeg r86 (seg c87)
private theorem r88 : R 8692308 9056852 := joinSeg r87 (seg c88)
private theorem r89 : R 8692308 9060948 := joinSeg r88 (seg c89)
private theorem r90 : R 8692308 9065044 := joinSeg r89 (seg c90)
private theorem r91 : R 8692308 9069140 := joinSeg r90 (seg c91)
private theorem r92 : R 8692308 9073236 := joinSeg r91 (seg c92)
private theorem r93 : R 8692308 9077332 := joinSeg r92 (seg c93)
private theorem r94 : R 8692308 9081428 := joinSeg r93 (seg c94)
private theorem r95 : R 8692308 9085524 := joinSeg r94 (seg c95)
private theorem r96 : R 8692308 9089620 := joinSeg r95 (seg c96)
private theorem r97 : R 8692308 9093716 := joinSeg r96 (seg c97)
private theorem r98 : R 8692308 9097812 := joinSeg r97 (seg c98)
private theorem r99 : R 8692308 9101908 := joinSeg r98 (seg c99)
private theorem r100 : R 8692308 9106004 := joinSeg r99 (seg c100)
private theorem r101 : R 8692308 9110100 := joinSeg r100 (seg c101)
private theorem r102 : R 8692308 9114196 := joinSeg r101 (seg c102)
private theorem r103 : R 8692308 9118292 := joinSeg r102 (seg c103)
private theorem r104 : R 8692308 9122388 := joinSeg r103 (seg c104)
private theorem r105 : R 8692308 9126484 := joinSeg r104 (seg c105)
private theorem r106 : R 8692308 9130580 := joinSeg r105 (seg c106)
private theorem r107 : R 8692308 9134676 := joinSeg r106 (seg c107)
private theorem r108 : R 8692308 9138772 := joinSeg r107 (seg c108)
private theorem r109 : R 8692308 9142868 := joinSeg r108 (seg c109)
private theorem r110 : R 8692308 9146964 := joinSeg r109 (seg c110)
private theorem r111 : R 8692308 9151060 := joinSeg r110 (seg c111)
private theorem r112 : R 8692308 9155156 := joinSeg r111 (seg c112)
private theorem r113 : R 8692308 9159252 := joinSeg r112 (seg c113)
private theorem r114 : R 8692308 9163348 := joinSeg r113 (seg c114)
private theorem r115 : R 8692308 9167444 := joinSeg r114 (seg c115)
private theorem r116 : R 8692308 9171540 := joinSeg r115 (seg c116)
private theorem r117 : R 8692308 9175636 := joinSeg r116 (seg c117)
private theorem r118 : R 8692308 9179732 := joinSeg r117 (seg c118)
private theorem r119 : R 8692308 9183828 := joinSeg r118 (seg c119)
private theorem r120 : R 8692308 9187924 := joinSeg r119 (seg c120)
private theorem r121 : R 8692308 9192020 := joinSeg r120 (seg c121)
private theorem r122 : R 8692308 9196116 := joinSeg r121 (seg c122)
private theorem r123 : R 8692308 9200212 := joinSeg r122 (seg c123)
private theorem r124 : R 8692308 9204308 := joinSeg r123 (seg c124)
private theorem r125 : R 8692308 9208404 := joinSeg r124 (seg c125)
private theorem r126 : R 8692308 9212500 := joinSeg r125 (seg c126)
private theorem r127 : R 8692308 9216596 := joinSeg r126 (seg c127)
private theorem r128 : R 8692308 9220692 := joinSeg r127 (seg c128)
private theorem r129 : R 8692308 9224788 := joinSeg r128 (seg c129)
private theorem r130 : R 8692308 9228884 := joinSeg r129 (seg c130)
private theorem r131 : R 8692308 9232980 := joinSeg r130 (seg c131)
private theorem r132 : R 8692308 9237076 := joinSeg r131 (seg c132)
private theorem r133 : R 8692308 9241172 := joinSeg r132 (seg c133)
private theorem r134 : R 8692308 9245268 := joinSeg r133 (seg c134)
private theorem r135 : R 8692308 9249364 := joinSeg r134 (seg c135)
private theorem r136 : R 8692308 9253460 := joinSeg r135 (seg c136)
private theorem r137 : R 8692308 9257556 := joinSeg r136 (seg c137)
private theorem r138 : R 8692308 9261652 := joinSeg r137 (seg c138)
private theorem r139 : R 8692308 9265748 := joinSeg r138 (seg c139)
private theorem r140 : R 8692308 9269844 := joinSeg r139 (seg c140)
private theorem r141 : R 8692308 9273940 := joinSeg r140 (seg c141)
private theorem r142 : R 8692308 9278036 := joinSeg r141 (seg c142)
private theorem r143 : R 8692308 9282132 := joinSeg r142 (seg c143)
private theorem r144 : R 8692308 9286228 := joinSeg r143 (seg c144)
private theorem r145 : R 8692308 9290324 := joinSeg r144 (seg c145)
private theorem r146 : R 8692308 9294420 := joinSeg r145 (seg c146)
private theorem r147 : R 8692308 9298516 := joinSeg r146 (seg c147)
private theorem r148 : R 8692308 9302612 := joinSeg r147 (seg c148)
private theorem r149 : R 8692308 9306708 := joinSeg r148 (seg c149)
private theorem r150 : R 8692308 9310804 := joinSeg r149 (seg c150)
private theorem r151 : R 8692308 9314900 := joinSeg r150 (seg c151)
private theorem r152 : R 8692308 9318996 := joinSeg r151 (seg c152)
private theorem r153 : R 8692308 9323092 := joinSeg r152 (seg c153)
private theorem r154 : R 8692308 9327188 := joinSeg r153 (seg c154)
private theorem r155 : R 8692308 9331284 := joinSeg r154 (seg c155)
private theorem r156 : R 8692308 9335380 := joinSeg r155 (seg c156)
private theorem r157 : R 8692308 9339476 := joinSeg r156 (seg c157)
private theorem r158 : R 8692308 9343572 := joinSeg r157 (seg c158)
private theorem r159 : R 8692308 9347668 := joinSeg r158 (seg c159)
private theorem r160 : R 8692308 9351764 := joinSeg r159 (seg c160)
private theorem r161 : R 8692308 9355860 := joinSeg r160 (seg c161)
private theorem r162 : R 8692308 9359956 := joinSeg r161 (seg c162)
private theorem r163 : R 8692308 9364052 := joinSeg r162 (seg c163)
private theorem r164 : R 8692308 9368148 := joinSeg r163 (seg c164)
private theorem r165 : R 8692308 9372244 := joinSeg r164 (seg c165)
private theorem r166 : R 8692308 9376340 := joinSeg r165 (seg c166)
private theorem r167 : R 8692308 9380436 := joinSeg r166 (seg c167)
private theorem r168 : R 8692308 9384532 := joinSeg r167 (seg c168)
private theorem r169 : R 8692308 9388628 := joinSeg r168 (seg c169)
private theorem r170 : R 8692308 9392724 := joinSeg r169 (seg c170)
private theorem r171 : R 8692308 9396820 := joinSeg r170 (seg c171)
private theorem r172 : R 8692308 9400916 := joinSeg r171 (seg c172)
private theorem r173 : R 8692308 9405012 := joinSeg r172 (seg c173)
private theorem r174 : R 8692308 9409108 := joinSeg r173 (seg c174)
private theorem r175 : R 8692308 9413204 := joinSeg r174 (seg c175)
private theorem r176 : R 8692308 9417300 := joinSeg r175 (seg c176)
private theorem r177 : R 8692308 9421396 := joinSeg r176 (seg c177)
private theorem r178 : R 8692308 9425492 := joinSeg r177 (seg c178)
private theorem r179 : R 8692308 9429588 := joinSeg r178 (seg c179)
private theorem r180 : R 8692308 9433684 := joinSeg r179 (seg c180)
private theorem r181 : R 8692308 9437780 := joinSeg r180 (seg c181)
private theorem r182 : R 8692308 9441876 := joinSeg r181 (seg c182)
private theorem r183 : R 8692308 9445972 := joinSeg r182 (seg c183)
private theorem r184 : R 8692308 9450068 := joinSeg r183 (seg c184)
private theorem r185 : R 8692308 9454164 := joinSeg r184 (seg c185)
private theorem r186 : R 8692308 9458260 := joinSeg r185 (seg c186)
private theorem r187 : R 8692308 9462356 := joinSeg r186 (seg c187)
private theorem r188 : R 8692308 9466452 := joinSeg r187 (seg c188)
private theorem r189 : R 8692308 9470548 := joinSeg r188 (seg c189)
private theorem r190 : R 8692308 9474644 := joinSeg r189 (seg c190)
private theorem r191 : R 8692308 9478740 := joinSeg r190 (seg c191)
private theorem r192 : R 8692308 9482836 := joinSeg r191 (seg c192)
private theorem r193 : R 8692308 9486932 := joinSeg r192 (seg c193)
private theorem r194 : R 8692308 9491028 := joinSeg r193 (seg c194)
private theorem r195 : R 8692308 9495124 := joinSeg r194 (seg c195)
private theorem r196 : R 8692308 9499220 := joinSeg r195 (seg c196)
private theorem r197 : R 8692308 9503316 := joinSeg r196 (seg c197)
private theorem r198 : R 8692308 9507412 := joinSeg r197 (seg c198)
private theorem r199 : R 8692308 9511508 := joinSeg r198 (seg c199)
private theorem r200 : R 8692308 9515604 := joinSeg r199 (seg c200)
private theorem r201 : R 8692308 9519700 := joinSeg r200 (seg c201)
private theorem r202 : R 8692308 9523796 := joinSeg r201 (seg c202)
private theorem r203 : R 8692308 9527892 := joinSeg r202 (seg c203)
private theorem r204 : R 8692308 9531988 := joinSeg r203 (seg c204)
private theorem r205 : R 8692308 9536084 := joinSeg r204 (seg c205)
private theorem r206 : R 8692308 9540180 := joinSeg r205 (seg c206)
private theorem r207 : R 8692308 9544276 := joinSeg r206 (seg c207)
private theorem r208 : R 8692308 9548372 := joinSeg r207 (seg c208)
private theorem r209 : R 8692308 9552468 := joinSeg r208 (seg c209)
private theorem r210 : R 8692308 9556564 := joinSeg r209 (seg c210)
private theorem r211 : R 8692308 9560660 := joinSeg r210 (seg c211)
private theorem r212 : R 8692308 9564756 := joinSeg r211 (seg c212)
private theorem r213 : R 8692308 9568852 := joinSeg r212 (seg c213)
private theorem r214 : R 8692308 9572948 := joinSeg r213 (seg c214)
private theorem r215 : R 8692308 9577044 := joinSeg r214 (seg c215)
private theorem r216 : R 8692308 9581140 := joinSeg r215 (seg c216)
private theorem r217 : R 8692308 9585236 := joinSeg r216 (seg c217)
private theorem r218 : R 8692308 9589332 := joinSeg r217 (seg c218)
private theorem r219 : R 8692308 9593428 := joinSeg r218 (seg c219)
private theorem r220 : R 8692308 9597524 := joinSeg r219 (seg c220)
private theorem r221 : R 8692308 9601620 := joinSeg r220 (seg c221)
private theorem r222 : R 8692308 9605716 := joinSeg r221 (seg c222)
private theorem r223 : R 8692308 9609812 := joinSeg r222 (seg c223)
private theorem r224 : R 8692308 9613908 := joinSeg r223 (seg c224)
private theorem r225 : R 8692308 9618004 := joinSeg r224 (seg c225)
private theorem r226 : R 8692308 9622100 := joinSeg r225 (seg c226)
private theorem r227 : R 8692308 9626196 := joinSeg r226 (seg c227)
private theorem r228 : R 8692308 9630292 := joinSeg r227 (seg c228)
private theorem r229 : R 8692308 9634388 := joinSeg r228 (seg c229)
private theorem r230 : R 8692308 9638484 := joinSeg r229 (seg c230)
private theorem r231 : R 8692308 9642580 := joinSeg r230 (seg c231)
private theorem r232 : R 8692308 9646676 := joinSeg r231 (seg c232)
private theorem r233 : R 8692308 9650772 := joinSeg r232 (seg c233)
private theorem r234 : R 8692308 9654868 := joinSeg r233 (seg c234)
private theorem r235 : R 8692308 9658964 := joinSeg r234 (seg c235)
private theorem r236 : R 8692308 9663060 := joinSeg r235 (seg c236)
private theorem r237 : R 8692308 9667156 := joinSeg r236 (seg c237)
private theorem r238 : R 8692308 9671252 := joinSeg r237 (seg c238)
private theorem r239 : R 8692308 9675348 := joinSeg r238 (seg c239)
private theorem r240 : R 8692308 9679444 := joinSeg r239 (seg c240)
private theorem r241 : R 8692308 9683540 := joinSeg r240 (seg c241)
private theorem r242 : R 8692308 9687636 := joinSeg r241 (seg c242)
private theorem r243 : R 8692308 9691732 := joinSeg r242 (seg c243)
private theorem r244 : R 8692308 9695828 := joinSeg r243 (seg c244)
private theorem r245 : R 8692308 9699924 := joinSeg r244 (seg c245)
private theorem r246 : R 8692308 9704020 := joinSeg r245 (seg c246)
private theorem r247 : R 8692308 9708116 := joinSeg r246 (seg c247)
private theorem r248 : R 8692308 9712212 := joinSeg r247 (seg c248)
private theorem r249 : R 8692308 9716308 := joinSeg r248 (seg c249)
private theorem r250 : R 8692308 9720404 := joinSeg r249 (seg c250)
private theorem r251 : R 8692308 9724500 := joinSeg r250 (seg c251)
private theorem r252 : R 8692308 9728596 := joinSeg r251 (seg c252)
private theorem r253 : R 8692308 9732692 := joinSeg r252 (seg c253)
private theorem r254 : R 8692308 9736788 := joinSeg r253 (seg c254)
private theorem r255 : R 8692308 9740884 := joinSeg r254 (seg c255)
private theorem r256 : R 8692308 9744980 := joinSeg r255 (seg c256)
private theorem r257 : R 8692308 9749076 := joinSeg r256 (seg c257)
private theorem r258 : R 8692308 9753172 := joinSeg r257 (seg c258)
private theorem r259 : R 8692308 9757268 := joinSeg r258 (seg c259)
private theorem r260 : R 8692308 9761364 := joinSeg r259 (seg c260)
private theorem r261 : R 8692308 9765460 := joinSeg r260 (seg c261)
private theorem r262 : R 8692308 9769556 := joinSeg r261 (seg c262)
private theorem r263 : R 8692308 9773652 := joinSeg r262 (seg c263)
private theorem r264 : R 8692308 9777748 := joinSeg r263 (seg c264)
private theorem r265 : R 8692308 9781844 := joinSeg r264 (seg c265)
private theorem r266 : R 8692308 9785940 := joinSeg r265 (seg c266)
private theorem r267 : R 8692308 9790036 := joinSeg r266 (seg c267)
private theorem r268 : R 8692308 9794132 := joinSeg r267 (seg c268)
private theorem r269 : R 8692308 9798228 := joinSeg r268 (seg c269)
private theorem r270 : R 8692308 9802324 := joinSeg r269 (seg c270)
private theorem r271 : R 8692308 9806420 := joinSeg r270 (seg c271)
private theorem r272 : R 8692308 9810516 := joinSeg r271 (seg c272)
private theorem r273 : R 8692308 9814612 := joinSeg r272 (seg c273)
private theorem r274 : R 8692308 9818708 := joinSeg r273 (seg c274)
private theorem r275 : R 8692308 9822804 := joinSeg r274 (seg c275)
private theorem r276 : R 8692308 9826900 := joinSeg r275 (seg c276)
private theorem r277 : R 8692308 9830996 := joinSeg r276 (seg c277)
private theorem r278 : R 8692308 9835092 := joinSeg r277 (seg c278)
private theorem r279 : R 8692308 9839188 := joinSeg r278 (seg c279)
private theorem r280 : R 8692308 9843284 := joinSeg r279 (seg c280)
private theorem r281 : R 8692308 9847380 := joinSeg r280 (seg c281)
private theorem r282 : R 8692308 9851476 := joinSeg r281 (seg c282)
private theorem r283 : R 8692308 9855572 := joinSeg r282 (seg c283)
private theorem r284 : R 8692308 9859668 := joinSeg r283 (seg c284)
private theorem r285 : R 8692308 9863764 := joinSeg r284 (seg c285)
private theorem r286 : R 8692308 9867860 := joinSeg r285 (seg c286)
private theorem r287 : R 8692308 9871956 := joinSeg r286 (seg c287)
private theorem r288 : R 8692308 9876052 := joinSeg r287 (seg c288)
private theorem r289 : R 8692308 9880148 := joinSeg r288 (seg c289)
private theorem r290 : R 8692308 9884244 := joinSeg r289 (seg c290)
private theorem r291 : R 8692308 9888340 := joinSeg r290 (seg c291)
private theorem r292 : R 8692308 9892436 := joinSeg r291 (seg c292)
private theorem r293 : R 8692308 9896532 := joinSeg r292 (seg c293)
private theorem r294 : R 8692308 9900628 := joinSeg r293 (seg c294)
private theorem r295 : R 8692308 9904724 := joinSeg r294 (seg c295)
private theorem r296 : R 8692308 9908820 := joinSeg r295 (seg c296)
private theorem r297 : R 8692308 9912916 := joinSeg r296 (seg c297)
private theorem r298 : R 8692308 9917012 := joinSeg r297 (seg c298)
private theorem r299 : R 8692308 9921108 := joinSeg r298 (seg c299)
private theorem r300 : R 8692308 9925204 := joinSeg r299 (seg c300)
private theorem r301 : R 8692308 9929300 := joinSeg r300 (seg c301)
private theorem r302 : R 8692308 9933396 := joinSeg r301 (seg c302)
private theorem r303 : R 8692308 9937492 := joinSeg r302 (seg c303)
private theorem r304 : R 8692308 9941588 := joinSeg r303 (seg c304)
private theorem r305 : R 8692308 9945684 := joinSeg r304 (seg c305)
private theorem r306 : R 8692308 9949780 := joinSeg r305 (seg c306)
private theorem r307 : R 8692308 9953876 := joinSeg r306 (seg c307)
private theorem r308 : R 8692308 9957972 := joinSeg r307 (seg c308)
private theorem r309 : R 8692308 9962068 := joinSeg r308 (seg c309)
private theorem r310 : R 8692308 9966164 := joinSeg r309 (seg c310)
private theorem r311 : R 8692308 9970260 := joinSeg r310 (seg c311)
private theorem r312 : R 8692308 9974356 := joinSeg r311 (seg c312)
private theorem r313 : R 8692308 9978452 := joinSeg r312 (seg c313)
private theorem r314 : R 8692308 9982548 := joinSeg r313 (seg c314)
private theorem r315 : R 8692308 9986644 := joinSeg r314 (seg c315)
private theorem r316 : R 8692308 9990740 := joinSeg r315 (seg c316)
private theorem r317 : R 8692308 9994836 := joinSeg r316 (seg c317)
private theorem r318 : R 8692308 9998932 := joinSeg r317 (seg c318)
private theorem r319 : R 8692308 10003028 := joinSeg r318 (seg c319)
private theorem r320 : R 8692308 10007124 := joinSeg r319 (seg c320)
private theorem r321 : R 8692308 10011220 := joinSeg r320 (seg c321)
private theorem r322 : R 8692308 10015316 := joinSeg r321 (seg c322)
private theorem r323 : R 8692308 10019412 := joinSeg r322 (seg c323)
private theorem r324 : R 8692308 10023508 := joinSeg r323 (seg c324)
private theorem r325 : R 8692308 10027604 := joinSeg r324 (seg c325)
private theorem r326 : R 8692308 10031700 := joinSeg r325 (seg c326)
private theorem r327 : R 8692308 10035796 := joinSeg r326 (seg c327)
private theorem r328 : R 8692308 10039892 := joinSeg r327 (seg c328)
private theorem r329 : R 8692308 10043988 := joinSeg r328 (seg c329)
private theorem r330 : R 8692308 10048084 := joinSeg r329 (seg c330)
private theorem r331 : R 8692308 10052180 := joinSeg r330 (seg c331)
private theorem r332 : R 8692308 10056276 := joinSeg r331 (seg c332)
private theorem r333 : R 8692308 10060372 := joinSeg r332 (seg c333)
private theorem r334 : R 8692308 10064468 := joinSeg r333 (seg c334)
private theorem r335 : R 8692308 10068564 := joinSeg r334 (seg c335)
private theorem r336 : R 8692308 10072660 := joinSeg r335 (seg c336)
private theorem r337 : R 8692308 10076756 := joinSeg r336 (seg c337)
private theorem r338 : R 8692308 10080852 := joinSeg r337 (seg c338)
private theorem r339 : R 8692308 10084948 := joinSeg r338 (seg c339)
private theorem r340 : R 8692308 10089044 := joinSeg r339 (seg c340)
private theorem r341 : R 8692308 10093140 := joinSeg r340 (seg c341)
private theorem r342 : R 8692308 10097236 := joinSeg r341 (seg c342)
private theorem r343 : R 8692308 10101332 := joinSeg r342 (seg c343)
private theorem r344 : R 8692308 10105428 := joinSeg r343 (seg c344)
private theorem r345 : R 8692308 10109524 := joinSeg r344 (seg c345)
private theorem r346 : R 8692308 10113620 := joinSeg r345 (seg c346)
private theorem r347 : R 8692308 10117716 := joinSeg r346 (seg c347)
private theorem r348 : R 8692308 10121812 := joinSeg r347 (seg c348)
private theorem r349 : R 8692308 10125908 := joinSeg r348 (seg c349)
private theorem r350 : R 8692308 10130004 := joinSeg r349 (seg c350)
private theorem r351 : R 8692308 10134100 := joinSeg r350 (seg c351)
private theorem r352 : R 8692308 10138196 := joinSeg r351 (seg c352)
private theorem r353 : R 8692308 10142292 := joinSeg r352 (seg c353)
private theorem r354 : R 8692308 10146388 := joinSeg r353 (seg c354)
private theorem r355 : R 8692308 10150484 := joinSeg r354 (seg c355)
private theorem r356 : R 8692308 10154580 := joinSeg r355 (seg c356)
private theorem r357 : R 8692308 10158676 := joinSeg r356 (seg c357)
private theorem r358 : R 8692308 10162772 := joinSeg r357 (seg c358)
private theorem r359 : R 8692308 10166868 := joinSeg r358 (seg c359)
private theorem r360 : R 8692308 10170964 := joinSeg r359 (seg c360)
private theorem r361 : R 8692308 10175060 := joinSeg r360 (seg c361)
private theorem r362 : R 8692308 10179156 := joinSeg r361 (seg c362)
private theorem r363 : R 8692308 10183252 := joinSeg r362 (seg c363)
private theorem r364 : R 8692308 10187348 := joinSeg r363 (seg c364)
private theorem r365 : R 8692308 10191444 := joinSeg r364 (seg c365)
private theorem r366 : R 8692308 10195540 := joinSeg r365 (seg c366)
private theorem r367 : R 8692308 10199636 := joinSeg r366 (seg c367)
private theorem r368 : R 8692308 10203732 := joinSeg r367 (seg c368)
private theorem r369 : R 8692308 10207828 := joinSeg r368 (seg c369)
private theorem r370 : R 8692308 10211924 := joinSeg r369 (seg c370)
private theorem r371 : R 8692308 10216020 := joinSeg r370 (seg c371)
private theorem r372 : R 8692308 10220116 := joinSeg r371 (seg c372)
private theorem r373 : R 8692308 10224212 := joinSeg r372 (seg c373)
private theorem r374 : R 8692308 10228308 := joinSeg r373 (seg c374)
private theorem r375 : R 8692308 10232404 := joinSeg r374 (seg c375)
private theorem r376 : R 8692308 10236500 := joinSeg r375 (seg c376)
private theorem r377 : R 8692308 10240596 := joinSeg r376 (seg c377)
private theorem r378 : R 8692308 10244692 := joinSeg r377 (seg c378)
private theorem r379 : R 8692308 10248788 := joinSeg r378 (seg c379)
private theorem r380 : R 8692308 10252884 := joinSeg r379 (seg c380)
private theorem r381 : R 8692308 10256980 := joinSeg r380 (seg c381)
private theorem r382 : R 8692308 10261076 := joinSeg r381 (seg c382)
private theorem r383 : R 8692308 10265172 := joinSeg r382 (seg c383)
private theorem r384 : R 8692308 10269268 := joinSeg r383 (seg c384)
private theorem r385 : R 8692308 10273364 := joinSeg r384 (seg c385)
private theorem r386 : R 8692308 10277460 := joinSeg r385 (seg c386)
private theorem r387 : R 8692308 10281556 := joinSeg r386 (seg c387)
private theorem r388 : R 8692308 10285652 := joinSeg r387 (seg c388)
private theorem r389 : R 8692308 10289748 := joinSeg r388 (seg c389)
private theorem r390 : R 8692308 10293844 := joinSeg r389 (seg c390)
private theorem r391 : R 8692308 10297940 := joinSeg r390 (seg c391)
private theorem r392 : R 8692308 10302036 := joinSeg r391 (seg c392)
private theorem r393 : R 8692308 10306132 := joinSeg r392 (seg c393)
private theorem r394 : R 8692308 10310228 := joinSeg r393 (seg c394)
private theorem r395 : R 8692308 10314324 := joinSeg r394 (seg c395)
private theorem r396 : R 8692308 10318420 := joinSeg r395 (seg c396)
private theorem r397 : R 8692308 10322516 := joinSeg r396 (seg c397)
private theorem r398 : R 8692308 10326612 := joinSeg r397 (seg c398)
private theorem r399 : R 8692308 10330708 := joinSeg r398 (seg c399)
private theorem r400 : R 8692308 10334804 := joinSeg r399 (seg c400)
private theorem r401 : R 8692308 10338900 := joinSeg r400 (seg c401)
private theorem r402 : R 8692308 10342996 := joinSeg r401 (seg c402)
private theorem r403 : R 8692308 10347092 := joinSeg r402 (seg c403)
private theorem r404 : R 8692308 10351188 := joinSeg r403 (seg c404)
private theorem r405 : R 8692308 10355284 := joinSeg r404 (seg c405)
private theorem r406 : R 8692308 10359380 := joinSeg r405 (seg c406)
private theorem r407 : R 8692308 10363476 := joinSeg r406 (seg c407)
private theorem r408 : R 8692308 10367572 := joinSeg r407 (seg c408)
private theorem r409 : R 8692308 10371668 := joinSeg r408 (seg c409)
private theorem r410 : R 8692308 10375764 := joinSeg r409 (seg c410)
private theorem r411 : R 8692308 10379860 := joinSeg r410 (seg c411)
private theorem r412 : R 8692308 10383956 := joinSeg r411 (seg c412)
private theorem r413 : R 8692308 10388052 := joinSeg r412 (seg c413)
private theorem r414 : R 8692308 10392148 := joinSeg r413 (seg c414)
private theorem r415 : R 8692308 10396244 := joinSeg r414 (seg c415)
private theorem r416 : R 8692308 10400340 := joinSeg r415 (seg c416)
private theorem r417 : R 8692308 10404436 := joinSeg r416 (seg c417)
private theorem r418 : R 8692308 10408532 := joinSeg r417 (seg c418)
private theorem r419 : R 8692308 10412628 := joinSeg r418 (seg c419)
private theorem r420 : R 8692308 10416724 := joinSeg r419 (seg c420)
private theorem r421 : R 8692308 10420820 := joinSeg r420 (seg c421)
private theorem r422 : R 8692308 10424916 := joinSeg r421 (seg c422)
private theorem r423 : R 8692308 10429012 := joinSeg r422 (seg c423)
private theorem r424 : R 8692308 10433108 := joinSeg r423 (seg c424)
private theorem r425 : R 8692308 10437204 := joinSeg r424 (seg c425)
private theorem r426 : R 8692308 10441300 := joinSeg r425 (seg c426)
private theorem r427 : R 8692308 10445396 := joinSeg r426 (seg c427)
private theorem r428 : R 8692308 10449492 := joinSeg r427 (seg c428)
private theorem r429 : R 8692308 10453588 := joinSeg r428 (seg c429)
private theorem r430 : R 8692308 10457684 := joinSeg r429 (seg c430)
private theorem r431 : R 8692308 10461780 := joinSeg r430 (seg c431)
private theorem r432 : R 8692308 10465876 := joinSeg r431 (seg c432)
private theorem r433 : R 8692308 10469972 := joinSeg r432 (seg c433)
private theorem r434 : R 8692308 10474068 := joinSeg r433 (seg c434)
private theorem r435 : R 8692308 10478164 := joinSeg r434 (seg c435)
private theorem r436 : R 8692308 10482260 := joinSeg r435 (seg c436)
private theorem r437 : R 8692308 10486356 := joinSeg r436 (seg c437)
private theorem r438 : R 8692308 10490452 := joinSeg r437 (seg c438)
private theorem r439 : R 8692308 10494548 := joinSeg r438 (seg c439)
private theorem r440 : R 8692308 10498644 := joinSeg r439 (seg c440)
private theorem r441 : R 8692308 10502740 := joinSeg r440 (seg c441)
private theorem r442 : R 8692308 10506836 := joinSeg r441 (seg c442)
private theorem r443 : R 8692308 10510932 := joinSeg r442 (seg c443)
private theorem r444 : R 8692308 10515028 := joinSeg r443 (seg c444)
private theorem r445 : R 8692308 10519124 := joinSeg r444 (seg c445)
private theorem r446 : R 8692308 10523220 := joinSeg r445 (seg c446)
private theorem r447 : R 8692308 10527316 := joinSeg r446 (seg c447)
private theorem r448 : R 8692308 10531412 := joinSeg r447 (seg c448)
private theorem r449 : R 8692308 10535508 := joinSeg r448 (seg c449)
private theorem r450 : R 8692308 10539604 := joinSeg r449 (seg c450)
private theorem r451 : R 8692308 10543700 := joinSeg r450 (seg c451)
private theorem r452 : R 8692308 10547796 := joinSeg r451 (seg c452)
private theorem r453 : R 8692308 10551892 := joinSeg r452 (seg c453)
private theorem r454 : R 8692308 10555988 := joinSeg r453 (seg c454)
private theorem r455 : R 8692308 10560084 := joinSeg r454 (seg c455)
private theorem r456 : R 8692308 10564180 := joinSeg r455 (seg c456)
private theorem r457 : R 8692308 10568276 := joinSeg r456 (seg c457)
private theorem r458 : R 8692308 10572372 := joinSeg r457 (seg c458)
private theorem r459 : R 8692308 10576468 := joinSeg r458 (seg c459)
private theorem r460 : R 8692308 10580564 := joinSeg r459 (seg c460)
private theorem r461 : R 8692308 10584660 := joinSeg r460 (seg c461)
private theorem r462 : R 8692308 10588756 := joinSeg r461 (seg c462)
private theorem r463 : R 8692308 10592852 := joinSeg r462 (seg c463)
private theorem r464 : R 8692308 10596948 := joinSeg r463 (seg c464)
private theorem r465 : R 8692308 10601044 := joinSeg r464 (seg c465)
private theorem r466 : R 8692308 10605140 := joinSeg r465 (seg c466)
private theorem r467 : R 8692308 10609236 := joinSeg r466 (seg c467)
private theorem r468 : R 8692308 10613332 := joinSeg r467 (seg c468)
private theorem r469 : R 8692308 10617428 := joinSeg r468 (seg c469)
private theorem r470 : R 8692308 10621524 := joinSeg r469 (seg c470)
private theorem r471 : R 8692308 10625620 := joinSeg r470 (seg c471)
private theorem r472 : R 8692308 10629716 := joinSeg r471 (seg c472)
private theorem r473 : R 8692308 10633812 := joinSeg r472 (seg c473)
private theorem r474 : R 8692308 10637908 := joinSeg r473 (seg c474)
private theorem r475 : R 8692308 10642004 := joinSeg r474 (seg c475)
private theorem r476 : R 8692308 10646100 := joinSeg r475 (seg c476)
private theorem r477 : R 8692308 10650196 := joinSeg r476 (seg c477)
private theorem r478 : R 8692308 10654292 := joinSeg r477 (seg c478)
private theorem r479 : R 8692308 10658388 := joinSeg r478 (seg c479)
private theorem r480 : R 8692308 10662484 := joinSeg r479 (seg c480)
private theorem r481 : R 8692308 10666580 := joinSeg r480 (seg c481)
private theorem r482 : R 8692308 10670676 := joinSeg r481 (seg c482)
private theorem r483 : R 8692308 10674772 := joinSeg r482 (seg c483)
private theorem r484 : R 8692308 10678868 := joinSeg r483 (seg c484)
private theorem r485 : R 8692308 10682964 := joinSeg r484 (seg c485)
private theorem r486 : R 8692308 10687060 := joinSeg r485 (seg c486)
private theorem r487 : R 8692308 10691156 := joinSeg r486 (seg c487)
private theorem r488 : R 8692308 10695252 := joinSeg r487 (seg c488)
private theorem r489 : R 8692308 10699348 := joinSeg r488 (seg c489)
private theorem r490 : R 8692308 10703444 := joinSeg r489 (seg c490)
private theorem r491 : R 8692308 10707540 := joinSeg r490 (seg c491)
private theorem r492 : R 8692308 10711636 := joinSeg r491 (seg c492)
private theorem r493 : R 8692308 10715732 := joinSeg r492 (seg c493)
private theorem r494 : R 8692308 10719828 := joinSeg r493 (seg c494)
private theorem r495 : R 8692308 10723924 := joinSeg r494 (seg c495)
private theorem r496 : R 8692308 10728020 := joinSeg r495 (seg c496)
private theorem r497 : R 8692308 10732116 := joinSeg r496 (seg c497)
private theorem r498 : R 8692308 10736212 := joinSeg r497 (seg c498)
private theorem r499 : R 8692308 10740308 := joinSeg r498 (seg c499)
private theorem r500 : R 8692308 10744404 := joinSeg r499 (seg c500)
private theorem r501 : R 8692308 10748500 := joinSeg r500 (seg c501)
private theorem r502 : R 8692308 10752596 := joinSeg r501 (seg c502)
private theorem r503 : R 8692308 10756692 := joinSeg r502 (seg c503)
private theorem r504 : R 8692308 10760788 := joinSeg r503 (seg c504)
private theorem r505 : R 8692308 10764884 := joinSeg r504 (seg c505)
private theorem r506 : R 8692308 10768980 := joinSeg r505 (seg c506)
private theorem r507 : R 8692308 10773076 := joinSeg r506 (seg c507)
private theorem r508 : R 8692308 10777172 := joinSeg r507 (seg c508)
private theorem r509 : R 8692308 10781268 := joinSeg r508 (seg c509)
private theorem r510 : R 8692308 10785364 := joinSeg r509 (seg c510)
private theorem r511 : R 8692308 10789460 := joinSeg r510 (seg c511)
private theorem r512 : R 8692308 10793556 := joinSeg r511 (seg c512)
private theorem r513 : R 8692308 10797652 := joinSeg r512 (seg c513)
private theorem r514 : R 8692308 10801748 := joinSeg r513 (seg c514)
private theorem r515 : R 8692308 10805844 := joinSeg r514 (seg c515)
private theorem r516 : R 8692308 10809940 := joinSeg r515 (seg c516)
private theorem r517 : R 8692308 10814036 := joinSeg r516 (seg c517)
private theorem r518 : R 8692308 10818132 := joinSeg r517 (seg c518)
private theorem r519 : R 8692308 10822228 := joinSeg r518 (seg c519)
private theorem r520 : R 8692308 10826324 := joinSeg r519 (seg c520)
private theorem r521 : R 8692308 10830420 := joinSeg r520 (seg c521)
private theorem r522 : R 8692308 10834516 := joinSeg r521 (seg c522)
private theorem r523 : R 8692308 10838612 := joinSeg r522 (seg c523)
private theorem r524 : R 8692308 10842708 := joinSeg r523 (seg c524)
private theorem r525 : R 8692308 10846804 := joinSeg r524 (seg c525)
private theorem r526 : R 8692308 10850900 := joinSeg r525 (seg c526)
private theorem r527 : R 8692308 10854996 := joinSeg r526 (seg c527)
private theorem r528 : R 8692308 10859092 := joinSeg r527 (seg c528)
private theorem r529 : R 8692308 10863188 := joinSeg r528 (seg c529)
private theorem r530 : R 8692308 10867284 := joinSeg r529 (seg c530)
private theorem r531 : R 8692308 10871380 := joinSeg r530 (seg c531)
private theorem r532 : R 8692308 10875476 := joinSeg r531 (seg c532)
private theorem r533 : R 8692308 10879572 := joinSeg r532 (seg c533)
private theorem r534 : R 8692308 10883668 := joinSeg r533 (seg c534)
private theorem r535 : R 8692308 10887764 := joinSeg r534 (seg c535)
private theorem r536 : R 8692308 10891860 := joinSeg r535 (seg c536)
private theorem r537 : R 8692308 10895956 := joinSeg r536 (seg c537)
private theorem r538 : R 8692308 10900052 := joinSeg r537 (seg c538)
private theorem r539 : R 8692308 10904148 := joinSeg r538 (seg c539)
private theorem r540 : R 8692308 10908244 := joinSeg r539 (seg c540)
private theorem r541 : R 8692308 10912340 := joinSeg r540 (seg c541)
private theorem r542 : R 8692308 10916436 := joinSeg r541 (seg c542)
private theorem r543 : R 8692308 10920532 := joinSeg r542 (seg c543)
private theorem r544 : R 8692308 10924628 := joinSeg r543 (seg c544)
private theorem r545 : R 8692308 10928724 := joinSeg r544 (seg c545)
private theorem r546 : R 8692308 10932820 := joinSeg r545 (seg c546)
private theorem r547 : R 8692308 10936916 := joinSeg r546 (seg c547)
private theorem r548 : R 8692308 10941012 := joinSeg r547 (seg c548)
private theorem r549 : R 8692308 10945108 := joinSeg r548 (seg c549)
private theorem r550 : R 8692308 10949204 := joinSeg r549 (seg c550)
private theorem r551 : R 8692308 10953300 := joinSeg r550 (seg c551)
private theorem r552 : R 8692308 10957396 := joinSeg r551 (seg c552)
private theorem r553 : R 8692308 10961492 := joinSeg r552 (seg c553)
private theorem r554 : R 8692308 10965588 := joinSeg r553 (seg c554)
private theorem r555 : R 8692308 10969684 := joinSeg r554 (seg c555)
private theorem r556 : R 8692308 10973780 := joinSeg r555 (seg c556)
private theorem r557 : R 8692308 10977876 := joinSeg r556 (seg c557)
private theorem r558 : R 8692308 10981972 := joinSeg r557 (seg c558)
private theorem r559 : R 8692308 10986068 := joinSeg r558 (seg c559)
private theorem r560 : R 8692308 10990164 := joinSeg r559 (seg c560)
private theorem r561 : R 8692308 10994260 := joinSeg r560 (seg c561)
private theorem r562 : R 8692308 10998356 := joinSeg r561 (seg c562)
private theorem r563 : R 8692308 11002452 := joinSeg r562 (seg c563)
private theorem r564 : R 8692308 11006548 := joinSeg r563 (seg c564)
private theorem r565 : R 8692308 11010644 := joinSeg r564 (seg c565)
private theorem r566 : R 8692308 11014740 := joinSeg r565 (seg c566)
private theorem r567 : R 8692308 11018836 := joinSeg r566 (seg c567)
private theorem r568 : R 8692308 11022932 := joinSeg r567 (seg c568)
private theorem r569 : R 8692308 11027028 := joinSeg r568 (seg c569)
private theorem r570 : R 8692308 11031124 := joinSeg r569 (seg c570)
private theorem r571 : R 8692308 11035220 := joinSeg r570 (seg c571)
private theorem r572 : R 8692308 11039316 := joinSeg r571 (seg c572)
private theorem r573 : R 8692308 11043412 := joinSeg r572 (seg c573)
private theorem r574 : R 8692308 11047508 := joinSeg r573 (seg c574)
private theorem r575 : R 8692308 11051604 := joinSeg r574 (seg c575)
private theorem r576 : R 8692308 11055700 := joinSeg r575 (seg c576)
private theorem r577 : R 8692308 11059796 := joinSeg r576 (seg c577)
private theorem r578 : R 8692308 11063892 := joinSeg r577 (seg c578)
private theorem r579 : R 8692308 11067988 := joinSeg r578 (seg c579)
private theorem r580 : R 8692308 11072084 := joinSeg r579 (seg c580)
private theorem r581 : R 8692308 11076180 := joinSeg r580 (seg c581)
private theorem r582 : R 8692308 11080276 := joinSeg r581 (seg c582)
private theorem r583 : R 8692308 11084372 := joinSeg r582 (seg c583)
private theorem r584 : R 8692308 11088468 := joinSeg r583 (seg c584)
private theorem r585 : R 8692308 11092564 := joinSeg r584 (seg c585)
private theorem r586 : R 8692308 11096660 := joinSeg r585 (seg c586)
private theorem r587 : R 8692308 11100756 := joinSeg r586 (seg c587)
private theorem r588 : R 8692308 11104852 := joinSeg r587 (seg c588)
private theorem r589 : R 8692308 11108948 := joinSeg r588 (seg c589)
private theorem r590 : R 8692308 11113044 := joinSeg r589 (seg c590)
private theorem r591 : R 8692308 11117140 := joinSeg r590 (seg c591)
private theorem r592 : R 8692308 11121236 := joinSeg r591 (seg c592)
private theorem r593 : R 8692308 11125332 := joinSeg r592 (seg c593)
private theorem r594 : R 8692308 11129428 := joinSeg r593 (seg c594)
private theorem r595 : R 8692308 11133524 := joinSeg r594 (seg c595)
private theorem r596 : R 8692308 11137620 := joinSeg r595 (seg c596)
private theorem r597 : R 8692308 11141716 := joinSeg r596 (seg c597)
private theorem r598 : R 8692308 11145812 := joinSeg r597 (seg c598)
private theorem r599 : R 8692308 11149908 := joinSeg r598 (seg c599)
private theorem r600 : R 8692308 11154004 := joinSeg r599 (seg c600)
private theorem r601 : R 8692308 11158100 := joinSeg r600 (seg c601)
private theorem r602 : R 8692308 11162196 := joinSeg r601 (seg c602)
private theorem r603 : R 8692308 11166292 := joinSeg r602 (seg c603)
private theorem r604 : R 8692308 11170388 := joinSeg r603 (seg c604)
private theorem r605 : R 8692308 11174484 := joinSeg r604 (seg c605)
private theorem r606 : R 8692308 11178580 := joinSeg r605 (seg c606)
private theorem r607 : R 8692308 11182676 := joinSeg r606 (seg c607)
private theorem r608 : R 8692308 11186772 := joinSeg r607 (seg c608)
private theorem r609 : R 8692308 11190868 := joinSeg r608 (seg c609)
private theorem r610 : R 8692308 11194964 := joinSeg r609 (seg c610)
private theorem r611 : R 8692308 11199060 := joinSeg r610 (seg c611)
private theorem r612 : R 8692308 11203156 := joinSeg r611 (seg c612)
private theorem r613 : R 8692308 11207252 := joinSeg r612 (seg c613)
private theorem r614 : R 8692308 11211348 := joinSeg r613 (seg c614)
private theorem r615 : R 8692308 11215444 := joinSeg r614 (seg c615)
private theorem r616 : R 8692308 11219540 := joinSeg r615 (seg c616)
private theorem r617 : R 8692308 11223636 := joinSeg r616 (seg c617)
private theorem r618 : R 8692308 11227732 := joinSeg r617 (seg c618)
private theorem r619 : R 8692308 11231828 := joinSeg r618 (seg c619)
private theorem r620 : R 8692308 11235924 := joinSeg r619 (seg c620)
private theorem r621 : R 8692308 11240020 := joinSeg r620 (seg c621)
private theorem r622 : R 8692308 11244116 := joinSeg r621 (seg c622)
private theorem r623 : R 8692308 11248212 := joinSeg r622 (seg c623)
private theorem r624 : R 8692308 11252308 := joinSeg r623 (seg c624)
private theorem r625 : R 8692308 11256404 := joinSeg r624 (seg c625)
private theorem r626 : R 8692308 11260500 := joinSeg r625 (seg c626)
private theorem r627 : R 8692308 11264596 := joinSeg r626 (seg c627)
private theorem r628 : R 8692308 11268692 := joinSeg r627 (seg c628)
private theorem r629 : R 8692308 11272788 := joinSeg r628 (seg c629)
private theorem r630 : R 8692308 11276884 := joinSeg r629 (seg c630)
private theorem r631 : R 8692308 11280980 := joinSeg r630 (seg c631)
private theorem r632 : R 8692308 11285076 := joinSeg r631 (seg c632)
private theorem r633 : R 8692308 11289172 := joinSeg r632 (seg c633)
private theorem r634 : R 8692308 11293268 := joinSeg r633 (seg c634)
private theorem r635 : R 8692308 11297364 := joinSeg r634 (seg c635)
private theorem r636 : R 8692308 11301460 := joinSeg r635 (seg c636)
private theorem r637 : R 8692308 11305556 := joinSeg r636 (seg c637)
private theorem r638 : R 8692308 11309652 := joinSeg r637 (seg c638)
private theorem r639 : R 8692308 11313748 := joinSeg r638 (seg c639)
private theorem r640 : R 8692308 11317844 := joinSeg r639 (seg c640)
private theorem r641 : R 8692308 11321940 := joinSeg r640 (seg c641)
private theorem r642 : R 8692308 11326036 := joinSeg r641 (seg c642)
private theorem r643 : R 8692308 11330132 := joinSeg r642 (seg c643)
private theorem r644 : R 8692308 11334228 := joinSeg r643 (seg c644)
private theorem r645 : R 8692308 11338324 := joinSeg r644 (seg c645)
private theorem r646 : R 8692308 11342420 := joinSeg r645 (seg c646)
private theorem r647 : R 8692308 11346516 := joinSeg r646 (seg c647)
private theorem r648 : R 8692308 11350612 := joinSeg r647 (seg c648)
private theorem r649 : R 8692308 11354708 := joinSeg r648 (seg c649)
private theorem r650 : R 8692308 11358804 := joinSeg r649 (seg c650)
private theorem r651 : R 8692308 11362900 := joinSeg r650 (seg c651)
private theorem r652 : R 8692308 11366996 := joinSeg r651 (seg c652)
private theorem r653 : R 8692308 11371092 := joinSeg r652 (seg c653)
private theorem r654 : R 8692308 11375188 := joinSeg r653 (seg c654)
private theorem r655 : R 8692308 11379284 := joinSeg r654 (seg c655)
private theorem r656 : R 8692308 11383380 := joinSeg r655 (seg c656)
private theorem r657 : R 8692308 11387476 := joinSeg r656 (seg c657)
private theorem r658 : R 8692308 11391572 := joinSeg r657 (seg c658)
private theorem r659 : R 8692308 11395668 := joinSeg r658 (seg c659)
private theorem r660 : R 8692308 11399764 := joinSeg r659 (seg c660)
private theorem r661 : R 8692308 11403860 := joinSeg r660 (seg c661)
private theorem r662 : R 8692308 11407956 := joinSeg r661 (seg c662)
private theorem r663 : R 8692308 11412052 := joinSeg r662 (seg c663)
private theorem r664 : R 8692308 11416148 := joinSeg r663 (seg c664)
private theorem r665 : R 8692308 11420244 := joinSeg r664 (seg c665)
private theorem r666 : R 8692308 11424340 := joinSeg r665 (seg c666)
private theorem r667 : R 8692308 11428436 := joinSeg r666 (seg c667)
private theorem r668 : R 8692308 11432532 := joinSeg r667 (seg c668)
private theorem r669 : R 8692308 11436628 := joinSeg r668 (seg c669)
private theorem r670 : R 8692308 11440724 := joinSeg r669 (seg c670)
private theorem r671 : R 8692308 11444820 := joinSeg r670 (seg c671)
private theorem r672 : R 8692308 11448916 := joinSeg r671 (seg c672)
private theorem r673 : R 8692308 11453012 := joinSeg r672 (seg c673)
private theorem r674 : R 8692308 11457108 := joinSeg r673 (seg c674)
private theorem r675 : R 8692308 11461204 := joinSeg r674 (seg c675)
private theorem r676 : R 8692308 11465300 := joinSeg r675 (seg c676)
private theorem r677 : R 8692308 11469396 := joinSeg r676 (seg c677)
private theorem r678 : R 8692308 11473492 := joinSeg r677 (seg c678)
private theorem r679 : R 8692308 11477588 := joinSeg r678 (seg c679)
private theorem r680 : R 8692308 11481684 := joinSeg r679 (seg c680)
private theorem r681 : R 8692308 11485780 := joinSeg r680 (seg c681)
private theorem r682 : R 8692308 11489876 := joinSeg r681 (seg c682)
private theorem r683 : R 8692308 11493972 := joinSeg r682 (seg c683)
private theorem r684 : R 8692308 11498068 := joinSeg r683 (seg c684)
private theorem r685 : R 8692308 11502164 := joinSeg r684 (seg c685)
private theorem r686 : R 8692308 11506260 := joinSeg r685 (seg c686)
private theorem r687 : R 8692308 11510356 := joinSeg r686 (seg c687)
private theorem r688 : R 8692308 11514452 := joinSeg r687 (seg c688)
private theorem r689 : R 8692308 11518548 := joinSeg r688 (seg c689)
private theorem r690 : R 8692308 11522644 := joinSeg r689 (seg c690)
private theorem r691 : R 8692308 11526740 := joinSeg r690 (seg c691)
private theorem r692 : R 8692308 11530836 := joinSeg r691 (seg c692)
private theorem r693 : R 8692308 11534932 := joinSeg r692 (seg c693)
private theorem r694 : R 8692308 11539028 := joinSeg r693 (seg c694)
private theorem r695 : R 8692308 11543124 := joinSeg r694 (seg c695)
private theorem r696 : R 8692308 11547220 := joinSeg r695 (seg c696)
private theorem r697 : R 8692308 11551316 := joinSeg r696 (seg c697)
private theorem r698 : R 8692308 11555412 := joinSeg r697 (seg c698)
private theorem r699 : R 8692308 11559508 := joinSeg r698 (seg c699)
private theorem r700 : R 8692308 11563604 := joinSeg r699 (seg c700)
private theorem r701 : R 8692308 11567700 := joinSeg r700 (seg c701)
private theorem r702 : R 8692308 11571796 := joinSeg r701 (seg c702)
private theorem r703 : R 8692308 11575892 := joinSeg r702 (seg c703)
private theorem r704 : R 8692308 11579988 := joinSeg r703 (seg c704)
private theorem r705 : R 8692308 11584084 := joinSeg r704 (seg c705)
private theorem r706 : R 8692308 11588180 := joinSeg r705 (seg c706)
private theorem r707 : R 8692308 11592276 := joinSeg r706 (seg c707)
private theorem r708 : R 8692308 11596372 := joinSeg r707 (seg c708)
private theorem r709 : R 8692308 11600468 := joinSeg r708 (seg c709)
private theorem r710 : R 8692308 11604564 := joinSeg r709 (seg c710)
private theorem r711 : R 8692308 11608660 := joinSeg r710 (seg c711)
private theorem r712 : R 8692308 11612756 := joinSeg r711 (seg c712)
private theorem r713 : R 8692308 11616852 := joinSeg r712 (seg c713)
private theorem r714 : R 8692308 11620948 := joinSeg r713 (seg c714)
private theorem r715 : R 8692308 11625044 := joinSeg r714 (seg c715)
private theorem r716 : R 8692308 11629140 := joinSeg r715 (seg c716)
private theorem r717 : R 8692308 11633236 := joinSeg r716 (seg c717)
private theorem r718 : R 8692308 11637332 := joinSeg r717 (seg c718)
private theorem r719 : R 8692308 11641428 := joinSeg r718 (seg c719)
private theorem r720 : R 8692308 11645524 := joinSeg r719 (seg c720)
private theorem r721 : R 8692308 11649620 := joinSeg r720 (seg c721)
private theorem r722 : R 8692308 11653716 := joinSeg r721 (seg c722)
private theorem r723 : R 8692308 11657812 := joinSeg r722 (seg c723)
private theorem r724 : R 8692308 11661908 := joinSeg r723 (seg c724)
private theorem r725 : R 8692308 11666004 := joinSeg r724 (seg c725)
private theorem r726 : R 8692308 11670100 := joinSeg r725 (seg c726)
private theorem r727 : R 8692308 11674196 := joinSeg r726 (seg c727)
private theorem r728 : R 8692308 11678292 := joinSeg r727 (seg c728)
private theorem r729 : R 8692308 11682388 := joinSeg r728 (seg c729)
private theorem r730 : R 8692308 11686484 := joinSeg r729 (seg c730)
private theorem r731 : R 8692308 11690580 := joinSeg r730 (seg c731)
private theorem r732 : R 8692308 11694676 := joinSeg r731 (seg c732)
private theorem r733 : R 8692308 11698772 := joinSeg r732 (seg c733)
private theorem r734 : R 8692308 11702868 := joinSeg r733 (seg c734)
private theorem r735 : R 8692308 11706964 := joinSeg r734 (seg c735)
private theorem r736 : R 8692308 11711060 := joinSeg r735 (seg c736)
private theorem r737 : R 8692308 11715156 := joinSeg r736 (seg c737)
private theorem r738 : R 8692308 11719252 := joinSeg r737 (seg c738)
private theorem r739 : R 8692308 11723348 := joinSeg r738 (seg c739)
private theorem r740 : R 8692308 11727444 := joinSeg r739 (seg c740)
private theorem r741 : R 8692308 11731540 := joinSeg r740 (seg c741)
private theorem r742 : R 8692308 11735636 := joinSeg r741 (seg c742)
private theorem r743 : R 8692308 11739732 := joinSeg r742 (seg c743)
private theorem r744 : R 8692308 11743828 := joinSeg r743 (seg c744)
private theorem r745 : R 8692308 11747924 := joinSeg r744 (seg c745)
private theorem r746 : R 8692308 11752020 := joinSeg r745 (seg c746)
private theorem r747 : R 8692308 11756116 := joinSeg r746 (seg c747)
private theorem r748 : R 8692308 11760212 := joinSeg r747 (seg c748)
private theorem r749 : R 8692308 11764308 := joinSeg r748 (seg c749)
private theorem r750 : R 8692308 11768404 := joinSeg r749 (seg c750)
private theorem r751 : R 8692308 11772500 := joinSeg r750 (seg c751)
private theorem r752 : R 8692308 11776596 := joinSeg r751 (seg c752)
private theorem r753 : R 8692308 11780692 := joinSeg r752 (seg c753)
private theorem r754 : R 8692308 11784788 := joinSeg r753 (seg c754)
private theorem r755 : R 8692308 11788884 := joinSeg r754 (seg c755)
private theorem r756 : R 8692308 11792980 := joinSeg r755 (seg c756)
private theorem r757 : R 8692308 11797076 := joinSeg r756 (seg c757)
private theorem r758 : R 8692308 11801172 := joinSeg r757 (seg c758)
private theorem r759 : R 8692308 11805268 := joinSeg r758 (seg c759)
private theorem r760 : R 8692308 11809364 := joinSeg r759 (seg c760)
private theorem r761 : R 8692308 11813460 := joinSeg r760 (seg c761)
private theorem r762 : R 8692308 11817556 := joinSeg r761 (seg c762)
private theorem r763 : R 8692308 11821652 := joinSeg r762 (seg c763)
private theorem r764 : R 8692308 11825748 := joinSeg r763 (seg c764)
private theorem r765 : R 8692308 11829844 := joinSeg r764 (seg c765)
private theorem r766 : R 8692308 11833940 := joinSeg r765 (seg c766)
private theorem r767 : R 8692308 11838036 := joinSeg r766 (seg c767)
private theorem r768 : R 8692308 11842132 := joinSeg r767 (seg c768)
private theorem r769 : R 8692308 11846228 := joinSeg r768 (seg c769)
private theorem r770 : R 8692308 11850324 := joinSeg r769 (seg c770)
private theorem r771 : R 8692308 11854420 := joinSeg r770 (seg c771)
private theorem r772 : R 8692308 11858516 := joinSeg r771 (seg c772)
private theorem r773 : R 8692308 11862612 := joinSeg r772 (seg c773)
private theorem r774 : R 8692308 11866708 := joinSeg r773 (seg c774)
private theorem r775 : R 8692308 11870804 := joinSeg r774 (seg c775)
private theorem r776 : R 8692308 11874900 := joinSeg r775 (seg c776)
private theorem r777 : R 8692308 11878996 := joinSeg r776 (seg c777)
private theorem r778 : R 8692308 11883092 := joinSeg r777 (seg c778)
private theorem r779 : R 8692308 11887188 := joinSeg r778 (seg c779)
private theorem r780 : R 8692308 11891284 := joinSeg r779 (seg c780)
private theorem r781 : R 8692308 11895380 := joinSeg r780 (seg c781)
private theorem r782 : R 8692308 11899476 := joinSeg r781 (seg c782)
private theorem r783 : R 8692308 11903572 := joinSeg r782 (seg c783)
private theorem r784 : R 8692308 11907668 := joinSeg r783 (seg c784)
private theorem r785 : R 8692308 11911764 := joinSeg r784 (seg c785)
private theorem r786 : R 8692308 11915860 := joinSeg r785 (seg c786)
private theorem r787 : R 8692308 11919956 := joinSeg r786 (seg c787)
private theorem r788 : R 8692308 11924052 := joinSeg r787 (seg c788)
private theorem r789 : R 8692308 11928148 := joinSeg r788 (seg c789)
private theorem r790 : R 8692308 11932244 := joinSeg r789 (seg c790)
private theorem r791 : R 8692308 11936340 := joinSeg r790 (seg c791)
private theorem r792 : R 8692308 11940436 := joinSeg r791 (seg c792)
private theorem r793 : R 8692308 11944532 := joinSeg r792 (seg c793)
private theorem r794 : R 8692308 11948628 := joinSeg r793 (seg c794)
private theorem r795 : R 8692308 11952724 := joinSeg r794 (seg c795)
private theorem r796 : R 8692308 11956820 := joinSeg r795 (seg c796)
private theorem r797 : R 8692308 11960916 := joinSeg r796 (seg c797)
private theorem r798 : R 8692308 11965012 := joinSeg r797 (seg c798)
private theorem r799 : R 8692308 11969108 := joinSeg r798 (seg c799)
private theorem r800 : R 8692308 11973204 := joinSeg r799 (seg c800)
private theorem r801 : R 8692308 11977300 := joinSeg r800 (seg c801)
private theorem r802 : R 8692308 11981396 := joinSeg r801 (seg c802)
private theorem r803 : R 8692308 11985492 := joinSeg r802 (seg c803)
private theorem r804 : R 8692308 11989588 := joinSeg r803 (seg c804)
private theorem r805 : R 8692308 11993684 := joinSeg r804 (seg c805)
private theorem r806 : R 8692308 11997780 := joinSeg r805 (seg c806)
private theorem r807 : R 8692308 12001876 := joinSeg r806 (seg c807)
private theorem r808 : R 8692308 12005972 := joinSeg r807 (seg c808)
private theorem r809 : R 8692308 12010068 := joinSeg r808 (seg c809)
private theorem r810 : R 8692308 12014164 := joinSeg r809 (seg c810)
private theorem r811 : R 8692308 12018260 := joinSeg r810 (seg c811)
private theorem r812 : R 8692308 12022356 := joinSeg r811 (seg c812)
private theorem r813 : R 8692308 12026452 := joinSeg r812 (seg c813)
private theorem r814 : R 8692308 12030548 := joinSeg r813 (seg c814)
private theorem r815 : R 8692308 12034644 := joinSeg r814 (seg c815)
private theorem r816 : R 8692308 12038740 := joinSeg r815 (seg c816)
private theorem r817 : R 8692308 12042836 := joinSeg r816 (seg c817)
private theorem r818 : R 8692308 12046932 := joinSeg r817 (seg c818)
private theorem r819 : R 8692308 12051028 := joinSeg r818 (seg c819)
private theorem r820 : R 8692308 12055124 := joinSeg r819 (seg c820)
private theorem r821 : R 8692308 12059220 := joinSeg r820 (seg c821)
private theorem r822 : R 8692308 12063316 := joinSeg r821 (seg c822)
private theorem r823 : R 8692308 12067412 := joinSeg r822 (seg c823)
private theorem r824 : R 8692308 12071508 := joinSeg r823 (seg c824)
private theorem r825 : R 8692308 12075604 := joinSeg r824 (seg c825)
private theorem r826 : R 8692308 12079700 := joinSeg r825 (seg c826)
private theorem r827 : R 8692308 12083796 := joinSeg r826 (seg c827)
private theorem r828 : R 8692308 12087892 := joinSeg r827 (seg c828)
private theorem r829 : R 8692308 12091988 := joinSeg r828 (seg c829)
private theorem r830 : R 8692308 12096084 := joinSeg r829 (seg c830)
private theorem r831 : R 8692308 12100180 := joinSeg r830 (seg c831)
private theorem r832 : R 8692308 12104276 := joinSeg r831 (seg c832)
private theorem r833 : R 8692308 12108372 := joinSeg r832 (seg c833)
private theorem r834 : R 8692308 12112468 := joinSeg r833 (seg c834)
private theorem r835 : R 8692308 12116564 := joinSeg r834 (seg c835)
private theorem r836 : R 8692308 12120660 := joinSeg r835 (seg c836)
private theorem r837 : R 8692308 12124756 := joinSeg r836 (seg c837)
private theorem r838 : R 8692308 12128852 := joinSeg r837 (seg c838)
private theorem r839 : R 8692308 12132948 := joinSeg r838 (seg c839)
private theorem r840 : R 8692308 12137044 := joinSeg r839 (seg c840)
private theorem r841 : R 8692308 12141140 := joinSeg r840 (seg c841)
private theorem r842 : R 8692308 12145236 := joinSeg r841 (seg c842)
private theorem r843 : R 8692308 12149332 := joinSeg r842 (seg c843)
private theorem r844 : R 8692308 12153428 := joinSeg r843 (seg c844)
private theorem r845 : R 8692308 12157524 := joinSeg r844 (seg c845)
private theorem r846 : R 8692308 12161620 := joinSeg r845 (seg c846)
private theorem r847 : R 8692308 12165716 := joinSeg r846 (seg c847)
private theorem r848 : R 8692308 12169812 := joinSeg r847 (seg c848)
private theorem r849 : R 8692308 12173908 := joinSeg r848 (seg c849)
private theorem r850 : R 8692308 12178004 := joinSeg r849 (seg c850)
private theorem r851 : R 8692308 12182100 := joinSeg r850 (seg c851)
private theorem r852 : R 8692308 12186196 := joinSeg r851 (seg c852)
private theorem r853 : R 8692308 12190292 := joinSeg r852 (seg c853)
private theorem r854 : R 8692308 12194388 := joinSeg r853 (seg c854)
private theorem r855 : R 8692308 12198484 := joinSeg r854 (seg c855)
private theorem r856 : R 8692308 12202580 := joinSeg r855 (seg c856)
private theorem r857 : R 8692308 12206676 := joinSeg r856 (seg c857)
private theorem r858 : R 8692308 12210772 := joinSeg r857 (seg c858)
private theorem r859 : R 8692308 12214868 := joinSeg r858 (seg c859)
private theorem r860 : R 8692308 12218964 := joinSeg r859 (seg c860)
private theorem r861 : R 8692308 12223060 := joinSeg r860 (seg c861)
private theorem r862 : R 8692308 12227156 := joinSeg r861 (seg c862)
private theorem r863 : R 8692308 12231252 := joinSeg r862 (seg c863)
private theorem r864 : R 8692308 12235348 := joinSeg r863 (seg c864)
private theorem r865 : R 8692308 12239444 := joinSeg r864 (seg c865)
private theorem r866 : R 8692308 12243540 := joinSeg r865 (seg c866)
private theorem r867 : R 8692308 12247636 := joinSeg r866 (seg c867)
private theorem r868 : R 8692308 12251732 := joinSeg r867 (seg c868)
private theorem r869 : R 8692308 12255828 := joinSeg r868 (seg c869)
private theorem r870 : R 8692308 12259924 := joinSeg r869 (seg c870)
private theorem r871 : R 8692308 12264020 := joinSeg r870 (seg c871)
private theorem r872 : R 8692308 12268116 := joinSeg r871 (seg c872)
private theorem r873 : R 8692308 12272212 := joinSeg r872 (seg c873)
private theorem r874 : R 8692308 12276308 := joinSeg r873 (seg c874)
private theorem r875 : R 8692308 12280404 := joinSeg r874 (seg c875)
private theorem r876 : R 8692308 12284500 := joinSeg r875 (seg c876)
private theorem r877 : R 8692308 12288596 := joinSeg r876 (seg c877)
private theorem r878 : R 8692308 12292692 := joinSeg r877 (seg c878)
private theorem r879 : R 8692308 12296788 := joinSeg r878 (seg c879)
private theorem r880 : R 8692308 12300884 := joinSeg r879 (seg c880)
private theorem r881 : R 8692308 12304980 := joinSeg r880 (seg c881)
private theorem r882 : R 8692308 12309076 := joinSeg r881 (seg c882)
private theorem r883 : R 8692308 12313172 := joinSeg r882 (seg c883)
private theorem r884 : R 8692308 12317268 := joinSeg r883 (seg c884)
private theorem r885 : R 8692308 12321364 := joinSeg r884 (seg c885)
private theorem r886 : R 8692308 12325460 := joinSeg r885 (seg c886)
private theorem r887 : R 8692308 12329556 := joinSeg r886 (seg c887)
private theorem r888 : R 8692308 12333652 := joinSeg r887 (seg c888)
private theorem r889 : R 8692308 12337748 := joinSeg r888 (seg c889)
private theorem r890 : R 8692308 12341844 := joinSeg r889 (seg c890)
private theorem r891 : R 8692308 12345940 := joinSeg r890 (seg c891)
private theorem r892 : R 8692308 12350036 := joinSeg r891 (seg c892)
private theorem r893 : R 8692308 12354132 := joinSeg r892 (seg c893)
private theorem r894 : R 8692308 12358228 := joinSeg r893 (seg c894)
private theorem r895 : R 8692308 12362324 := joinSeg r894 (seg c895)
private theorem r896 : R 8692308 12366420 := joinSeg r895 (seg c896)
private theorem r897 : R 8692308 12370516 := joinSeg r896 (seg c897)
private theorem r898 : R 8692308 12374612 := joinSeg r897 (seg c898)
private theorem r899 : R 8692308 12378708 := joinSeg r898 (seg c899)
private theorem r900 : R 8692308 12382804 := joinSeg r899 (seg c900)
private theorem r901 : R 8692308 12386900 := joinSeg r900 (seg c901)
private theorem r902 : R 8692308 12390996 := joinSeg r901 (seg c902)
private theorem r903 : R 8692308 12395092 := joinSeg r902 (seg c903)
private theorem r904 : R 8692308 12399188 := joinSeg r903 (seg c904)
private theorem r905 : R 8692308 12403284 := joinSeg r904 (seg c905)
private theorem r906 : R 8692308 12407380 := joinSeg r905 (seg c906)
private theorem r907 : R 8692308 12411476 := joinSeg r906 (seg c907)
private theorem r908 : R 8692308 12415572 := joinSeg r907 (seg c908)
private theorem r909 : R 8692308 12419668 := joinSeg r908 (seg c909)
private theorem r910 : R 8692308 12423764 := joinSeg r909 (seg c910)
private theorem r911 : R 8692308 12427860 := joinSeg r910 (seg c911)
private theorem r912 : R 8692308 12431956 := joinSeg r911 (seg c912)
private theorem r913 : R 8692308 12436052 := joinSeg r912 (seg c913)
private theorem r914 : R 8692308 12440148 := joinSeg r913 (seg c914)
private theorem r915 : R 8692308 12444244 := joinSeg r914 (seg c915)
private theorem r916 : R 8692308 12448340 := joinSeg r915 (seg c916)
private theorem r917 : R 8692308 12452436 := joinSeg r916 (seg c917)
private theorem r918 : R 8692308 12456532 := joinSeg r917 (seg c918)
private theorem r919 : R 8692308 12460628 := joinSeg r918 (seg c919)
private theorem r920 : R 8692308 12464724 := joinSeg r919 (seg c920)
private theorem r921 : R 8692308 12468820 := joinSeg r920 (seg c921)
private theorem r922 : R 8692308 12472916 := joinSeg r921 (seg c922)
private theorem r923 : R 8692308 12477012 := joinSeg r922 (seg c923)
private theorem r924 : R 8692308 12481108 := joinSeg r923 (seg c924)
private theorem r925 : R 8692308 12485204 := joinSeg r924 (seg c925)
private theorem r926 : R 8692308 12489300 := joinSeg r925 (seg c926)
private theorem r927 : R 8692308 12493396 := joinSeg r926 (seg c927)
private theorem r928 : R 8692308 12497492 := joinSeg r927 (seg c928)
private theorem r929 : R 8692308 12499540 := joinSeg r928 (seg c929)
private theorem r930 : R 8692308 12499796 := joinSeg r929 (seg c930)
private theorem r931 : R 8692308 12499924 := joinSeg r930 (seg c931)
private theorem r932 : R 8692308 12499988 := joinSeg r931 (seg c932)
private theorem r933 : R 8692308 12499996 := joinSeg r932 (seg c933)
private theorem r934 : R 8692308 12500000 := joinSeg r933 (seg c934)

theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1.H4 :=
  fun i lo hi => r934 i lo hi
