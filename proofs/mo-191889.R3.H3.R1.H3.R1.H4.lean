import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1
import Mathlib

-- Credit: @benfavre
-- Kernel evaluation of the composite index over the whole block range, in
-- 4096-wide blocks joined by block_sound. Idiom follows the sibling range proofs.

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.compositeIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 9155405 12 = true := by decide +kernel
private theorem c1 : B 9159501 12 = true := by decide +kernel
private theorem c2 : B 9163597 12 = true := by decide +kernel
private theorem c3 : B 9167693 12 = true := by decide +kernel
private theorem c4 : B 9171789 12 = true := by decide +kernel
private theorem c5 : B 9175885 12 = true := by decide +kernel
private theorem c6 : B 9179981 12 = true := by decide +kernel
private theorem c7 : B 9184077 12 = true := by decide +kernel
private theorem c8 : B 9188173 12 = true := by decide +kernel
private theorem c9 : B 9192269 12 = true := by decide +kernel
private theorem c10 : B 9196365 12 = true := by decide +kernel
private theorem c11 : B 9200461 12 = true := by decide +kernel
private theorem c12 : B 9204557 12 = true := by decide +kernel
private theorem c13 : B 9208653 12 = true := by decide +kernel
private theorem c14 : B 9212749 12 = true := by decide +kernel
private theorem c15 : B 9216845 12 = true := by decide +kernel
private theorem c16 : B 9220941 12 = true := by decide +kernel
private theorem c17 : B 9225037 12 = true := by decide +kernel
private theorem c18 : B 9229133 12 = true := by decide +kernel
private theorem c19 : B 9233229 12 = true := by decide +kernel
private theorem c20 : B 9237325 12 = true := by decide +kernel
private theorem c21 : B 9241421 12 = true := by decide +kernel
private theorem c22 : B 9245517 12 = true := by decide +kernel
private theorem c23 : B 9249613 12 = true := by decide +kernel
private theorem c24 : B 9253709 12 = true := by decide +kernel
private theorem c25 : B 9257805 12 = true := by decide +kernel
private theorem c26 : B 9261901 12 = true := by decide +kernel
private theorem c27 : B 9265997 12 = true := by decide +kernel
private theorem c28 : B 9270093 12 = true := by decide +kernel
private theorem c29 : B 9274189 12 = true := by decide +kernel
private theorem c30 : B 9278285 12 = true := by decide +kernel
private theorem c31 : B 9282381 12 = true := by decide +kernel
private theorem c32 : B 9286477 12 = true := by decide +kernel
private theorem c33 : B 9290573 12 = true := by decide +kernel
private theorem c34 : B 9294669 12 = true := by decide +kernel
private theorem c35 : B 9298765 12 = true := by decide +kernel
private theorem c36 : B 9302861 12 = true := by decide +kernel
private theorem c37 : B 9306957 12 = true := by decide +kernel
private theorem c38 : B 9311053 12 = true := by decide +kernel
private theorem c39 : B 9315149 12 = true := by decide +kernel
private theorem c40 : B 9319245 12 = true := by decide +kernel
private theorem c41 : B 9323341 12 = true := by decide +kernel
private theorem c42 : B 9327437 12 = true := by decide +kernel
private theorem c43 : B 9331533 12 = true := by decide +kernel
private theorem c44 : B 9335629 12 = true := by decide +kernel
private theorem c45 : B 9339725 12 = true := by decide +kernel
private theorem c46 : B 9343821 12 = true := by decide +kernel
private theorem c47 : B 9347917 12 = true := by decide +kernel
private theorem c48 : B 9352013 12 = true := by decide +kernel
private theorem c49 : B 9356109 12 = true := by decide +kernel
private theorem c50 : B 9360205 12 = true := by decide +kernel
private theorem c51 : B 9364301 12 = true := by decide +kernel
private theorem c52 : B 9368397 12 = true := by decide +kernel
private theorem c53 : B 9372493 12 = true := by decide +kernel
private theorem c54 : B 9376589 12 = true := by decide +kernel
private theorem c55 : B 9380685 12 = true := by decide +kernel
private theorem c56 : B 9384781 12 = true := by decide +kernel
private theorem c57 : B 9388877 12 = true := by decide +kernel
private theorem c58 : B 9392973 12 = true := by decide +kernel
private theorem c59 : B 9397069 12 = true := by decide +kernel
private theorem c60 : B 9401165 12 = true := by decide +kernel
private theorem c61 : B 9405261 12 = true := by decide +kernel
private theorem c62 : B 9409357 12 = true := by decide +kernel
private theorem c63 : B 9413453 12 = true := by decide +kernel
private theorem c64 : B 9417549 12 = true := by decide +kernel
private theorem c65 : B 9421645 12 = true := by decide +kernel
private theorem c66 : B 9425741 12 = true := by decide +kernel
private theorem c67 : B 9429837 12 = true := by decide +kernel
private theorem c68 : B 9433933 12 = true := by decide +kernel
private theorem c69 : B 9438029 12 = true := by decide +kernel
private theorem c70 : B 9442125 12 = true := by decide +kernel
private theorem c71 : B 9446221 12 = true := by decide +kernel
private theorem c72 : B 9450317 12 = true := by decide +kernel
private theorem c73 : B 9454413 12 = true := by decide +kernel
private theorem c74 : B 9458509 12 = true := by decide +kernel
private theorem c75 : B 9462605 12 = true := by decide +kernel
private theorem c76 : B 9466701 12 = true := by decide +kernel
private theorem c77 : B 9470797 12 = true := by decide +kernel
private theorem c78 : B 9474893 12 = true := by decide +kernel
private theorem c79 : B 9478989 12 = true := by decide +kernel
private theorem c80 : B 9483085 12 = true := by decide +kernel
private theorem c81 : B 9487181 12 = true := by decide +kernel
private theorem c82 : B 9491277 12 = true := by decide +kernel
private theorem c83 : B 9495373 12 = true := by decide +kernel
private theorem c84 : B 9499469 12 = true := by decide +kernel
private theorem c85 : B 9503565 12 = true := by decide +kernel
private theorem c86 : B 9507661 12 = true := by decide +kernel
private theorem c87 : B 9511757 12 = true := by decide +kernel
private theorem c88 : B 9515853 12 = true := by decide +kernel
private theorem c89 : B 9519949 12 = true := by decide +kernel
private theorem c90 : B 9524045 12 = true := by decide +kernel
private theorem c91 : B 9528141 12 = true := by decide +kernel
private theorem c92 : B 9532237 12 = true := by decide +kernel
private theorem c93 : B 9536333 12 = true := by decide +kernel
private theorem c94 : B 9540429 12 = true := by decide +kernel
private theorem c95 : B 9544525 12 = true := by decide +kernel
private theorem c96 : B 9548621 12 = true := by decide +kernel
private theorem c97 : B 9552717 12 = true := by decide +kernel
private theorem c98 : B 9556813 12 = true := by decide +kernel
private theorem c99 : B 9560909 12 = true := by decide +kernel
private theorem c100 : B 9565005 12 = true := by decide +kernel
private theorem c101 : B 9569101 12 = true := by decide +kernel
private theorem c102 : B 9573197 12 = true := by decide +kernel
private theorem c103 : B 9577293 12 = true := by decide +kernel
private theorem c104 : B 9581389 12 = true := by decide +kernel
private theorem c105 : B 9585485 12 = true := by decide +kernel
private theorem c106 : B 9589581 12 = true := by decide +kernel
private theorem c107 : B 9593677 12 = true := by decide +kernel
private theorem c108 : B 9597773 12 = true := by decide +kernel
private theorem c109 : B 9601869 12 = true := by decide +kernel
private theorem c110 : B 9605965 12 = true := by decide +kernel
private theorem c111 : B 9610061 12 = true := by decide +kernel
private theorem c112 : B 9614157 12 = true := by decide +kernel
private theorem c113 : B 9618253 12 = true := by decide +kernel
private theorem c114 : B 9622349 12 = true := by decide +kernel
private theorem c115 : B 9626445 12 = true := by decide +kernel
private theorem c116 : B 9630541 12 = true := by decide +kernel
private theorem c117 : B 9634637 12 = true := by decide +kernel
private theorem c118 : B 9638733 12 = true := by decide +kernel
private theorem c119 : B 9642829 12 = true := by decide +kernel
private theorem c120 : B 9646925 12 = true := by decide +kernel
private theorem c121 : B 9651021 12 = true := by decide +kernel
private theorem c122 : B 9655117 12 = true := by decide +kernel
private theorem c123 : B 9659213 12 = true := by decide +kernel
private theorem c124 : B 9663309 12 = true := by decide +kernel
private theorem c125 : B 9667405 12 = true := by decide +kernel
private theorem c126 : B 9671501 12 = true := by decide +kernel
private theorem c127 : B 9675597 12 = true := by decide +kernel
private theorem c128 : B 9679693 12 = true := by decide +kernel
private theorem c129 : B 9683789 12 = true := by decide +kernel
private theorem c130 : B 9687885 12 = true := by decide +kernel
private theorem c131 : B 9691981 12 = true := by decide +kernel
private theorem c132 : B 9696077 12 = true := by decide +kernel
private theorem c133 : B 9700173 12 = true := by decide +kernel
private theorem c134 : B 9704269 12 = true := by decide +kernel
private theorem c135 : B 9708365 12 = true := by decide +kernel
private theorem c136 : B 9712461 12 = true := by decide +kernel
private theorem c137 : B 9716557 12 = true := by decide +kernel
private theorem c138 : B 9720653 12 = true := by decide +kernel
private theorem c139 : B 9724749 12 = true := by decide +kernel
private theorem c140 : B 9728845 12 = true := by decide +kernel
private theorem c141 : B 9732941 12 = true := by decide +kernel
private theorem c142 : B 9737037 12 = true := by decide +kernel
private theorem c143 : B 9741133 12 = true := by decide +kernel
private theorem c144 : B 9745229 12 = true := by decide +kernel
private theorem c145 : B 9749325 12 = true := by decide +kernel
private theorem c146 : B 9753421 12 = true := by decide +kernel
private theorem c147 : B 9757517 12 = true := by decide +kernel
private theorem c148 : B 9761613 12 = true := by decide +kernel
private theorem c149 : B 9765709 12 = true := by decide +kernel
private theorem c150 : B 9769805 12 = true := by decide +kernel
private theorem c151 : B 9773901 12 = true := by decide +kernel
private theorem c152 : B 9777997 12 = true := by decide +kernel
private theorem c153 : B 9782093 12 = true := by decide +kernel
private theorem c154 : B 9786189 12 = true := by decide +kernel
private theorem c155 : B 9790285 12 = true := by decide +kernel
private theorem c156 : B 9794381 12 = true := by decide +kernel
private theorem c157 : B 9798477 12 = true := by decide +kernel
private theorem c158 : B 9802573 12 = true := by decide +kernel
private theorem c159 : B 9806669 12 = true := by decide +kernel
private theorem c160 : B 9810765 12 = true := by decide +kernel
private theorem c161 : B 9814861 12 = true := by decide +kernel
private theorem c162 : B 9818957 12 = true := by decide +kernel
private theorem c163 : B 9823053 12 = true := by decide +kernel
private theorem c164 : B 9827149 12 = true := by decide +kernel
private theorem c165 : B 9831245 12 = true := by decide +kernel
private theorem c166 : B 9835341 12 = true := by decide +kernel
private theorem c167 : B 9839437 12 = true := by decide +kernel
private theorem c168 : B 9843533 12 = true := by decide +kernel
private theorem c169 : B 9847629 12 = true := by decide +kernel
private theorem c170 : B 9851725 12 = true := by decide +kernel
private theorem c171 : B 9855821 12 = true := by decide +kernel
private theorem c172 : B 9859917 12 = true := by decide +kernel
private theorem c173 : B 9864013 12 = true := by decide +kernel
private theorem c174 : B 9868109 12 = true := by decide +kernel
private theorem c175 : B 9872205 12 = true := by decide +kernel
private theorem c176 : B 9876301 12 = true := by decide +kernel
private theorem c177 : B 9880397 12 = true := by decide +kernel
private theorem c178 : B 9884493 12 = true := by decide +kernel
private theorem c179 : B 9888589 12 = true := by decide +kernel
private theorem c180 : B 9892685 12 = true := by decide +kernel
private theorem c181 : B 9896781 12 = true := by decide +kernel
private theorem c182 : B 9900877 12 = true := by decide +kernel
private theorem c183 : B 9904973 12 = true := by decide +kernel
private theorem c184 : B 9909069 12 = true := by decide +kernel
private theorem c185 : B 9913165 12 = true := by decide +kernel
private theorem c186 : B 9917261 12 = true := by decide +kernel
private theorem c187 : B 9921357 12 = true := by decide +kernel
private theorem c188 : B 9925453 12 = true := by decide +kernel
private theorem c189 : B 9929549 12 = true := by decide +kernel
private theorem c190 : B 9933645 12 = true := by decide +kernel
private theorem c191 : B 9937741 12 = true := by decide +kernel
private theorem c192 : B 9941837 12 = true := by decide +kernel
private theorem c193 : B 9945933 12 = true := by decide +kernel
private theorem c194 : B 9950029 12 = true := by decide +kernel
private theorem c195 : B 9954125 12 = true := by decide +kernel
private theorem c196 : B 9958221 12 = true := by decide +kernel
private theorem c197 : B 9962317 12 = true := by decide +kernel
private theorem c198 : B 9966413 12 = true := by decide +kernel
private theorem c199 : B 9970509 12 = true := by decide +kernel
private theorem c200 : B 9974605 12 = true := by decide +kernel
private theorem c201 : B 9978701 12 = true := by decide +kernel
private theorem c202 : B 9982797 12 = true := by decide +kernel
private theorem c203 : B 9986893 12 = true := by decide +kernel
private theorem c204 : B 9990989 12 = true := by decide +kernel
private theorem c205 : B 9995085 12 = true := by decide +kernel
private theorem c206 : B 9999181 12 = true := by decide +kernel
private theorem c207 : B 10003277 12 = true := by decide +kernel
private theorem c208 : B 10007373 12 = true := by decide +kernel
private theorem c209 : B 10011469 12 = true := by decide +kernel
private theorem c210 : B 10015565 12 = true := by decide +kernel
private theorem c211 : B 10019661 12 = true := by decide +kernel
private theorem c212 : B 10023757 12 = true := by decide +kernel
private theorem c213 : B 10027853 12 = true := by decide +kernel
private theorem c214 : B 10031949 12 = true := by decide +kernel
private theorem c215 : B 10036045 12 = true := by decide +kernel
private theorem c216 : B 10040141 12 = true := by decide +kernel
private theorem c217 : B 10044237 12 = true := by decide +kernel
private theorem c218 : B 10048333 12 = true := by decide +kernel
private theorem c219 : B 10052429 12 = true := by decide +kernel
private theorem c220 : B 10056525 12 = true := by decide +kernel
private theorem c221 : B 10060621 12 = true := by decide +kernel
private theorem c222 : B 10064717 12 = true := by decide +kernel
private theorem c223 : B 10068813 12 = true := by decide +kernel
private theorem c224 : B 10072909 12 = true := by decide +kernel
private theorem c225 : B 10077005 12 = true := by decide +kernel
private theorem c226 : B 10081101 12 = true := by decide +kernel
private theorem c227 : B 10085197 12 = true := by decide +kernel
private theorem c228 : B 10089293 12 = true := by decide +kernel
private theorem c229 : B 10093389 12 = true := by decide +kernel
private theorem c230 : B 10097485 12 = true := by decide +kernel
private theorem c231 : B 10101581 12 = true := by decide +kernel
private theorem c232 : B 10105677 12 = true := by decide +kernel
private theorem c233 : B 10109773 12 = true := by decide +kernel
private theorem c234 : B 10113869 12 = true := by decide +kernel
private theorem c235 : B 10117965 12 = true := by decide +kernel
private theorem c236 : B 10122061 12 = true := by decide +kernel
private theorem c237 : B 10126157 12 = true := by decide +kernel
private theorem c238 : B 10130253 12 = true := by decide +kernel
private theorem c239 : B 10134349 12 = true := by decide +kernel
private theorem c240 : B 10138445 12 = true := by decide +kernel
private theorem c241 : B 10142541 12 = true := by decide +kernel
private theorem c242 : B 10146637 12 = true := by decide +kernel
private theorem c243 : B 10150733 12 = true := by decide +kernel
private theorem c244 : B 10154829 12 = true := by decide +kernel
private theorem c245 : B 10158925 12 = true := by decide +kernel
private theorem c246 : B 10163021 12 = true := by decide +kernel
private theorem c247 : B 10167117 12 = true := by decide +kernel
private theorem c248 : B 10171213 12 = true := by decide +kernel
private theorem c249 : B 10175309 12 = true := by decide +kernel
private theorem c250 : B 10179405 12 = true := by decide +kernel
private theorem c251 : B 10183501 12 = true := by decide +kernel
private theorem c252 : B 10187597 12 = true := by decide +kernel
private theorem c253 : B 10191693 12 = true := by decide +kernel
private theorem c254 : B 10195789 12 = true := by decide +kernel
private theorem c255 : B 10199885 12 = true := by decide +kernel
private theorem c256 : B 10203981 12 = true := by decide +kernel
private theorem c257 : B 10208077 12 = true := by decide +kernel
private theorem c258 : B 10212173 12 = true := by decide +kernel
private theorem c259 : B 10216269 12 = true := by decide +kernel
private theorem c260 : B 10220365 12 = true := by decide +kernel
private theorem c261 : B 10224461 12 = true := by decide +kernel
private theorem c262 : B 10228557 12 = true := by decide +kernel
private theorem c263 : B 10232653 12 = true := by decide +kernel
private theorem c264 : B 10236749 12 = true := by decide +kernel
private theorem c265 : B 10240845 12 = true := by decide +kernel
private theorem c266 : B 10244941 12 = true := by decide +kernel
private theorem c267 : B 10249037 12 = true := by decide +kernel
private theorem c268 : B 10253133 12 = true := by decide +kernel
private theorem c269 : B 10257229 12 = true := by decide +kernel
private theorem c270 : B 10261325 12 = true := by decide +kernel
private theorem c271 : B 10265421 12 = true := by decide +kernel
private theorem c272 : B 10269517 12 = true := by decide +kernel
private theorem c273 : B 10273613 12 = true := by decide +kernel
private theorem c274 : B 10277709 12 = true := by decide +kernel
private theorem c275 : B 10281805 12 = true := by decide +kernel
private theorem c276 : B 10285901 12 = true := by decide +kernel
private theorem c277 : B 10289997 12 = true := by decide +kernel
private theorem c278 : B 10294093 12 = true := by decide +kernel
private theorem c279 : B 10298189 12 = true := by decide +kernel
private theorem c280 : B 10302285 12 = true := by decide +kernel
private theorem c281 : B 10306381 12 = true := by decide +kernel
private theorem c282 : B 10310477 12 = true := by decide +kernel
private theorem c283 : B 10314573 12 = true := by decide +kernel
private theorem c284 : B 10318669 12 = true := by decide +kernel
private theorem c285 : B 10322765 12 = true := by decide +kernel
private theorem c286 : B 10326861 12 = true := by decide +kernel
private theorem c287 : B 10330957 12 = true := by decide +kernel
private theorem c288 : B 10335053 12 = true := by decide +kernel
private theorem c289 : B 10339149 12 = true := by decide +kernel
private theorem c290 : B 10343245 12 = true := by decide +kernel
private theorem c291 : B 10347341 12 = true := by decide +kernel
private theorem c292 : B 10351437 12 = true := by decide +kernel
private theorem c293 : B 10355533 12 = true := by decide +kernel
private theorem c294 : B 10359629 12 = true := by decide +kernel
private theorem c295 : B 10363725 12 = true := by decide +kernel
private theorem c296 : B 10367821 12 = true := by decide +kernel
private theorem c297 : B 10371917 12 = true := by decide +kernel
private theorem c298 : B 10376013 12 = true := by decide +kernel
private theorem c299 : B 10380109 12 = true := by decide +kernel
private theorem c300 : B 10384205 12 = true := by decide +kernel
private theorem c301 : B 10388301 12 = true := by decide +kernel
private theorem c302 : B 10392397 12 = true := by decide +kernel
private theorem c303 : B 10396493 12 = true := by decide +kernel
private theorem c304 : B 10400589 12 = true := by decide +kernel
private theorem c305 : B 10404685 12 = true := by decide +kernel
private theorem c306 : B 10408781 12 = true := by decide +kernel
private theorem c307 : B 10412877 12 = true := by decide +kernel
private theorem c308 : B 10416973 12 = true := by decide +kernel
private theorem c309 : B 10421069 12 = true := by decide +kernel
private theorem c310 : B 10425165 12 = true := by decide +kernel
private theorem c311 : B 10429261 12 = true := by decide +kernel
private theorem c312 : B 10433357 12 = true := by decide +kernel
private theorem c313 : B 10437453 12 = true := by decide +kernel
private theorem c314 : B 10441549 12 = true := by decide +kernel
private theorem c315 : B 10445645 12 = true := by decide +kernel
private theorem c316 : B 10449741 12 = true := by decide +kernel
private theorem c317 : B 10453837 12 = true := by decide +kernel
private theorem c318 : B 10457933 12 = true := by decide +kernel
private theorem c319 : B 10462029 12 = true := by decide +kernel
private theorem c320 : B 10466125 12 = true := by decide +kernel
private theorem c321 : B 10470221 12 = true := by decide +kernel
private theorem c322 : B 10474317 12 = true := by decide +kernel
private theorem c323 : B 10478413 12 = true := by decide +kernel
private theorem c324 : B 10482509 12 = true := by decide +kernel
private theorem c325 : B 10486605 12 = true := by decide +kernel
private theorem c326 : B 10490701 12 = true := by decide +kernel
private theorem c327 : B 10494797 12 = true := by decide +kernel
private theorem c328 : B 10498893 12 = true := by decide +kernel
private theorem c329 : B 10502989 12 = true := by decide +kernel
private theorem c330 : B 10507085 12 = true := by decide +kernel
private theorem c331 : B 10511181 12 = true := by decide +kernel
private theorem c332 : B 10515277 12 = true := by decide +kernel
private theorem c333 : B 10519373 12 = true := by decide +kernel
private theorem c334 : B 10523469 12 = true := by decide +kernel
private theorem c335 : B 10527565 12 = true := by decide +kernel
private theorem c336 : B 10531661 12 = true := by decide +kernel
private theorem c337 : B 10535757 12 = true := by decide +kernel
private theorem c338 : B 10539853 12 = true := by decide +kernel
private theorem c339 : B 10543949 12 = true := by decide +kernel
private theorem c340 : B 10548045 12 = true := by decide +kernel
private theorem c341 : B 10552141 12 = true := by decide +kernel
private theorem c342 : B 10556237 12 = true := by decide +kernel
private theorem c343 : B 10560333 12 = true := by decide +kernel
private theorem c344 : B 10564429 12 = true := by decide +kernel
private theorem c345 : B 10568525 12 = true := by decide +kernel
private theorem c346 : B 10572621 12 = true := by decide +kernel
private theorem c347 : B 10576717 12 = true := by decide +kernel
private theorem c348 : B 10580813 12 = true := by decide +kernel
private theorem c349 : B 10584909 12 = true := by decide +kernel
private theorem c350 : B 10589005 12 = true := by decide +kernel
private theorem c351 : B 10593101 12 = true := by decide +kernel
private theorem c352 : B 10597197 12 = true := by decide +kernel
private theorem c353 : B 10601293 12 = true := by decide +kernel
private theorem c354 : B 10605389 12 = true := by decide +kernel
private theorem c355 : B 10609485 12 = true := by decide +kernel
private theorem c356 : B 10613581 12 = true := by decide +kernel
private theorem c357 : B 10617677 12 = true := by decide +kernel
private theorem c358 : B 10621773 12 = true := by decide +kernel
private theorem c359 : B 10625869 12 = true := by decide +kernel
private theorem c360 : B 10629965 12 = true := by decide +kernel
private theorem c361 : B 10634061 12 = true := by decide +kernel
private theorem c362 : B 10638157 12 = true := by decide +kernel
private theorem c363 : B 10642253 12 = true := by decide +kernel
private theorem c364 : B 10646349 12 = true := by decide +kernel
private theorem c365 : B 10650445 12 = true := by decide +kernel
private theorem c366 : B 10654541 12 = true := by decide +kernel
private theorem c367 : B 10658637 12 = true := by decide +kernel
private theorem c368 : B 10662733 12 = true := by decide +kernel
private theorem c369 : B 10666829 12 = true := by decide +kernel
private theorem c370 : B 10670925 12 = true := by decide +kernel
private theorem c371 : B 10675021 12 = true := by decide +kernel
private theorem c372 : B 10679117 12 = true := by decide +kernel
private theorem c373 : B 10683213 12 = true := by decide +kernel
private theorem c374 : B 10687309 12 = true := by decide +kernel
private theorem c375 : B 10691405 12 = true := by decide +kernel
private theorem c376 : B 10695501 12 = true := by decide +kernel
private theorem c377 : B 10699597 12 = true := by decide +kernel
private theorem c378 : B 10703693 12 = true := by decide +kernel
private theorem c379 : B 10707789 12 = true := by decide +kernel
private theorem c380 : B 10711885 12 = true := by decide +kernel
private theorem c381 : B 10715981 12 = true := by decide +kernel
private theorem c382 : B 10720077 12 = true := by decide +kernel
private theorem c383 : B 10724173 12 = true := by decide +kernel
private theorem c384 : B 10728269 12 = true := by decide +kernel
private theorem c385 : B 10732365 12 = true := by decide +kernel
private theorem c386 : B 10736461 12 = true := by decide +kernel
private theorem c387 : B 10740557 12 = true := by decide +kernel
private theorem c388 : B 10744653 12 = true := by decide +kernel
private theorem c389 : B 10748749 12 = true := by decide +kernel
private theorem c390 : B 10752845 12 = true := by decide +kernel
private theorem c391 : B 10756941 12 = true := by decide +kernel
private theorem c392 : B 10761037 12 = true := by decide +kernel
private theorem c393 : B 10765133 12 = true := by decide +kernel
private theorem c394 : B 10769229 12 = true := by decide +kernel
private theorem c395 : B 10773325 12 = true := by decide +kernel
private theorem c396 : B 10777421 12 = true := by decide +kernel
private theorem c397 : B 10781517 12 = true := by decide +kernel
private theorem c398 : B 10785613 12 = true := by decide +kernel
private theorem c399 : B 10789709 12 = true := by decide +kernel
private theorem c400 : B 10793805 12 = true := by decide +kernel
private theorem c401 : B 10797901 12 = true := by decide +kernel
private theorem c402 : B 10801997 12 = true := by decide +kernel
private theorem c403 : B 10806093 12 = true := by decide +kernel
private theorem c404 : B 10810189 12 = true := by decide +kernel
private theorem c405 : B 10814285 12 = true := by decide +kernel
private theorem c406 : B 10818381 12 = true := by decide +kernel
private theorem c407 : B 10822477 12 = true := by decide +kernel
private theorem c408 : B 10826573 12 = true := by decide +kernel
private theorem c409 : B 10830669 12 = true := by decide +kernel
private theorem c410 : B 10834765 12 = true := by decide +kernel
private theorem c411 : B 10838861 12 = true := by decide +kernel
private theorem c412 : B 10842957 12 = true := by decide +kernel
private theorem c413 : B 10847053 12 = true := by decide +kernel
private theorem c414 : B 10851149 12 = true := by decide +kernel
private theorem c415 : B 10855245 12 = true := by decide +kernel
private theorem c416 : B 10859341 12 = true := by decide +kernel
private theorem c417 : B 10863437 12 = true := by decide +kernel
private theorem c418 : B 10867533 12 = true := by decide +kernel
private theorem c419 : B 10871629 12 = true := by decide +kernel
private theorem c420 : B 10875725 12 = true := by decide +kernel
private theorem c421 : B 10879821 12 = true := by decide +kernel
private theorem c422 : B 10883917 12 = true := by decide +kernel
private theorem c423 : B 10888013 12 = true := by decide +kernel
private theorem c424 : B 10892109 12 = true := by decide +kernel
private theorem c425 : B 10896205 12 = true := by decide +kernel
private theorem c426 : B 10900301 12 = true := by decide +kernel
private theorem c427 : B 10904397 12 = true := by decide +kernel
private theorem c428 : B 10908493 12 = true := by decide +kernel
private theorem c429 : B 10912589 12 = true := by decide +kernel
private theorem c430 : B 10916685 12 = true := by decide +kernel
private theorem c431 : B 10920781 12 = true := by decide +kernel
private theorem c432 : B 10924877 12 = true := by decide +kernel
private theorem c433 : B 10928973 12 = true := by decide +kernel
private theorem c434 : B 10933069 12 = true := by decide +kernel
private theorem c435 : B 10937165 12 = true := by decide +kernel
private theorem c436 : B 10941261 12 = true := by decide +kernel
private theorem c437 : B 10945357 12 = true := by decide +kernel
private theorem c438 : B 10949453 12 = true := by decide +kernel
private theorem c439 : B 10953549 12 = true := by decide +kernel
private theorem c440 : B 10957645 12 = true := by decide +kernel
private theorem c441 : B 10961741 12 = true := by decide +kernel
private theorem c442 : B 10965837 12 = true := by decide +kernel
private theorem c443 : B 10969933 12 = true := by decide +kernel
private theorem c444 : B 10974029 12 = true := by decide +kernel
private theorem c445 : B 10978125 12 = true := by decide +kernel
private theorem c446 : B 10982221 12 = true := by decide +kernel
private theorem c447 : B 10986317 12 = true := by decide +kernel
private theorem c448 : B 10990413 12 = true := by decide +kernel
private theorem c449 : B 10994509 12 = true := by decide +kernel
private theorem c450 : B 10998605 12 = true := by decide +kernel
private theorem c451 : B 11002701 12 = true := by decide +kernel
private theorem c452 : B 11006797 12 = true := by decide +kernel
private theorem c453 : B 11010893 12 = true := by decide +kernel
private theorem c454 : B 11014989 12 = true := by decide +kernel
private theorem c455 : B 11019085 12 = true := by decide +kernel
private theorem c456 : B 11023181 12 = true := by decide +kernel
private theorem c457 : B 11027277 12 = true := by decide +kernel
private theorem c458 : B 11031373 12 = true := by decide +kernel
private theorem c459 : B 11035469 12 = true := by decide +kernel
private theorem c460 : B 11039565 12 = true := by decide +kernel
private theorem c461 : B 11043661 12 = true := by decide +kernel
private theorem c462 : B 11047757 12 = true := by decide +kernel
private theorem c463 : B 11051853 12 = true := by decide +kernel
private theorem c464 : B 11055949 12 = true := by decide +kernel
private theorem c465 : B 11060045 12 = true := by decide +kernel
private theorem c466 : B 11064141 12 = true := by decide +kernel
private theorem c467 : B 11068237 12 = true := by decide +kernel
private theorem c468 : B 11072333 12 = true := by decide +kernel
private theorem c469 : B 11076429 12 = true := by decide +kernel
private theorem c470 : B 11080525 12 = true := by decide +kernel
private theorem c471 : B 11084621 12 = true := by decide +kernel
private theorem c472 : B 11088717 12 = true := by decide +kernel
private theorem c473 : B 11092813 12 = true := by decide +kernel
private theorem c474 : B 11096909 12 = true := by decide +kernel
private theorem c475 : B 11101005 12 = true := by decide +kernel
private theorem c476 : B 11105101 12 = true := by decide +kernel
private theorem c477 : B 11109197 12 = true := by decide +kernel
private theorem c478 : B 11113293 12 = true := by decide +kernel
private theorem c479 : B 11117389 12 = true := by decide +kernel
private theorem c480 : B 11121485 12 = true := by decide +kernel
private theorem c481 : B 11125581 12 = true := by decide +kernel
private theorem c482 : B 11129677 12 = true := by decide +kernel
private theorem c483 : B 11133773 12 = true := by decide +kernel
private theorem c484 : B 11137869 12 = true := by decide +kernel
private theorem c485 : B 11141965 12 = true := by decide +kernel
private theorem c486 : B 11146061 12 = true := by decide +kernel
private theorem c487 : B 11150157 12 = true := by decide +kernel
private theorem c488 : B 11154253 12 = true := by decide +kernel
private theorem c489 : B 11158349 12 = true := by decide +kernel
private theorem c490 : B 11162445 12 = true := by decide +kernel
private theorem c491 : B 11166541 12 = true := by decide +kernel
private theorem c492 : B 11170637 12 = true := by decide +kernel
private theorem c493 : B 11174733 12 = true := by decide +kernel
private theorem c494 : B 11178829 12 = true := by decide +kernel
private theorem c495 : B 11182925 12 = true := by decide +kernel
private theorem c496 : B 11187021 12 = true := by decide +kernel
private theorem c497 : B 11191117 12 = true := by decide +kernel
private theorem c498 : B 11195213 12 = true := by decide +kernel
private theorem c499 : B 11199309 12 = true := by decide +kernel
private theorem c500 : B 11203405 12 = true := by decide +kernel
private theorem c501 : B 11207501 12 = true := by decide +kernel
private theorem c502 : B 11211597 12 = true := by decide +kernel
private theorem c503 : B 11215693 12 = true := by decide +kernel
private theorem c504 : B 11219789 12 = true := by decide +kernel
private theorem c505 : B 11223885 12 = true := by decide +kernel
private theorem c506 : B 11227981 12 = true := by decide +kernel
private theorem c507 : B 11232077 12 = true := by decide +kernel
private theorem c508 : B 11236173 12 = true := by decide +kernel
private theorem c509 : B 11240269 12 = true := by decide +kernel
private theorem c510 : B 11244365 12 = true := by decide +kernel
private theorem c511 : B 11248461 12 = true := by decide +kernel
private theorem c512 : B 11252557 12 = true := by decide +kernel
private theorem c513 : B 11256653 12 = true := by decide +kernel
private theorem c514 : B 11260749 12 = true := by decide +kernel
private theorem c515 : B 11264845 12 = true := by decide +kernel
private theorem c516 : B 11268941 12 = true := by decide +kernel
private theorem c517 : B 11273037 12 = true := by decide +kernel
private theorem c518 : B 11277133 12 = true := by decide +kernel
private theorem c519 : B 11281229 12 = true := by decide +kernel
private theorem c520 : B 11285325 12 = true := by decide +kernel
private theorem c521 : B 11289421 12 = true := by decide +kernel
private theorem c522 : B 11293517 12 = true := by decide +kernel
private theorem c523 : B 11297613 12 = true := by decide +kernel
private theorem c524 : B 11301709 12 = true := by decide +kernel
private theorem c525 : B 11305805 12 = true := by decide +kernel
private theorem c526 : B 11309901 12 = true := by decide +kernel
private theorem c527 : B 11313997 12 = true := by decide +kernel
private theorem c528 : B 11318093 12 = true := by decide +kernel
private theorem c529 : B 11322189 12 = true := by decide +kernel
private theorem c530 : B 11326285 12 = true := by decide +kernel
private theorem c531 : B 11330381 12 = true := by decide +kernel
private theorem c532 : B 11334477 12 = true := by decide +kernel
private theorem c533 : B 11338573 12 = true := by decide +kernel
private theorem c534 : B 11342669 12 = true := by decide +kernel
private theorem c535 : B 11346765 12 = true := by decide +kernel
private theorem c536 : B 11350861 12 = true := by decide +kernel
private theorem c537 : B 11354957 12 = true := by decide +kernel
private theorem c538 : B 11359053 12 = true := by decide +kernel
private theorem c539 : B 11363149 12 = true := by decide +kernel
private theorem c540 : B 11367245 12 = true := by decide +kernel
private theorem c541 : B 11371341 12 = true := by decide +kernel
private theorem c542 : B 11375437 12 = true := by decide +kernel
private theorem c543 : B 11379533 12 = true := by decide +kernel
private theorem c544 : B 11383629 12 = true := by decide +kernel
private theorem c545 : B 11387725 12 = true := by decide +kernel
private theorem c546 : B 11391821 12 = true := by decide +kernel
private theorem c547 : B 11395917 12 = true := by decide +kernel
private theorem c548 : B 11400013 12 = true := by decide +kernel
private theorem c549 : B 11404109 12 = true := by decide +kernel
private theorem c550 : B 11408205 12 = true := by decide +kernel
private theorem c551 : B 11412301 12 = true := by decide +kernel
private theorem c552 : B 11416397 12 = true := by decide +kernel
private theorem c553 : B 11420493 12 = true := by decide +kernel
private theorem c554 : B 11424589 12 = true := by decide +kernel
private theorem c555 : B 11428685 12 = true := by decide +kernel
private theorem c556 : B 11432781 12 = true := by decide +kernel
private theorem c557 : B 11436877 12 = true := by decide +kernel
private theorem c558 : B 11440973 12 = true := by decide +kernel
private theorem c559 : B 11445069 12 = true := by decide +kernel
private theorem c560 : B 11449165 12 = true := by decide +kernel
private theorem c561 : B 11453261 12 = true := by decide +kernel
private theorem c562 : B 11457357 12 = true := by decide +kernel
private theorem c563 : B 11461453 12 = true := by decide +kernel
private theorem c564 : B 11465549 12 = true := by decide +kernel
private theorem c565 : B 11469645 12 = true := by decide +kernel
private theorem c566 : B 11473741 12 = true := by decide +kernel
private theorem c567 : B 11477837 12 = true := by decide +kernel
private theorem c568 : B 11481933 12 = true := by decide +kernel
private theorem c569 : B 11486029 12 = true := by decide +kernel
private theorem c570 : B 11490125 12 = true := by decide +kernel
private theorem c571 : B 11494221 12 = true := by decide +kernel
private theorem c572 : B 11498317 12 = true := by decide +kernel
private theorem c573 : B 11502413 12 = true := by decide +kernel
private theorem c574 : B 11506509 12 = true := by decide +kernel
private theorem c575 : B 11510605 12 = true := by decide +kernel
private theorem c576 : B 11514701 12 = true := by decide +kernel
private theorem c577 : B 11518797 12 = true := by decide +kernel
private theorem c578 : B 11522893 12 = true := by decide +kernel
private theorem c579 : B 11526989 12 = true := by decide +kernel
private theorem c580 : B 11531085 12 = true := by decide +kernel
private theorem c581 : B 11535181 12 = true := by decide +kernel
private theorem c582 : B 11539277 12 = true := by decide +kernel
private theorem c583 : B 11543373 12 = true := by decide +kernel
private theorem c584 : B 11547469 12 = true := by decide +kernel
private theorem c585 : B 11551565 12 = true := by decide +kernel
private theorem c586 : B 11555661 12 = true := by decide +kernel
private theorem c587 : B 11559757 12 = true := by decide +kernel
private theorem c588 : B 11563853 12 = true := by decide +kernel
private theorem c589 : B 11567949 12 = true := by decide +kernel
private theorem c590 : B 11572045 12 = true := by decide +kernel
private theorem c591 : B 11576141 12 = true := by decide +kernel
private theorem c592 : B 11580237 12 = true := by decide +kernel
private theorem c593 : B 11584333 12 = true := by decide +kernel
private theorem c594 : B 11588429 12 = true := by decide +kernel
private theorem c595 : B 11592525 12 = true := by decide +kernel
private theorem c596 : B 11596621 12 = true := by decide +kernel
private theorem c597 : B 11600717 12 = true := by decide +kernel
private theorem c598 : B 11604813 12 = true := by decide +kernel
private theorem c599 : B 11608909 12 = true := by decide +kernel
private theorem c600 : B 11613005 12 = true := by decide +kernel
private theorem c601 : B 11617101 12 = true := by decide +kernel
private theorem c602 : B 11621197 12 = true := by decide +kernel
private theorem c603 : B 11625293 12 = true := by decide +kernel
private theorem c604 : B 11629389 12 = true := by decide +kernel
private theorem c605 : B 11633485 12 = true := by decide +kernel
private theorem c606 : B 11637581 12 = true := by decide +kernel
private theorem c607 : B 11641677 12 = true := by decide +kernel
private theorem c608 : B 11645773 12 = true := by decide +kernel
private theorem c609 : B 11649869 12 = true := by decide +kernel
private theorem c610 : B 11653965 12 = true := by decide +kernel
private theorem c611 : B 11658061 12 = true := by decide +kernel
private theorem c612 : B 11662157 12 = true := by decide +kernel
private theorem c613 : B 11666253 12 = true := by decide +kernel
private theorem c614 : B 11670349 12 = true := by decide +kernel
private theorem c615 : B 11674445 12 = true := by decide +kernel
private theorem c616 : B 11678541 12 = true := by decide +kernel
private theorem c617 : B 11682637 12 = true := by decide +kernel
private theorem c618 : B 11686733 12 = true := by decide +kernel
private theorem c619 : B 11690829 12 = true := by decide +kernel
private theorem c620 : B 11694925 12 = true := by decide +kernel
private theorem c621 : B 11699021 12 = true := by decide +kernel
private theorem c622 : B 11703117 12 = true := by decide +kernel
private theorem c623 : B 11707213 12 = true := by decide +kernel
private theorem c624 : B 11711309 12 = true := by decide +kernel
private theorem c625 : B 11715405 12 = true := by decide +kernel
private theorem c626 : B 11719501 12 = true := by decide +kernel
private theorem c627 : B 11723597 12 = true := by decide +kernel
private theorem c628 : B 11727693 12 = true := by decide +kernel
private theorem c629 : B 11731789 12 = true := by decide +kernel
private theorem c630 : B 11735885 12 = true := by decide +kernel
private theorem c631 : B 11739981 12 = true := by decide +kernel
private theorem c632 : B 11744077 12 = true := by decide +kernel
private theorem c633 : B 11748173 12 = true := by decide +kernel
private theorem c634 : B 11752269 12 = true := by decide +kernel
private theorem c635 : B 11756365 12 = true := by decide +kernel
private theorem c636 : B 11760461 12 = true := by decide +kernel
private theorem c637 : B 11764557 12 = true := by decide +kernel
private theorem c638 : B 11768653 12 = true := by decide +kernel
private theorem c639 : B 11772749 12 = true := by decide +kernel
private theorem c640 : B 11776845 12 = true := by decide +kernel
private theorem c641 : B 11780941 12 = true := by decide +kernel
private theorem c642 : B 11785037 12 = true := by decide +kernel
private theorem c643 : B 11789133 12 = true := by decide +kernel
private theorem c644 : B 11793229 12 = true := by decide +kernel
private theorem c645 : B 11797325 12 = true := by decide +kernel
private theorem c646 : B 11801421 12 = true := by decide +kernel
private theorem c647 : B 11805517 12 = true := by decide +kernel
private theorem c648 : B 11809613 12 = true := by decide +kernel
private theorem c649 : B 11813709 12 = true := by decide +kernel
private theorem c650 : B 11817805 12 = true := by decide +kernel
private theorem c651 : B 11821901 12 = true := by decide +kernel
private theorem c652 : B 11825997 12 = true := by decide +kernel
private theorem c653 : B 11830093 12 = true := by decide +kernel
private theorem c654 : B 11834189 12 = true := by decide +kernel
private theorem c655 : B 11838285 12 = true := by decide +kernel
private theorem c656 : B 11842381 12 = true := by decide +kernel
private theorem c657 : B 11846477 12 = true := by decide +kernel
private theorem c658 : B 11850573 12 = true := by decide +kernel
private theorem c659 : B 11854669 12 = true := by decide +kernel
private theorem c660 : B 11858765 12 = true := by decide +kernel
private theorem c661 : B 11862861 12 = true := by decide +kernel
private theorem c662 : B 11866957 12 = true := by decide +kernel
private theorem c663 : B 11871053 12 = true := by decide +kernel
private theorem c664 : B 11875149 12 = true := by decide +kernel
private theorem c665 : B 11879245 12 = true := by decide +kernel
private theorem c666 : B 11883341 12 = true := by decide +kernel
private theorem c667 : B 11887437 12 = true := by decide +kernel
private theorem c668 : B 11891533 12 = true := by decide +kernel
private theorem c669 : B 11895629 12 = true := by decide +kernel
private theorem c670 : B 11899725 12 = true := by decide +kernel
private theorem c671 : B 11903821 12 = true := by decide +kernel
private theorem c672 : B 11907917 12 = true := by decide +kernel
private theorem c673 : B 11912013 12 = true := by decide +kernel
private theorem c674 : B 11916109 12 = true := by decide +kernel
private theorem c675 : B 11920205 12 = true := by decide +kernel
private theorem c676 : B 11924301 12 = true := by decide +kernel
private theorem c677 : B 11928397 12 = true := by decide +kernel
private theorem c678 : B 11932493 12 = true := by decide +kernel
private theorem c679 : B 11936589 12 = true := by decide +kernel
private theorem c680 : B 11940685 12 = true := by decide +kernel
private theorem c681 : B 11944781 12 = true := by decide +kernel
private theorem c682 : B 11948877 12 = true := by decide +kernel
private theorem c683 : B 11952973 12 = true := by decide +kernel
private theorem c684 : B 11957069 12 = true := by decide +kernel
private theorem c685 : B 11961165 12 = true := by decide +kernel
private theorem c686 : B 11965261 12 = true := by decide +kernel
private theorem c687 : B 11969357 12 = true := by decide +kernel
private theorem c688 : B 11973453 12 = true := by decide +kernel
private theorem c689 : B 11977549 12 = true := by decide +kernel
private theorem c690 : B 11981645 12 = true := by decide +kernel
private theorem c691 : B 11985741 12 = true := by decide +kernel
private theorem c692 : B 11989837 12 = true := by decide +kernel
private theorem c693 : B 11993933 12 = true := by decide +kernel
private theorem c694 : B 11998029 12 = true := by decide +kernel
private theorem c695 : B 12002125 12 = true := by decide +kernel
private theorem c696 : B 12006221 12 = true := by decide +kernel
private theorem c697 : B 12010317 12 = true := by decide +kernel
private theorem c698 : B 12014413 12 = true := by decide +kernel
private theorem c699 : B 12018509 12 = true := by decide +kernel
private theorem c700 : B 12022605 12 = true := by decide +kernel
private theorem c701 : B 12026701 12 = true := by decide +kernel
private theorem c702 : B 12030797 12 = true := by decide +kernel
private theorem c703 : B 12034893 12 = true := by decide +kernel
private theorem c704 : B 12038989 12 = true := by decide +kernel
private theorem c705 : B 12043085 12 = true := by decide +kernel
private theorem c706 : B 12047181 12 = true := by decide +kernel
private theorem c707 : B 12051277 12 = true := by decide +kernel
private theorem c708 : B 12055373 12 = true := by decide +kernel
private theorem c709 : B 12059469 12 = true := by decide +kernel
private theorem c710 : B 12063565 12 = true := by decide +kernel
private theorem c711 : B 12067661 12 = true := by decide +kernel
private theorem c712 : B 12071757 12 = true := by decide +kernel
private theorem c713 : B 12075853 12 = true := by decide +kernel
private theorem c714 : B 12079949 12 = true := by decide +kernel
private theorem c715 : B 12084045 12 = true := by decide +kernel
private theorem c716 : B 12088141 12 = true := by decide +kernel
private theorem c717 : B 12092237 12 = true := by decide +kernel
private theorem c718 : B 12096333 12 = true := by decide +kernel
private theorem c719 : B 12100429 12 = true := by decide +kernel
private theorem c720 : B 12104525 12 = true := by decide +kernel
private theorem c721 : B 12108621 12 = true := by decide +kernel
private theorem c722 : B 12112717 12 = true := by decide +kernel
private theorem c723 : B 12116813 12 = true := by decide +kernel
private theorem c724 : B 12120909 12 = true := by decide +kernel
private theorem c725 : B 12125005 12 = true := by decide +kernel
private theorem c726 : B 12129101 12 = true := by decide +kernel
private theorem c727 : B 12133197 12 = true := by decide +kernel
private theorem c728 : B 12137293 12 = true := by decide +kernel
private theorem c729 : B 12141389 12 = true := by decide +kernel
private theorem c730 : B 12145485 12 = true := by decide +kernel
private theorem c731 : B 12149581 12 = true := by decide +kernel
private theorem c732 : B 12153677 12 = true := by decide +kernel
private theorem c733 : B 12157773 12 = true := by decide +kernel
private theorem c734 : B 12161869 12 = true := by decide +kernel
private theorem c735 : B 12165965 12 = true := by decide +kernel
private theorem c736 : B 12170061 12 = true := by decide +kernel
private theorem c737 : B 12174157 12 = true := by decide +kernel
private theorem c738 : B 12178253 12 = true := by decide +kernel
private theorem c739 : B 12182349 12 = true := by decide +kernel
private theorem c740 : B 12186445 12 = true := by decide +kernel
private theorem c741 : B 12190541 12 = true := by decide +kernel
private theorem c742 : B 12194637 12 = true := by decide +kernel
private theorem c743 : B 12198733 12 = true := by decide +kernel
private theorem c744 : B 12202829 12 = true := by decide +kernel
private theorem c745 : B 12206925 12 = true := by decide +kernel
private theorem c746 : B 12211021 12 = true := by decide +kernel
private theorem c747 : B 12215117 12 = true := by decide +kernel
private theorem c748 : B 12219213 12 = true := by decide +kernel
private theorem c749 : B 12223309 12 = true := by decide +kernel
private theorem c750 : B 12227405 12 = true := by decide +kernel
private theorem c751 : B 12231501 12 = true := by decide +kernel
private theorem c752 : B 12235597 12 = true := by decide +kernel
private theorem c753 : B 12239693 12 = true := by decide +kernel
private theorem c754 : B 12243789 12 = true := by decide +kernel
private theorem c755 : B 12247885 12 = true := by decide +kernel
private theorem c756 : B 12251981 12 = true := by decide +kernel
private theorem c757 : B 12256077 12 = true := by decide +kernel
private theorem c758 : B 12260173 12 = true := by decide +kernel
private theorem c759 : B 12264269 12 = true := by decide +kernel
private theorem c760 : B 12268365 12 = true := by decide +kernel
private theorem c761 : B 12272461 12 = true := by decide +kernel
private theorem c762 : B 12276557 12 = true := by decide +kernel
private theorem c763 : B 12280653 12 = true := by decide +kernel
private theorem c764 : B 12284749 12 = true := by decide +kernel
private theorem c765 : B 12288845 12 = true := by decide +kernel
private theorem c766 : B 12292941 12 = true := by decide +kernel
private theorem c767 : B 12297037 12 = true := by decide +kernel
private theorem c768 : B 12301133 12 = true := by decide +kernel
private theorem c769 : B 12305229 12 = true := by decide +kernel
private theorem c770 : B 12309325 12 = true := by decide +kernel
private theorem c771 : B 12313421 12 = true := by decide +kernel
private theorem c772 : B 12317517 12 = true := by decide +kernel
private theorem c773 : B 12321613 12 = true := by decide +kernel
private theorem c774 : B 12325709 12 = true := by decide +kernel
private theorem c775 : B 12329805 12 = true := by decide +kernel
private theorem c776 : B 12333901 12 = true := by decide +kernel
private theorem c777 : B 12337997 12 = true := by decide +kernel
private theorem c778 : B 12342093 12 = true := by decide +kernel
private theorem c779 : B 12346189 12 = true := by decide +kernel
private theorem c780 : B 12350285 12 = true := by decide +kernel
private theorem c781 : B 12354381 12 = true := by decide +kernel
private theorem c782 : B 12358477 12 = true := by decide +kernel
private theorem c783 : B 12362573 12 = true := by decide +kernel
private theorem c784 : B 12366669 12 = true := by decide +kernel
private theorem c785 : B 12370765 12 = true := by decide +kernel
private theorem c786 : B 12374861 12 = true := by decide +kernel
private theorem c787 : B 12378957 12 = true := by decide +kernel
private theorem c788 : B 12383053 12 = true := by decide +kernel
private theorem c789 : B 12387149 12 = true := by decide +kernel
private theorem c790 : B 12391245 12 = true := by decide +kernel
private theorem c791 : B 12395341 12 = true := by decide +kernel
private theorem c792 : B 12399437 12 = true := by decide +kernel
private theorem c793 : B 12403533 12 = true := by decide +kernel
private theorem c794 : B 12407629 12 = true := by decide +kernel
private theorem c795 : B 12411725 12 = true := by decide +kernel
private theorem c796 : B 12415821 12 = true := by decide +kernel
private theorem c797 : B 12419917 12 = true := by decide +kernel
private theorem c798 : B 12424013 12 = true := by decide +kernel
private theorem c799 : B 12428109 12 = true := by decide +kernel
private theorem c800 : B 12432205 12 = true := by decide +kernel
private theorem c801 : B 12436301 12 = true := by decide +kernel
private theorem c802 : B 12440397 12 = true := by decide +kernel
private theorem c803 : B 12444493 12 = true := by decide +kernel
private theorem c804 : B 12448589 12 = true := by decide +kernel
private theorem c805 : B 12452685 12 = true := by decide +kernel
private theorem c806 : B 12456781 12 = true := by decide +kernel
private theorem c807 : B 12460877 12 = true := by decide +kernel
private theorem c808 : B 12464973 12 = true := by decide +kernel
private theorem c809 : B 12469069 12 = true := by decide +kernel
private theorem c810 : B 12473165 12 = true := by decide +kernel
private theorem c811 : B 12477261 12 = true := by decide +kernel
private theorem c812 : B 12481357 12 = true := by decide +kernel
private theorem c813 : B 12485453 12 = true := by decide +kernel
private theorem c814 : B 12489549 12 = true := by decide +kernel
private theorem c815 : B 12493645 12 = true := by decide +kernel
private theorem c816 : B 12497741 12 = true := by decide +kernel

private theorem r0 : R 9155405 9159501 := seg c0
private theorem r1 : R 9155405 9163597 := joinSeg r0 (seg c1)
private theorem r2 : R 9155405 9167693 := joinSeg r1 (seg c2)
private theorem r3 : R 9155405 9171789 := joinSeg r2 (seg c3)
private theorem r4 : R 9155405 9175885 := joinSeg r3 (seg c4)
private theorem r5 : R 9155405 9179981 := joinSeg r4 (seg c5)
private theorem r6 : R 9155405 9184077 := joinSeg r5 (seg c6)
private theorem r7 : R 9155405 9188173 := joinSeg r6 (seg c7)
private theorem r8 : R 9155405 9192269 := joinSeg r7 (seg c8)
private theorem r9 : R 9155405 9196365 := joinSeg r8 (seg c9)
private theorem r10 : R 9155405 9200461 := joinSeg r9 (seg c10)
private theorem r11 : R 9155405 9204557 := joinSeg r10 (seg c11)
private theorem r12 : R 9155405 9208653 := joinSeg r11 (seg c12)
private theorem r13 : R 9155405 9212749 := joinSeg r12 (seg c13)
private theorem r14 : R 9155405 9216845 := joinSeg r13 (seg c14)
private theorem r15 : R 9155405 9220941 := joinSeg r14 (seg c15)
private theorem r16 : R 9155405 9225037 := joinSeg r15 (seg c16)
private theorem r17 : R 9155405 9229133 := joinSeg r16 (seg c17)
private theorem r18 : R 9155405 9233229 := joinSeg r17 (seg c18)
private theorem r19 : R 9155405 9237325 := joinSeg r18 (seg c19)
private theorem r20 : R 9155405 9241421 := joinSeg r19 (seg c20)
private theorem r21 : R 9155405 9245517 := joinSeg r20 (seg c21)
private theorem r22 : R 9155405 9249613 := joinSeg r21 (seg c22)
private theorem r23 : R 9155405 9253709 := joinSeg r22 (seg c23)
private theorem r24 : R 9155405 9257805 := joinSeg r23 (seg c24)
private theorem r25 : R 9155405 9261901 := joinSeg r24 (seg c25)
private theorem r26 : R 9155405 9265997 := joinSeg r25 (seg c26)
private theorem r27 : R 9155405 9270093 := joinSeg r26 (seg c27)
private theorem r28 : R 9155405 9274189 := joinSeg r27 (seg c28)
private theorem r29 : R 9155405 9278285 := joinSeg r28 (seg c29)
private theorem r30 : R 9155405 9282381 := joinSeg r29 (seg c30)
private theorem r31 : R 9155405 9286477 := joinSeg r30 (seg c31)
private theorem r32 : R 9155405 9290573 := joinSeg r31 (seg c32)
private theorem r33 : R 9155405 9294669 := joinSeg r32 (seg c33)
private theorem r34 : R 9155405 9298765 := joinSeg r33 (seg c34)
private theorem r35 : R 9155405 9302861 := joinSeg r34 (seg c35)
private theorem r36 : R 9155405 9306957 := joinSeg r35 (seg c36)
private theorem r37 : R 9155405 9311053 := joinSeg r36 (seg c37)
private theorem r38 : R 9155405 9315149 := joinSeg r37 (seg c38)
private theorem r39 : R 9155405 9319245 := joinSeg r38 (seg c39)
private theorem r40 : R 9155405 9323341 := joinSeg r39 (seg c40)
private theorem r41 : R 9155405 9327437 := joinSeg r40 (seg c41)
private theorem r42 : R 9155405 9331533 := joinSeg r41 (seg c42)
private theorem r43 : R 9155405 9335629 := joinSeg r42 (seg c43)
private theorem r44 : R 9155405 9339725 := joinSeg r43 (seg c44)
private theorem r45 : R 9155405 9343821 := joinSeg r44 (seg c45)
private theorem r46 : R 9155405 9347917 := joinSeg r45 (seg c46)
private theorem r47 : R 9155405 9352013 := joinSeg r46 (seg c47)
private theorem r48 : R 9155405 9356109 := joinSeg r47 (seg c48)
private theorem r49 : R 9155405 9360205 := joinSeg r48 (seg c49)
private theorem r50 : R 9155405 9364301 := joinSeg r49 (seg c50)
private theorem r51 : R 9155405 9368397 := joinSeg r50 (seg c51)
private theorem r52 : R 9155405 9372493 := joinSeg r51 (seg c52)
private theorem r53 : R 9155405 9376589 := joinSeg r52 (seg c53)
private theorem r54 : R 9155405 9380685 := joinSeg r53 (seg c54)
private theorem r55 : R 9155405 9384781 := joinSeg r54 (seg c55)
private theorem r56 : R 9155405 9388877 := joinSeg r55 (seg c56)
private theorem r57 : R 9155405 9392973 := joinSeg r56 (seg c57)
private theorem r58 : R 9155405 9397069 := joinSeg r57 (seg c58)
private theorem r59 : R 9155405 9401165 := joinSeg r58 (seg c59)
private theorem r60 : R 9155405 9405261 := joinSeg r59 (seg c60)
private theorem r61 : R 9155405 9409357 := joinSeg r60 (seg c61)
private theorem r62 : R 9155405 9413453 := joinSeg r61 (seg c62)
private theorem r63 : R 9155405 9417549 := joinSeg r62 (seg c63)
private theorem r64 : R 9155405 9421645 := joinSeg r63 (seg c64)
private theorem r65 : R 9155405 9425741 := joinSeg r64 (seg c65)
private theorem r66 : R 9155405 9429837 := joinSeg r65 (seg c66)
private theorem r67 : R 9155405 9433933 := joinSeg r66 (seg c67)
private theorem r68 : R 9155405 9438029 := joinSeg r67 (seg c68)
private theorem r69 : R 9155405 9442125 := joinSeg r68 (seg c69)
private theorem r70 : R 9155405 9446221 := joinSeg r69 (seg c70)
private theorem r71 : R 9155405 9450317 := joinSeg r70 (seg c71)
private theorem r72 : R 9155405 9454413 := joinSeg r71 (seg c72)
private theorem r73 : R 9155405 9458509 := joinSeg r72 (seg c73)
private theorem r74 : R 9155405 9462605 := joinSeg r73 (seg c74)
private theorem r75 : R 9155405 9466701 := joinSeg r74 (seg c75)
private theorem r76 : R 9155405 9470797 := joinSeg r75 (seg c76)
private theorem r77 : R 9155405 9474893 := joinSeg r76 (seg c77)
private theorem r78 : R 9155405 9478989 := joinSeg r77 (seg c78)
private theorem r79 : R 9155405 9483085 := joinSeg r78 (seg c79)
private theorem r80 : R 9155405 9487181 := joinSeg r79 (seg c80)
private theorem r81 : R 9155405 9491277 := joinSeg r80 (seg c81)
private theorem r82 : R 9155405 9495373 := joinSeg r81 (seg c82)
private theorem r83 : R 9155405 9499469 := joinSeg r82 (seg c83)
private theorem r84 : R 9155405 9503565 := joinSeg r83 (seg c84)
private theorem r85 : R 9155405 9507661 := joinSeg r84 (seg c85)
private theorem r86 : R 9155405 9511757 := joinSeg r85 (seg c86)
private theorem r87 : R 9155405 9515853 := joinSeg r86 (seg c87)
private theorem r88 : R 9155405 9519949 := joinSeg r87 (seg c88)
private theorem r89 : R 9155405 9524045 := joinSeg r88 (seg c89)
private theorem r90 : R 9155405 9528141 := joinSeg r89 (seg c90)
private theorem r91 : R 9155405 9532237 := joinSeg r90 (seg c91)
private theorem r92 : R 9155405 9536333 := joinSeg r91 (seg c92)
private theorem r93 : R 9155405 9540429 := joinSeg r92 (seg c93)
private theorem r94 : R 9155405 9544525 := joinSeg r93 (seg c94)
private theorem r95 : R 9155405 9548621 := joinSeg r94 (seg c95)
private theorem r96 : R 9155405 9552717 := joinSeg r95 (seg c96)
private theorem r97 : R 9155405 9556813 := joinSeg r96 (seg c97)
private theorem r98 : R 9155405 9560909 := joinSeg r97 (seg c98)
private theorem r99 : R 9155405 9565005 := joinSeg r98 (seg c99)
private theorem r100 : R 9155405 9569101 := joinSeg r99 (seg c100)
private theorem r101 : R 9155405 9573197 := joinSeg r100 (seg c101)
private theorem r102 : R 9155405 9577293 := joinSeg r101 (seg c102)
private theorem r103 : R 9155405 9581389 := joinSeg r102 (seg c103)
private theorem r104 : R 9155405 9585485 := joinSeg r103 (seg c104)
private theorem r105 : R 9155405 9589581 := joinSeg r104 (seg c105)
private theorem r106 : R 9155405 9593677 := joinSeg r105 (seg c106)
private theorem r107 : R 9155405 9597773 := joinSeg r106 (seg c107)
private theorem r108 : R 9155405 9601869 := joinSeg r107 (seg c108)
private theorem r109 : R 9155405 9605965 := joinSeg r108 (seg c109)
private theorem r110 : R 9155405 9610061 := joinSeg r109 (seg c110)
private theorem r111 : R 9155405 9614157 := joinSeg r110 (seg c111)
private theorem r112 : R 9155405 9618253 := joinSeg r111 (seg c112)
private theorem r113 : R 9155405 9622349 := joinSeg r112 (seg c113)
private theorem r114 : R 9155405 9626445 := joinSeg r113 (seg c114)
private theorem r115 : R 9155405 9630541 := joinSeg r114 (seg c115)
private theorem r116 : R 9155405 9634637 := joinSeg r115 (seg c116)
private theorem r117 : R 9155405 9638733 := joinSeg r116 (seg c117)
private theorem r118 : R 9155405 9642829 := joinSeg r117 (seg c118)
private theorem r119 : R 9155405 9646925 := joinSeg r118 (seg c119)
private theorem r120 : R 9155405 9651021 := joinSeg r119 (seg c120)
private theorem r121 : R 9155405 9655117 := joinSeg r120 (seg c121)
private theorem r122 : R 9155405 9659213 := joinSeg r121 (seg c122)
private theorem r123 : R 9155405 9663309 := joinSeg r122 (seg c123)
private theorem r124 : R 9155405 9667405 := joinSeg r123 (seg c124)
private theorem r125 : R 9155405 9671501 := joinSeg r124 (seg c125)
private theorem r126 : R 9155405 9675597 := joinSeg r125 (seg c126)
private theorem r127 : R 9155405 9679693 := joinSeg r126 (seg c127)
private theorem r128 : R 9155405 9683789 := joinSeg r127 (seg c128)
private theorem r129 : R 9155405 9687885 := joinSeg r128 (seg c129)
private theorem r130 : R 9155405 9691981 := joinSeg r129 (seg c130)
private theorem r131 : R 9155405 9696077 := joinSeg r130 (seg c131)
private theorem r132 : R 9155405 9700173 := joinSeg r131 (seg c132)
private theorem r133 : R 9155405 9704269 := joinSeg r132 (seg c133)
private theorem r134 : R 9155405 9708365 := joinSeg r133 (seg c134)
private theorem r135 : R 9155405 9712461 := joinSeg r134 (seg c135)
private theorem r136 : R 9155405 9716557 := joinSeg r135 (seg c136)
private theorem r137 : R 9155405 9720653 := joinSeg r136 (seg c137)
private theorem r138 : R 9155405 9724749 := joinSeg r137 (seg c138)
private theorem r139 : R 9155405 9728845 := joinSeg r138 (seg c139)
private theorem r140 : R 9155405 9732941 := joinSeg r139 (seg c140)
private theorem r141 : R 9155405 9737037 := joinSeg r140 (seg c141)
private theorem r142 : R 9155405 9741133 := joinSeg r141 (seg c142)
private theorem r143 : R 9155405 9745229 := joinSeg r142 (seg c143)
private theorem r144 : R 9155405 9749325 := joinSeg r143 (seg c144)
private theorem r145 : R 9155405 9753421 := joinSeg r144 (seg c145)
private theorem r146 : R 9155405 9757517 := joinSeg r145 (seg c146)
private theorem r147 : R 9155405 9761613 := joinSeg r146 (seg c147)
private theorem r148 : R 9155405 9765709 := joinSeg r147 (seg c148)
private theorem r149 : R 9155405 9769805 := joinSeg r148 (seg c149)
private theorem r150 : R 9155405 9773901 := joinSeg r149 (seg c150)
private theorem r151 : R 9155405 9777997 := joinSeg r150 (seg c151)
private theorem r152 : R 9155405 9782093 := joinSeg r151 (seg c152)
private theorem r153 : R 9155405 9786189 := joinSeg r152 (seg c153)
private theorem r154 : R 9155405 9790285 := joinSeg r153 (seg c154)
private theorem r155 : R 9155405 9794381 := joinSeg r154 (seg c155)
private theorem r156 : R 9155405 9798477 := joinSeg r155 (seg c156)
private theorem r157 : R 9155405 9802573 := joinSeg r156 (seg c157)
private theorem r158 : R 9155405 9806669 := joinSeg r157 (seg c158)
private theorem r159 : R 9155405 9810765 := joinSeg r158 (seg c159)
private theorem r160 : R 9155405 9814861 := joinSeg r159 (seg c160)
private theorem r161 : R 9155405 9818957 := joinSeg r160 (seg c161)
private theorem r162 : R 9155405 9823053 := joinSeg r161 (seg c162)
private theorem r163 : R 9155405 9827149 := joinSeg r162 (seg c163)
private theorem r164 : R 9155405 9831245 := joinSeg r163 (seg c164)
private theorem r165 : R 9155405 9835341 := joinSeg r164 (seg c165)
private theorem r166 : R 9155405 9839437 := joinSeg r165 (seg c166)
private theorem r167 : R 9155405 9843533 := joinSeg r166 (seg c167)
private theorem r168 : R 9155405 9847629 := joinSeg r167 (seg c168)
private theorem r169 : R 9155405 9851725 := joinSeg r168 (seg c169)
private theorem r170 : R 9155405 9855821 := joinSeg r169 (seg c170)
private theorem r171 : R 9155405 9859917 := joinSeg r170 (seg c171)
private theorem r172 : R 9155405 9864013 := joinSeg r171 (seg c172)
private theorem r173 : R 9155405 9868109 := joinSeg r172 (seg c173)
private theorem r174 : R 9155405 9872205 := joinSeg r173 (seg c174)
private theorem r175 : R 9155405 9876301 := joinSeg r174 (seg c175)
private theorem r176 : R 9155405 9880397 := joinSeg r175 (seg c176)
private theorem r177 : R 9155405 9884493 := joinSeg r176 (seg c177)
private theorem r178 : R 9155405 9888589 := joinSeg r177 (seg c178)
private theorem r179 : R 9155405 9892685 := joinSeg r178 (seg c179)
private theorem r180 : R 9155405 9896781 := joinSeg r179 (seg c180)
private theorem r181 : R 9155405 9900877 := joinSeg r180 (seg c181)
private theorem r182 : R 9155405 9904973 := joinSeg r181 (seg c182)
private theorem r183 : R 9155405 9909069 := joinSeg r182 (seg c183)
private theorem r184 : R 9155405 9913165 := joinSeg r183 (seg c184)
private theorem r185 : R 9155405 9917261 := joinSeg r184 (seg c185)
private theorem r186 : R 9155405 9921357 := joinSeg r185 (seg c186)
private theorem r187 : R 9155405 9925453 := joinSeg r186 (seg c187)
private theorem r188 : R 9155405 9929549 := joinSeg r187 (seg c188)
private theorem r189 : R 9155405 9933645 := joinSeg r188 (seg c189)
private theorem r190 : R 9155405 9937741 := joinSeg r189 (seg c190)
private theorem r191 : R 9155405 9941837 := joinSeg r190 (seg c191)
private theorem r192 : R 9155405 9945933 := joinSeg r191 (seg c192)
private theorem r193 : R 9155405 9950029 := joinSeg r192 (seg c193)
private theorem r194 : R 9155405 9954125 := joinSeg r193 (seg c194)
private theorem r195 : R 9155405 9958221 := joinSeg r194 (seg c195)
private theorem r196 : R 9155405 9962317 := joinSeg r195 (seg c196)
private theorem r197 : R 9155405 9966413 := joinSeg r196 (seg c197)
private theorem r198 : R 9155405 9970509 := joinSeg r197 (seg c198)
private theorem r199 : R 9155405 9974605 := joinSeg r198 (seg c199)
private theorem r200 : R 9155405 9978701 := joinSeg r199 (seg c200)
private theorem r201 : R 9155405 9982797 := joinSeg r200 (seg c201)
private theorem r202 : R 9155405 9986893 := joinSeg r201 (seg c202)
private theorem r203 : R 9155405 9990989 := joinSeg r202 (seg c203)
private theorem r204 : R 9155405 9995085 := joinSeg r203 (seg c204)
private theorem r205 : R 9155405 9999181 := joinSeg r204 (seg c205)
private theorem r206 : R 9155405 10003277 := joinSeg r205 (seg c206)
private theorem r207 : R 9155405 10007373 := joinSeg r206 (seg c207)
private theorem r208 : R 9155405 10011469 := joinSeg r207 (seg c208)
private theorem r209 : R 9155405 10015565 := joinSeg r208 (seg c209)
private theorem r210 : R 9155405 10019661 := joinSeg r209 (seg c210)
private theorem r211 : R 9155405 10023757 := joinSeg r210 (seg c211)
private theorem r212 : R 9155405 10027853 := joinSeg r211 (seg c212)
private theorem r213 : R 9155405 10031949 := joinSeg r212 (seg c213)
private theorem r214 : R 9155405 10036045 := joinSeg r213 (seg c214)
private theorem r215 : R 9155405 10040141 := joinSeg r214 (seg c215)
private theorem r216 : R 9155405 10044237 := joinSeg r215 (seg c216)
private theorem r217 : R 9155405 10048333 := joinSeg r216 (seg c217)
private theorem r218 : R 9155405 10052429 := joinSeg r217 (seg c218)
private theorem r219 : R 9155405 10056525 := joinSeg r218 (seg c219)
private theorem r220 : R 9155405 10060621 := joinSeg r219 (seg c220)
private theorem r221 : R 9155405 10064717 := joinSeg r220 (seg c221)
private theorem r222 : R 9155405 10068813 := joinSeg r221 (seg c222)
private theorem r223 : R 9155405 10072909 := joinSeg r222 (seg c223)
private theorem r224 : R 9155405 10077005 := joinSeg r223 (seg c224)
private theorem r225 : R 9155405 10081101 := joinSeg r224 (seg c225)
private theorem r226 : R 9155405 10085197 := joinSeg r225 (seg c226)
private theorem r227 : R 9155405 10089293 := joinSeg r226 (seg c227)
private theorem r228 : R 9155405 10093389 := joinSeg r227 (seg c228)
private theorem r229 : R 9155405 10097485 := joinSeg r228 (seg c229)
private theorem r230 : R 9155405 10101581 := joinSeg r229 (seg c230)
private theorem r231 : R 9155405 10105677 := joinSeg r230 (seg c231)
private theorem r232 : R 9155405 10109773 := joinSeg r231 (seg c232)
private theorem r233 : R 9155405 10113869 := joinSeg r232 (seg c233)
private theorem r234 : R 9155405 10117965 := joinSeg r233 (seg c234)
private theorem r235 : R 9155405 10122061 := joinSeg r234 (seg c235)
private theorem r236 : R 9155405 10126157 := joinSeg r235 (seg c236)
private theorem r237 : R 9155405 10130253 := joinSeg r236 (seg c237)
private theorem r238 : R 9155405 10134349 := joinSeg r237 (seg c238)
private theorem r239 : R 9155405 10138445 := joinSeg r238 (seg c239)
private theorem r240 : R 9155405 10142541 := joinSeg r239 (seg c240)
private theorem r241 : R 9155405 10146637 := joinSeg r240 (seg c241)
private theorem r242 : R 9155405 10150733 := joinSeg r241 (seg c242)
private theorem r243 : R 9155405 10154829 := joinSeg r242 (seg c243)
private theorem r244 : R 9155405 10158925 := joinSeg r243 (seg c244)
private theorem r245 : R 9155405 10163021 := joinSeg r244 (seg c245)
private theorem r246 : R 9155405 10167117 := joinSeg r245 (seg c246)
private theorem r247 : R 9155405 10171213 := joinSeg r246 (seg c247)
private theorem r248 : R 9155405 10175309 := joinSeg r247 (seg c248)
private theorem r249 : R 9155405 10179405 := joinSeg r248 (seg c249)
private theorem r250 : R 9155405 10183501 := joinSeg r249 (seg c250)
private theorem r251 : R 9155405 10187597 := joinSeg r250 (seg c251)
private theorem r252 : R 9155405 10191693 := joinSeg r251 (seg c252)
private theorem r253 : R 9155405 10195789 := joinSeg r252 (seg c253)
private theorem r254 : R 9155405 10199885 := joinSeg r253 (seg c254)
private theorem r255 : R 9155405 10203981 := joinSeg r254 (seg c255)
private theorem r256 : R 9155405 10208077 := joinSeg r255 (seg c256)
private theorem r257 : R 9155405 10212173 := joinSeg r256 (seg c257)
private theorem r258 : R 9155405 10216269 := joinSeg r257 (seg c258)
private theorem r259 : R 9155405 10220365 := joinSeg r258 (seg c259)
private theorem r260 : R 9155405 10224461 := joinSeg r259 (seg c260)
private theorem r261 : R 9155405 10228557 := joinSeg r260 (seg c261)
private theorem r262 : R 9155405 10232653 := joinSeg r261 (seg c262)
private theorem r263 : R 9155405 10236749 := joinSeg r262 (seg c263)
private theorem r264 : R 9155405 10240845 := joinSeg r263 (seg c264)
private theorem r265 : R 9155405 10244941 := joinSeg r264 (seg c265)
private theorem r266 : R 9155405 10249037 := joinSeg r265 (seg c266)
private theorem r267 : R 9155405 10253133 := joinSeg r266 (seg c267)
private theorem r268 : R 9155405 10257229 := joinSeg r267 (seg c268)
private theorem r269 : R 9155405 10261325 := joinSeg r268 (seg c269)
private theorem r270 : R 9155405 10265421 := joinSeg r269 (seg c270)
private theorem r271 : R 9155405 10269517 := joinSeg r270 (seg c271)
private theorem r272 : R 9155405 10273613 := joinSeg r271 (seg c272)
private theorem r273 : R 9155405 10277709 := joinSeg r272 (seg c273)
private theorem r274 : R 9155405 10281805 := joinSeg r273 (seg c274)
private theorem r275 : R 9155405 10285901 := joinSeg r274 (seg c275)
private theorem r276 : R 9155405 10289997 := joinSeg r275 (seg c276)
private theorem r277 : R 9155405 10294093 := joinSeg r276 (seg c277)
private theorem r278 : R 9155405 10298189 := joinSeg r277 (seg c278)
private theorem r279 : R 9155405 10302285 := joinSeg r278 (seg c279)
private theorem r280 : R 9155405 10306381 := joinSeg r279 (seg c280)
private theorem r281 : R 9155405 10310477 := joinSeg r280 (seg c281)
private theorem r282 : R 9155405 10314573 := joinSeg r281 (seg c282)
private theorem r283 : R 9155405 10318669 := joinSeg r282 (seg c283)
private theorem r284 : R 9155405 10322765 := joinSeg r283 (seg c284)
private theorem r285 : R 9155405 10326861 := joinSeg r284 (seg c285)
private theorem r286 : R 9155405 10330957 := joinSeg r285 (seg c286)
private theorem r287 : R 9155405 10335053 := joinSeg r286 (seg c287)
private theorem r288 : R 9155405 10339149 := joinSeg r287 (seg c288)
private theorem r289 : R 9155405 10343245 := joinSeg r288 (seg c289)
private theorem r290 : R 9155405 10347341 := joinSeg r289 (seg c290)
private theorem r291 : R 9155405 10351437 := joinSeg r290 (seg c291)
private theorem r292 : R 9155405 10355533 := joinSeg r291 (seg c292)
private theorem r293 : R 9155405 10359629 := joinSeg r292 (seg c293)
private theorem r294 : R 9155405 10363725 := joinSeg r293 (seg c294)
private theorem r295 : R 9155405 10367821 := joinSeg r294 (seg c295)
private theorem r296 : R 9155405 10371917 := joinSeg r295 (seg c296)
private theorem r297 : R 9155405 10376013 := joinSeg r296 (seg c297)
private theorem r298 : R 9155405 10380109 := joinSeg r297 (seg c298)
private theorem r299 : R 9155405 10384205 := joinSeg r298 (seg c299)
private theorem r300 : R 9155405 10388301 := joinSeg r299 (seg c300)
private theorem r301 : R 9155405 10392397 := joinSeg r300 (seg c301)
private theorem r302 : R 9155405 10396493 := joinSeg r301 (seg c302)
private theorem r303 : R 9155405 10400589 := joinSeg r302 (seg c303)
private theorem r304 : R 9155405 10404685 := joinSeg r303 (seg c304)
private theorem r305 : R 9155405 10408781 := joinSeg r304 (seg c305)
private theorem r306 : R 9155405 10412877 := joinSeg r305 (seg c306)
private theorem r307 : R 9155405 10416973 := joinSeg r306 (seg c307)
private theorem r308 : R 9155405 10421069 := joinSeg r307 (seg c308)
private theorem r309 : R 9155405 10425165 := joinSeg r308 (seg c309)
private theorem r310 : R 9155405 10429261 := joinSeg r309 (seg c310)
private theorem r311 : R 9155405 10433357 := joinSeg r310 (seg c311)
private theorem r312 : R 9155405 10437453 := joinSeg r311 (seg c312)
private theorem r313 : R 9155405 10441549 := joinSeg r312 (seg c313)
private theorem r314 : R 9155405 10445645 := joinSeg r313 (seg c314)
private theorem r315 : R 9155405 10449741 := joinSeg r314 (seg c315)
private theorem r316 : R 9155405 10453837 := joinSeg r315 (seg c316)
private theorem r317 : R 9155405 10457933 := joinSeg r316 (seg c317)
private theorem r318 : R 9155405 10462029 := joinSeg r317 (seg c318)
private theorem r319 : R 9155405 10466125 := joinSeg r318 (seg c319)
private theorem r320 : R 9155405 10470221 := joinSeg r319 (seg c320)
private theorem r321 : R 9155405 10474317 := joinSeg r320 (seg c321)
private theorem r322 : R 9155405 10478413 := joinSeg r321 (seg c322)
private theorem r323 : R 9155405 10482509 := joinSeg r322 (seg c323)
private theorem r324 : R 9155405 10486605 := joinSeg r323 (seg c324)
private theorem r325 : R 9155405 10490701 := joinSeg r324 (seg c325)
private theorem r326 : R 9155405 10494797 := joinSeg r325 (seg c326)
private theorem r327 : R 9155405 10498893 := joinSeg r326 (seg c327)
private theorem r328 : R 9155405 10502989 := joinSeg r327 (seg c328)
private theorem r329 : R 9155405 10507085 := joinSeg r328 (seg c329)
private theorem r330 : R 9155405 10511181 := joinSeg r329 (seg c330)
private theorem r331 : R 9155405 10515277 := joinSeg r330 (seg c331)
private theorem r332 : R 9155405 10519373 := joinSeg r331 (seg c332)
private theorem r333 : R 9155405 10523469 := joinSeg r332 (seg c333)
private theorem r334 : R 9155405 10527565 := joinSeg r333 (seg c334)
private theorem r335 : R 9155405 10531661 := joinSeg r334 (seg c335)
private theorem r336 : R 9155405 10535757 := joinSeg r335 (seg c336)
private theorem r337 : R 9155405 10539853 := joinSeg r336 (seg c337)
private theorem r338 : R 9155405 10543949 := joinSeg r337 (seg c338)
private theorem r339 : R 9155405 10548045 := joinSeg r338 (seg c339)
private theorem r340 : R 9155405 10552141 := joinSeg r339 (seg c340)
private theorem r341 : R 9155405 10556237 := joinSeg r340 (seg c341)
private theorem r342 : R 9155405 10560333 := joinSeg r341 (seg c342)
private theorem r343 : R 9155405 10564429 := joinSeg r342 (seg c343)
private theorem r344 : R 9155405 10568525 := joinSeg r343 (seg c344)
private theorem r345 : R 9155405 10572621 := joinSeg r344 (seg c345)
private theorem r346 : R 9155405 10576717 := joinSeg r345 (seg c346)
private theorem r347 : R 9155405 10580813 := joinSeg r346 (seg c347)
private theorem r348 : R 9155405 10584909 := joinSeg r347 (seg c348)
private theorem r349 : R 9155405 10589005 := joinSeg r348 (seg c349)
private theorem r350 : R 9155405 10593101 := joinSeg r349 (seg c350)
private theorem r351 : R 9155405 10597197 := joinSeg r350 (seg c351)
private theorem r352 : R 9155405 10601293 := joinSeg r351 (seg c352)
private theorem r353 : R 9155405 10605389 := joinSeg r352 (seg c353)
private theorem r354 : R 9155405 10609485 := joinSeg r353 (seg c354)
private theorem r355 : R 9155405 10613581 := joinSeg r354 (seg c355)
private theorem r356 : R 9155405 10617677 := joinSeg r355 (seg c356)
private theorem r357 : R 9155405 10621773 := joinSeg r356 (seg c357)
private theorem r358 : R 9155405 10625869 := joinSeg r357 (seg c358)
private theorem r359 : R 9155405 10629965 := joinSeg r358 (seg c359)
private theorem r360 : R 9155405 10634061 := joinSeg r359 (seg c360)
private theorem r361 : R 9155405 10638157 := joinSeg r360 (seg c361)
private theorem r362 : R 9155405 10642253 := joinSeg r361 (seg c362)
private theorem r363 : R 9155405 10646349 := joinSeg r362 (seg c363)
private theorem r364 : R 9155405 10650445 := joinSeg r363 (seg c364)
private theorem r365 : R 9155405 10654541 := joinSeg r364 (seg c365)
private theorem r366 : R 9155405 10658637 := joinSeg r365 (seg c366)
private theorem r367 : R 9155405 10662733 := joinSeg r366 (seg c367)
private theorem r368 : R 9155405 10666829 := joinSeg r367 (seg c368)
private theorem r369 : R 9155405 10670925 := joinSeg r368 (seg c369)
private theorem r370 : R 9155405 10675021 := joinSeg r369 (seg c370)
private theorem r371 : R 9155405 10679117 := joinSeg r370 (seg c371)
private theorem r372 : R 9155405 10683213 := joinSeg r371 (seg c372)
private theorem r373 : R 9155405 10687309 := joinSeg r372 (seg c373)
private theorem r374 : R 9155405 10691405 := joinSeg r373 (seg c374)
private theorem r375 : R 9155405 10695501 := joinSeg r374 (seg c375)
private theorem r376 : R 9155405 10699597 := joinSeg r375 (seg c376)
private theorem r377 : R 9155405 10703693 := joinSeg r376 (seg c377)
private theorem r378 : R 9155405 10707789 := joinSeg r377 (seg c378)
private theorem r379 : R 9155405 10711885 := joinSeg r378 (seg c379)
private theorem r380 : R 9155405 10715981 := joinSeg r379 (seg c380)
private theorem r381 : R 9155405 10720077 := joinSeg r380 (seg c381)
private theorem r382 : R 9155405 10724173 := joinSeg r381 (seg c382)
private theorem r383 : R 9155405 10728269 := joinSeg r382 (seg c383)
private theorem r384 : R 9155405 10732365 := joinSeg r383 (seg c384)
private theorem r385 : R 9155405 10736461 := joinSeg r384 (seg c385)
private theorem r386 : R 9155405 10740557 := joinSeg r385 (seg c386)
private theorem r387 : R 9155405 10744653 := joinSeg r386 (seg c387)
private theorem r388 : R 9155405 10748749 := joinSeg r387 (seg c388)
private theorem r389 : R 9155405 10752845 := joinSeg r388 (seg c389)
private theorem r390 : R 9155405 10756941 := joinSeg r389 (seg c390)
private theorem r391 : R 9155405 10761037 := joinSeg r390 (seg c391)
private theorem r392 : R 9155405 10765133 := joinSeg r391 (seg c392)
private theorem r393 : R 9155405 10769229 := joinSeg r392 (seg c393)
private theorem r394 : R 9155405 10773325 := joinSeg r393 (seg c394)
private theorem r395 : R 9155405 10777421 := joinSeg r394 (seg c395)
private theorem r396 : R 9155405 10781517 := joinSeg r395 (seg c396)
private theorem r397 : R 9155405 10785613 := joinSeg r396 (seg c397)
private theorem r398 : R 9155405 10789709 := joinSeg r397 (seg c398)
private theorem r399 : R 9155405 10793805 := joinSeg r398 (seg c399)
private theorem r400 : R 9155405 10797901 := joinSeg r399 (seg c400)
private theorem r401 : R 9155405 10801997 := joinSeg r400 (seg c401)
private theorem r402 : R 9155405 10806093 := joinSeg r401 (seg c402)
private theorem r403 : R 9155405 10810189 := joinSeg r402 (seg c403)
private theorem r404 : R 9155405 10814285 := joinSeg r403 (seg c404)
private theorem r405 : R 9155405 10818381 := joinSeg r404 (seg c405)
private theorem r406 : R 9155405 10822477 := joinSeg r405 (seg c406)
private theorem r407 : R 9155405 10826573 := joinSeg r406 (seg c407)
private theorem r408 : R 9155405 10830669 := joinSeg r407 (seg c408)
private theorem r409 : R 9155405 10834765 := joinSeg r408 (seg c409)
private theorem r410 : R 9155405 10838861 := joinSeg r409 (seg c410)
private theorem r411 : R 9155405 10842957 := joinSeg r410 (seg c411)
private theorem r412 : R 9155405 10847053 := joinSeg r411 (seg c412)
private theorem r413 : R 9155405 10851149 := joinSeg r412 (seg c413)
private theorem r414 : R 9155405 10855245 := joinSeg r413 (seg c414)
private theorem r415 : R 9155405 10859341 := joinSeg r414 (seg c415)
private theorem r416 : R 9155405 10863437 := joinSeg r415 (seg c416)
private theorem r417 : R 9155405 10867533 := joinSeg r416 (seg c417)
private theorem r418 : R 9155405 10871629 := joinSeg r417 (seg c418)
private theorem r419 : R 9155405 10875725 := joinSeg r418 (seg c419)
private theorem r420 : R 9155405 10879821 := joinSeg r419 (seg c420)
private theorem r421 : R 9155405 10883917 := joinSeg r420 (seg c421)
private theorem r422 : R 9155405 10888013 := joinSeg r421 (seg c422)
private theorem r423 : R 9155405 10892109 := joinSeg r422 (seg c423)
private theorem r424 : R 9155405 10896205 := joinSeg r423 (seg c424)
private theorem r425 : R 9155405 10900301 := joinSeg r424 (seg c425)
private theorem r426 : R 9155405 10904397 := joinSeg r425 (seg c426)
private theorem r427 : R 9155405 10908493 := joinSeg r426 (seg c427)
private theorem r428 : R 9155405 10912589 := joinSeg r427 (seg c428)
private theorem r429 : R 9155405 10916685 := joinSeg r428 (seg c429)
private theorem r430 : R 9155405 10920781 := joinSeg r429 (seg c430)
private theorem r431 : R 9155405 10924877 := joinSeg r430 (seg c431)
private theorem r432 : R 9155405 10928973 := joinSeg r431 (seg c432)
private theorem r433 : R 9155405 10933069 := joinSeg r432 (seg c433)
private theorem r434 : R 9155405 10937165 := joinSeg r433 (seg c434)
private theorem r435 : R 9155405 10941261 := joinSeg r434 (seg c435)
private theorem r436 : R 9155405 10945357 := joinSeg r435 (seg c436)
private theorem r437 : R 9155405 10949453 := joinSeg r436 (seg c437)
private theorem r438 : R 9155405 10953549 := joinSeg r437 (seg c438)
private theorem r439 : R 9155405 10957645 := joinSeg r438 (seg c439)
private theorem r440 : R 9155405 10961741 := joinSeg r439 (seg c440)
private theorem r441 : R 9155405 10965837 := joinSeg r440 (seg c441)
private theorem r442 : R 9155405 10969933 := joinSeg r441 (seg c442)
private theorem r443 : R 9155405 10974029 := joinSeg r442 (seg c443)
private theorem r444 : R 9155405 10978125 := joinSeg r443 (seg c444)
private theorem r445 : R 9155405 10982221 := joinSeg r444 (seg c445)
private theorem r446 : R 9155405 10986317 := joinSeg r445 (seg c446)
private theorem r447 : R 9155405 10990413 := joinSeg r446 (seg c447)
private theorem r448 : R 9155405 10994509 := joinSeg r447 (seg c448)
private theorem r449 : R 9155405 10998605 := joinSeg r448 (seg c449)
private theorem r450 : R 9155405 11002701 := joinSeg r449 (seg c450)
private theorem r451 : R 9155405 11006797 := joinSeg r450 (seg c451)
private theorem r452 : R 9155405 11010893 := joinSeg r451 (seg c452)
private theorem r453 : R 9155405 11014989 := joinSeg r452 (seg c453)
private theorem r454 : R 9155405 11019085 := joinSeg r453 (seg c454)
private theorem r455 : R 9155405 11023181 := joinSeg r454 (seg c455)
private theorem r456 : R 9155405 11027277 := joinSeg r455 (seg c456)
private theorem r457 : R 9155405 11031373 := joinSeg r456 (seg c457)
private theorem r458 : R 9155405 11035469 := joinSeg r457 (seg c458)
private theorem r459 : R 9155405 11039565 := joinSeg r458 (seg c459)
private theorem r460 : R 9155405 11043661 := joinSeg r459 (seg c460)
private theorem r461 : R 9155405 11047757 := joinSeg r460 (seg c461)
private theorem r462 : R 9155405 11051853 := joinSeg r461 (seg c462)
private theorem r463 : R 9155405 11055949 := joinSeg r462 (seg c463)
private theorem r464 : R 9155405 11060045 := joinSeg r463 (seg c464)
private theorem r465 : R 9155405 11064141 := joinSeg r464 (seg c465)
private theorem r466 : R 9155405 11068237 := joinSeg r465 (seg c466)
private theorem r467 : R 9155405 11072333 := joinSeg r466 (seg c467)
private theorem r468 : R 9155405 11076429 := joinSeg r467 (seg c468)
private theorem r469 : R 9155405 11080525 := joinSeg r468 (seg c469)
private theorem r470 : R 9155405 11084621 := joinSeg r469 (seg c470)
private theorem r471 : R 9155405 11088717 := joinSeg r470 (seg c471)
private theorem r472 : R 9155405 11092813 := joinSeg r471 (seg c472)
private theorem r473 : R 9155405 11096909 := joinSeg r472 (seg c473)
private theorem r474 : R 9155405 11101005 := joinSeg r473 (seg c474)
private theorem r475 : R 9155405 11105101 := joinSeg r474 (seg c475)
private theorem r476 : R 9155405 11109197 := joinSeg r475 (seg c476)
private theorem r477 : R 9155405 11113293 := joinSeg r476 (seg c477)
private theorem r478 : R 9155405 11117389 := joinSeg r477 (seg c478)
private theorem r479 : R 9155405 11121485 := joinSeg r478 (seg c479)
private theorem r480 : R 9155405 11125581 := joinSeg r479 (seg c480)
private theorem r481 : R 9155405 11129677 := joinSeg r480 (seg c481)
private theorem r482 : R 9155405 11133773 := joinSeg r481 (seg c482)
private theorem r483 : R 9155405 11137869 := joinSeg r482 (seg c483)
private theorem r484 : R 9155405 11141965 := joinSeg r483 (seg c484)
private theorem r485 : R 9155405 11146061 := joinSeg r484 (seg c485)
private theorem r486 : R 9155405 11150157 := joinSeg r485 (seg c486)
private theorem r487 : R 9155405 11154253 := joinSeg r486 (seg c487)
private theorem r488 : R 9155405 11158349 := joinSeg r487 (seg c488)
private theorem r489 : R 9155405 11162445 := joinSeg r488 (seg c489)
private theorem r490 : R 9155405 11166541 := joinSeg r489 (seg c490)
private theorem r491 : R 9155405 11170637 := joinSeg r490 (seg c491)
private theorem r492 : R 9155405 11174733 := joinSeg r491 (seg c492)
private theorem r493 : R 9155405 11178829 := joinSeg r492 (seg c493)
private theorem r494 : R 9155405 11182925 := joinSeg r493 (seg c494)
private theorem r495 : R 9155405 11187021 := joinSeg r494 (seg c495)
private theorem r496 : R 9155405 11191117 := joinSeg r495 (seg c496)
private theorem r497 : R 9155405 11195213 := joinSeg r496 (seg c497)
private theorem r498 : R 9155405 11199309 := joinSeg r497 (seg c498)
private theorem r499 : R 9155405 11203405 := joinSeg r498 (seg c499)
private theorem r500 : R 9155405 11207501 := joinSeg r499 (seg c500)
private theorem r501 : R 9155405 11211597 := joinSeg r500 (seg c501)
private theorem r502 : R 9155405 11215693 := joinSeg r501 (seg c502)
private theorem r503 : R 9155405 11219789 := joinSeg r502 (seg c503)
private theorem r504 : R 9155405 11223885 := joinSeg r503 (seg c504)
private theorem r505 : R 9155405 11227981 := joinSeg r504 (seg c505)
private theorem r506 : R 9155405 11232077 := joinSeg r505 (seg c506)
private theorem r507 : R 9155405 11236173 := joinSeg r506 (seg c507)
private theorem r508 : R 9155405 11240269 := joinSeg r507 (seg c508)
private theorem r509 : R 9155405 11244365 := joinSeg r508 (seg c509)
private theorem r510 : R 9155405 11248461 := joinSeg r509 (seg c510)
private theorem r511 : R 9155405 11252557 := joinSeg r510 (seg c511)
private theorem r512 : R 9155405 11256653 := joinSeg r511 (seg c512)
private theorem r513 : R 9155405 11260749 := joinSeg r512 (seg c513)
private theorem r514 : R 9155405 11264845 := joinSeg r513 (seg c514)
private theorem r515 : R 9155405 11268941 := joinSeg r514 (seg c515)
private theorem r516 : R 9155405 11273037 := joinSeg r515 (seg c516)
private theorem r517 : R 9155405 11277133 := joinSeg r516 (seg c517)
private theorem r518 : R 9155405 11281229 := joinSeg r517 (seg c518)
private theorem r519 : R 9155405 11285325 := joinSeg r518 (seg c519)
private theorem r520 : R 9155405 11289421 := joinSeg r519 (seg c520)
private theorem r521 : R 9155405 11293517 := joinSeg r520 (seg c521)
private theorem r522 : R 9155405 11297613 := joinSeg r521 (seg c522)
private theorem r523 : R 9155405 11301709 := joinSeg r522 (seg c523)
private theorem r524 : R 9155405 11305805 := joinSeg r523 (seg c524)
private theorem r525 : R 9155405 11309901 := joinSeg r524 (seg c525)
private theorem r526 : R 9155405 11313997 := joinSeg r525 (seg c526)
private theorem r527 : R 9155405 11318093 := joinSeg r526 (seg c527)
private theorem r528 : R 9155405 11322189 := joinSeg r527 (seg c528)
private theorem r529 : R 9155405 11326285 := joinSeg r528 (seg c529)
private theorem r530 : R 9155405 11330381 := joinSeg r529 (seg c530)
private theorem r531 : R 9155405 11334477 := joinSeg r530 (seg c531)
private theorem r532 : R 9155405 11338573 := joinSeg r531 (seg c532)
private theorem r533 : R 9155405 11342669 := joinSeg r532 (seg c533)
private theorem r534 : R 9155405 11346765 := joinSeg r533 (seg c534)
private theorem r535 : R 9155405 11350861 := joinSeg r534 (seg c535)
private theorem r536 : R 9155405 11354957 := joinSeg r535 (seg c536)
private theorem r537 : R 9155405 11359053 := joinSeg r536 (seg c537)
private theorem r538 : R 9155405 11363149 := joinSeg r537 (seg c538)
private theorem r539 : R 9155405 11367245 := joinSeg r538 (seg c539)
private theorem r540 : R 9155405 11371341 := joinSeg r539 (seg c540)
private theorem r541 : R 9155405 11375437 := joinSeg r540 (seg c541)
private theorem r542 : R 9155405 11379533 := joinSeg r541 (seg c542)
private theorem r543 : R 9155405 11383629 := joinSeg r542 (seg c543)
private theorem r544 : R 9155405 11387725 := joinSeg r543 (seg c544)
private theorem r545 : R 9155405 11391821 := joinSeg r544 (seg c545)
private theorem r546 : R 9155405 11395917 := joinSeg r545 (seg c546)
private theorem r547 : R 9155405 11400013 := joinSeg r546 (seg c547)
private theorem r548 : R 9155405 11404109 := joinSeg r547 (seg c548)
private theorem r549 : R 9155405 11408205 := joinSeg r548 (seg c549)
private theorem r550 : R 9155405 11412301 := joinSeg r549 (seg c550)
private theorem r551 : R 9155405 11416397 := joinSeg r550 (seg c551)
private theorem r552 : R 9155405 11420493 := joinSeg r551 (seg c552)
private theorem r553 : R 9155405 11424589 := joinSeg r552 (seg c553)
private theorem r554 : R 9155405 11428685 := joinSeg r553 (seg c554)
private theorem r555 : R 9155405 11432781 := joinSeg r554 (seg c555)
private theorem r556 : R 9155405 11436877 := joinSeg r555 (seg c556)
private theorem r557 : R 9155405 11440973 := joinSeg r556 (seg c557)
private theorem r558 : R 9155405 11445069 := joinSeg r557 (seg c558)
private theorem r559 : R 9155405 11449165 := joinSeg r558 (seg c559)
private theorem r560 : R 9155405 11453261 := joinSeg r559 (seg c560)
private theorem r561 : R 9155405 11457357 := joinSeg r560 (seg c561)
private theorem r562 : R 9155405 11461453 := joinSeg r561 (seg c562)
private theorem r563 : R 9155405 11465549 := joinSeg r562 (seg c563)
private theorem r564 : R 9155405 11469645 := joinSeg r563 (seg c564)
private theorem r565 : R 9155405 11473741 := joinSeg r564 (seg c565)
private theorem r566 : R 9155405 11477837 := joinSeg r565 (seg c566)
private theorem r567 : R 9155405 11481933 := joinSeg r566 (seg c567)
private theorem r568 : R 9155405 11486029 := joinSeg r567 (seg c568)
private theorem r569 : R 9155405 11490125 := joinSeg r568 (seg c569)
private theorem r570 : R 9155405 11494221 := joinSeg r569 (seg c570)
private theorem r571 : R 9155405 11498317 := joinSeg r570 (seg c571)
private theorem r572 : R 9155405 11502413 := joinSeg r571 (seg c572)
private theorem r573 : R 9155405 11506509 := joinSeg r572 (seg c573)
private theorem r574 : R 9155405 11510605 := joinSeg r573 (seg c574)
private theorem r575 : R 9155405 11514701 := joinSeg r574 (seg c575)
private theorem r576 : R 9155405 11518797 := joinSeg r575 (seg c576)
private theorem r577 : R 9155405 11522893 := joinSeg r576 (seg c577)
private theorem r578 : R 9155405 11526989 := joinSeg r577 (seg c578)
private theorem r579 : R 9155405 11531085 := joinSeg r578 (seg c579)
private theorem r580 : R 9155405 11535181 := joinSeg r579 (seg c580)
private theorem r581 : R 9155405 11539277 := joinSeg r580 (seg c581)
private theorem r582 : R 9155405 11543373 := joinSeg r581 (seg c582)
private theorem r583 : R 9155405 11547469 := joinSeg r582 (seg c583)
private theorem r584 : R 9155405 11551565 := joinSeg r583 (seg c584)
private theorem r585 : R 9155405 11555661 := joinSeg r584 (seg c585)
private theorem r586 : R 9155405 11559757 := joinSeg r585 (seg c586)
private theorem r587 : R 9155405 11563853 := joinSeg r586 (seg c587)
private theorem r588 : R 9155405 11567949 := joinSeg r587 (seg c588)
private theorem r589 : R 9155405 11572045 := joinSeg r588 (seg c589)
private theorem r590 : R 9155405 11576141 := joinSeg r589 (seg c590)
private theorem r591 : R 9155405 11580237 := joinSeg r590 (seg c591)
private theorem r592 : R 9155405 11584333 := joinSeg r591 (seg c592)
private theorem r593 : R 9155405 11588429 := joinSeg r592 (seg c593)
private theorem r594 : R 9155405 11592525 := joinSeg r593 (seg c594)
private theorem r595 : R 9155405 11596621 := joinSeg r594 (seg c595)
private theorem r596 : R 9155405 11600717 := joinSeg r595 (seg c596)
private theorem r597 : R 9155405 11604813 := joinSeg r596 (seg c597)
private theorem r598 : R 9155405 11608909 := joinSeg r597 (seg c598)
private theorem r599 : R 9155405 11613005 := joinSeg r598 (seg c599)
private theorem r600 : R 9155405 11617101 := joinSeg r599 (seg c600)
private theorem r601 : R 9155405 11621197 := joinSeg r600 (seg c601)
private theorem r602 : R 9155405 11625293 := joinSeg r601 (seg c602)
private theorem r603 : R 9155405 11629389 := joinSeg r602 (seg c603)
private theorem r604 : R 9155405 11633485 := joinSeg r603 (seg c604)
private theorem r605 : R 9155405 11637581 := joinSeg r604 (seg c605)
private theorem r606 : R 9155405 11641677 := joinSeg r605 (seg c606)
private theorem r607 : R 9155405 11645773 := joinSeg r606 (seg c607)
private theorem r608 : R 9155405 11649869 := joinSeg r607 (seg c608)
private theorem r609 : R 9155405 11653965 := joinSeg r608 (seg c609)
private theorem r610 : R 9155405 11658061 := joinSeg r609 (seg c610)
private theorem r611 : R 9155405 11662157 := joinSeg r610 (seg c611)
private theorem r612 : R 9155405 11666253 := joinSeg r611 (seg c612)
private theorem r613 : R 9155405 11670349 := joinSeg r612 (seg c613)
private theorem r614 : R 9155405 11674445 := joinSeg r613 (seg c614)
private theorem r615 : R 9155405 11678541 := joinSeg r614 (seg c615)
private theorem r616 : R 9155405 11682637 := joinSeg r615 (seg c616)
private theorem r617 : R 9155405 11686733 := joinSeg r616 (seg c617)
private theorem r618 : R 9155405 11690829 := joinSeg r617 (seg c618)
private theorem r619 : R 9155405 11694925 := joinSeg r618 (seg c619)
private theorem r620 : R 9155405 11699021 := joinSeg r619 (seg c620)
private theorem r621 : R 9155405 11703117 := joinSeg r620 (seg c621)
private theorem r622 : R 9155405 11707213 := joinSeg r621 (seg c622)
private theorem r623 : R 9155405 11711309 := joinSeg r622 (seg c623)
private theorem r624 : R 9155405 11715405 := joinSeg r623 (seg c624)
private theorem r625 : R 9155405 11719501 := joinSeg r624 (seg c625)
private theorem r626 : R 9155405 11723597 := joinSeg r625 (seg c626)
private theorem r627 : R 9155405 11727693 := joinSeg r626 (seg c627)
private theorem r628 : R 9155405 11731789 := joinSeg r627 (seg c628)
private theorem r629 : R 9155405 11735885 := joinSeg r628 (seg c629)
private theorem r630 : R 9155405 11739981 := joinSeg r629 (seg c630)
private theorem r631 : R 9155405 11744077 := joinSeg r630 (seg c631)
private theorem r632 : R 9155405 11748173 := joinSeg r631 (seg c632)
private theorem r633 : R 9155405 11752269 := joinSeg r632 (seg c633)
private theorem r634 : R 9155405 11756365 := joinSeg r633 (seg c634)
private theorem r635 : R 9155405 11760461 := joinSeg r634 (seg c635)
private theorem r636 : R 9155405 11764557 := joinSeg r635 (seg c636)
private theorem r637 : R 9155405 11768653 := joinSeg r636 (seg c637)
private theorem r638 : R 9155405 11772749 := joinSeg r637 (seg c638)
private theorem r639 : R 9155405 11776845 := joinSeg r638 (seg c639)
private theorem r640 : R 9155405 11780941 := joinSeg r639 (seg c640)
private theorem r641 : R 9155405 11785037 := joinSeg r640 (seg c641)
private theorem r642 : R 9155405 11789133 := joinSeg r641 (seg c642)
private theorem r643 : R 9155405 11793229 := joinSeg r642 (seg c643)
private theorem r644 : R 9155405 11797325 := joinSeg r643 (seg c644)
private theorem r645 : R 9155405 11801421 := joinSeg r644 (seg c645)
private theorem r646 : R 9155405 11805517 := joinSeg r645 (seg c646)
private theorem r647 : R 9155405 11809613 := joinSeg r646 (seg c647)
private theorem r648 : R 9155405 11813709 := joinSeg r647 (seg c648)
private theorem r649 : R 9155405 11817805 := joinSeg r648 (seg c649)
private theorem r650 : R 9155405 11821901 := joinSeg r649 (seg c650)
private theorem r651 : R 9155405 11825997 := joinSeg r650 (seg c651)
private theorem r652 : R 9155405 11830093 := joinSeg r651 (seg c652)
private theorem r653 : R 9155405 11834189 := joinSeg r652 (seg c653)
private theorem r654 : R 9155405 11838285 := joinSeg r653 (seg c654)
private theorem r655 : R 9155405 11842381 := joinSeg r654 (seg c655)
private theorem r656 : R 9155405 11846477 := joinSeg r655 (seg c656)
private theorem r657 : R 9155405 11850573 := joinSeg r656 (seg c657)
private theorem r658 : R 9155405 11854669 := joinSeg r657 (seg c658)
private theorem r659 : R 9155405 11858765 := joinSeg r658 (seg c659)
private theorem r660 : R 9155405 11862861 := joinSeg r659 (seg c660)
private theorem r661 : R 9155405 11866957 := joinSeg r660 (seg c661)
private theorem r662 : R 9155405 11871053 := joinSeg r661 (seg c662)
private theorem r663 : R 9155405 11875149 := joinSeg r662 (seg c663)
private theorem r664 : R 9155405 11879245 := joinSeg r663 (seg c664)
private theorem r665 : R 9155405 11883341 := joinSeg r664 (seg c665)
private theorem r666 : R 9155405 11887437 := joinSeg r665 (seg c666)
private theorem r667 : R 9155405 11891533 := joinSeg r666 (seg c667)
private theorem r668 : R 9155405 11895629 := joinSeg r667 (seg c668)
private theorem r669 : R 9155405 11899725 := joinSeg r668 (seg c669)
private theorem r670 : R 9155405 11903821 := joinSeg r669 (seg c670)
private theorem r671 : R 9155405 11907917 := joinSeg r670 (seg c671)
private theorem r672 : R 9155405 11912013 := joinSeg r671 (seg c672)
private theorem r673 : R 9155405 11916109 := joinSeg r672 (seg c673)
private theorem r674 : R 9155405 11920205 := joinSeg r673 (seg c674)
private theorem r675 : R 9155405 11924301 := joinSeg r674 (seg c675)
private theorem r676 : R 9155405 11928397 := joinSeg r675 (seg c676)
private theorem r677 : R 9155405 11932493 := joinSeg r676 (seg c677)
private theorem r678 : R 9155405 11936589 := joinSeg r677 (seg c678)
private theorem r679 : R 9155405 11940685 := joinSeg r678 (seg c679)
private theorem r680 : R 9155405 11944781 := joinSeg r679 (seg c680)
private theorem r681 : R 9155405 11948877 := joinSeg r680 (seg c681)
private theorem r682 : R 9155405 11952973 := joinSeg r681 (seg c682)
private theorem r683 : R 9155405 11957069 := joinSeg r682 (seg c683)
private theorem r684 : R 9155405 11961165 := joinSeg r683 (seg c684)
private theorem r685 : R 9155405 11965261 := joinSeg r684 (seg c685)
private theorem r686 : R 9155405 11969357 := joinSeg r685 (seg c686)
private theorem r687 : R 9155405 11973453 := joinSeg r686 (seg c687)
private theorem r688 : R 9155405 11977549 := joinSeg r687 (seg c688)
private theorem r689 : R 9155405 11981645 := joinSeg r688 (seg c689)
private theorem r690 : R 9155405 11985741 := joinSeg r689 (seg c690)
private theorem r691 : R 9155405 11989837 := joinSeg r690 (seg c691)
private theorem r692 : R 9155405 11993933 := joinSeg r691 (seg c692)
private theorem r693 : R 9155405 11998029 := joinSeg r692 (seg c693)
private theorem r694 : R 9155405 12002125 := joinSeg r693 (seg c694)
private theorem r695 : R 9155405 12006221 := joinSeg r694 (seg c695)
private theorem r696 : R 9155405 12010317 := joinSeg r695 (seg c696)
private theorem r697 : R 9155405 12014413 := joinSeg r696 (seg c697)
private theorem r698 : R 9155405 12018509 := joinSeg r697 (seg c698)
private theorem r699 : R 9155405 12022605 := joinSeg r698 (seg c699)
private theorem r700 : R 9155405 12026701 := joinSeg r699 (seg c700)
private theorem r701 : R 9155405 12030797 := joinSeg r700 (seg c701)
private theorem r702 : R 9155405 12034893 := joinSeg r701 (seg c702)
private theorem r703 : R 9155405 12038989 := joinSeg r702 (seg c703)
private theorem r704 : R 9155405 12043085 := joinSeg r703 (seg c704)
private theorem r705 : R 9155405 12047181 := joinSeg r704 (seg c705)
private theorem r706 : R 9155405 12051277 := joinSeg r705 (seg c706)
private theorem r707 : R 9155405 12055373 := joinSeg r706 (seg c707)
private theorem r708 : R 9155405 12059469 := joinSeg r707 (seg c708)
private theorem r709 : R 9155405 12063565 := joinSeg r708 (seg c709)
private theorem r710 : R 9155405 12067661 := joinSeg r709 (seg c710)
private theorem r711 : R 9155405 12071757 := joinSeg r710 (seg c711)
private theorem r712 : R 9155405 12075853 := joinSeg r711 (seg c712)
private theorem r713 : R 9155405 12079949 := joinSeg r712 (seg c713)
private theorem r714 : R 9155405 12084045 := joinSeg r713 (seg c714)
private theorem r715 : R 9155405 12088141 := joinSeg r714 (seg c715)
private theorem r716 : R 9155405 12092237 := joinSeg r715 (seg c716)
private theorem r717 : R 9155405 12096333 := joinSeg r716 (seg c717)
private theorem r718 : R 9155405 12100429 := joinSeg r717 (seg c718)
private theorem r719 : R 9155405 12104525 := joinSeg r718 (seg c719)
private theorem r720 : R 9155405 12108621 := joinSeg r719 (seg c720)
private theorem r721 : R 9155405 12112717 := joinSeg r720 (seg c721)
private theorem r722 : R 9155405 12116813 := joinSeg r721 (seg c722)
private theorem r723 : R 9155405 12120909 := joinSeg r722 (seg c723)
private theorem r724 : R 9155405 12125005 := joinSeg r723 (seg c724)
private theorem r725 : R 9155405 12129101 := joinSeg r724 (seg c725)
private theorem r726 : R 9155405 12133197 := joinSeg r725 (seg c726)
private theorem r727 : R 9155405 12137293 := joinSeg r726 (seg c727)
private theorem r728 : R 9155405 12141389 := joinSeg r727 (seg c728)
private theorem r729 : R 9155405 12145485 := joinSeg r728 (seg c729)
private theorem r730 : R 9155405 12149581 := joinSeg r729 (seg c730)
private theorem r731 : R 9155405 12153677 := joinSeg r730 (seg c731)
private theorem r732 : R 9155405 12157773 := joinSeg r731 (seg c732)
private theorem r733 : R 9155405 12161869 := joinSeg r732 (seg c733)
private theorem r734 : R 9155405 12165965 := joinSeg r733 (seg c734)
private theorem r735 : R 9155405 12170061 := joinSeg r734 (seg c735)
private theorem r736 : R 9155405 12174157 := joinSeg r735 (seg c736)
private theorem r737 : R 9155405 12178253 := joinSeg r736 (seg c737)
private theorem r738 : R 9155405 12182349 := joinSeg r737 (seg c738)
private theorem r739 : R 9155405 12186445 := joinSeg r738 (seg c739)
private theorem r740 : R 9155405 12190541 := joinSeg r739 (seg c740)
private theorem r741 : R 9155405 12194637 := joinSeg r740 (seg c741)
private theorem r742 : R 9155405 12198733 := joinSeg r741 (seg c742)
private theorem r743 : R 9155405 12202829 := joinSeg r742 (seg c743)
private theorem r744 : R 9155405 12206925 := joinSeg r743 (seg c744)
private theorem r745 : R 9155405 12211021 := joinSeg r744 (seg c745)
private theorem r746 : R 9155405 12215117 := joinSeg r745 (seg c746)
private theorem r747 : R 9155405 12219213 := joinSeg r746 (seg c747)
private theorem r748 : R 9155405 12223309 := joinSeg r747 (seg c748)
private theorem r749 : R 9155405 12227405 := joinSeg r748 (seg c749)
private theorem r750 : R 9155405 12231501 := joinSeg r749 (seg c750)
private theorem r751 : R 9155405 12235597 := joinSeg r750 (seg c751)
private theorem r752 : R 9155405 12239693 := joinSeg r751 (seg c752)
private theorem r753 : R 9155405 12243789 := joinSeg r752 (seg c753)
private theorem r754 : R 9155405 12247885 := joinSeg r753 (seg c754)
private theorem r755 : R 9155405 12251981 := joinSeg r754 (seg c755)
private theorem r756 : R 9155405 12256077 := joinSeg r755 (seg c756)
private theorem r757 : R 9155405 12260173 := joinSeg r756 (seg c757)
private theorem r758 : R 9155405 12264269 := joinSeg r757 (seg c758)
private theorem r759 : R 9155405 12268365 := joinSeg r758 (seg c759)
private theorem r760 : R 9155405 12272461 := joinSeg r759 (seg c760)
private theorem r761 : R 9155405 12276557 := joinSeg r760 (seg c761)
private theorem r762 : R 9155405 12280653 := joinSeg r761 (seg c762)
private theorem r763 : R 9155405 12284749 := joinSeg r762 (seg c763)
private theorem r764 : R 9155405 12288845 := joinSeg r763 (seg c764)
private theorem r765 : R 9155405 12292941 := joinSeg r764 (seg c765)
private theorem r766 : R 9155405 12297037 := joinSeg r765 (seg c766)
private theorem r767 : R 9155405 12301133 := joinSeg r766 (seg c767)
private theorem r768 : R 9155405 12305229 := joinSeg r767 (seg c768)
private theorem r769 : R 9155405 12309325 := joinSeg r768 (seg c769)
private theorem r770 : R 9155405 12313421 := joinSeg r769 (seg c770)
private theorem r771 : R 9155405 12317517 := joinSeg r770 (seg c771)
private theorem r772 : R 9155405 12321613 := joinSeg r771 (seg c772)
private theorem r773 : R 9155405 12325709 := joinSeg r772 (seg c773)
private theorem r774 : R 9155405 12329805 := joinSeg r773 (seg c774)
private theorem r775 : R 9155405 12333901 := joinSeg r774 (seg c775)
private theorem r776 : R 9155405 12337997 := joinSeg r775 (seg c776)
private theorem r777 : R 9155405 12342093 := joinSeg r776 (seg c777)
private theorem r778 : R 9155405 12346189 := joinSeg r777 (seg c778)
private theorem r779 : R 9155405 12350285 := joinSeg r778 (seg c779)
private theorem r780 : R 9155405 12354381 := joinSeg r779 (seg c780)
private theorem r781 : R 9155405 12358477 := joinSeg r780 (seg c781)
private theorem r782 : R 9155405 12362573 := joinSeg r781 (seg c782)
private theorem r783 : R 9155405 12366669 := joinSeg r782 (seg c783)
private theorem r784 : R 9155405 12370765 := joinSeg r783 (seg c784)
private theorem r785 : R 9155405 12374861 := joinSeg r784 (seg c785)
private theorem r786 : R 9155405 12378957 := joinSeg r785 (seg c786)
private theorem r787 : R 9155405 12383053 := joinSeg r786 (seg c787)
private theorem r788 : R 9155405 12387149 := joinSeg r787 (seg c788)
private theorem r789 : R 9155405 12391245 := joinSeg r788 (seg c789)
private theorem r790 : R 9155405 12395341 := joinSeg r789 (seg c790)
private theorem r791 : R 9155405 12399437 := joinSeg r790 (seg c791)
private theorem r792 : R 9155405 12403533 := joinSeg r791 (seg c792)
private theorem r793 : R 9155405 12407629 := joinSeg r792 (seg c793)
private theorem r794 : R 9155405 12411725 := joinSeg r793 (seg c794)
private theorem r795 : R 9155405 12415821 := joinSeg r794 (seg c795)
private theorem r796 : R 9155405 12419917 := joinSeg r795 (seg c796)
private theorem r797 : R 9155405 12424013 := joinSeg r796 (seg c797)
private theorem r798 : R 9155405 12428109 := joinSeg r797 (seg c798)
private theorem r799 : R 9155405 12432205 := joinSeg r798 (seg c799)
private theorem r800 : R 9155405 12436301 := joinSeg r799 (seg c800)
private theorem r801 : R 9155405 12440397 := joinSeg r800 (seg c801)
private theorem r802 : R 9155405 12444493 := joinSeg r801 (seg c802)
private theorem r803 : R 9155405 12448589 := joinSeg r802 (seg c803)
private theorem r804 : R 9155405 12452685 := joinSeg r803 (seg c804)
private theorem r805 : R 9155405 12456781 := joinSeg r804 (seg c805)
private theorem r806 : R 9155405 12460877 := joinSeg r805 (seg c806)
private theorem r807 : R 9155405 12464973 := joinSeg r806 (seg c807)
private theorem r808 : R 9155405 12469069 := joinSeg r807 (seg c808)
private theorem r809 : R 9155405 12473165 := joinSeg r808 (seg c809)
private theorem r810 : R 9155405 12477261 := joinSeg r809 (seg c810)
private theorem r811 : R 9155405 12481357 := joinSeg r810 (seg c811)
private theorem r812 : R 9155405 12485453 := joinSeg r811 (seg c812)
private theorem r813 : R 9155405 12489549 := joinSeg r812 (seg c813)
private theorem r814 : R 9155405 12493645 := joinSeg r813 (seg c814)
private theorem r815 : R 9155405 12497741 := joinSeg r814 (seg c815)
private theorem r816 : R 9155405 12501837 := joinSeg r815 (seg c816)

theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1.H4 :=
  fun i lo hi => r816 i lo (by omega)
