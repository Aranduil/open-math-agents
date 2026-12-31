import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
import Mathlib

-- Credit: @benfavre
-- Kernel evaluation of the prime index over the whole block range, in 4096-wide
-- blocks joined by block_sound. Idiom follows the sibling range proofs.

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

private theorem c0 : B 3932692 12 = true := by decide +kernel
private theorem c1 : B 3936788 12 = true := by decide +kernel
private theorem c2 : B 3940884 12 = true := by decide +kernel
private theorem c3 : B 3944980 12 = true := by decide +kernel
private theorem c4 : B 3949076 12 = true := by decide +kernel
private theorem c5 : B 3953172 12 = true := by decide +kernel
private theorem c6 : B 3957268 12 = true := by decide +kernel
private theorem c7 : B 3961364 12 = true := by decide +kernel
private theorem c8 : B 3965460 12 = true := by decide +kernel
private theorem c9 : B 3969556 12 = true := by decide +kernel
private theorem c10 : B 3973652 12 = true := by decide +kernel
private theorem c11 : B 3977748 12 = true := by decide +kernel
private theorem c12 : B 3981844 12 = true := by decide +kernel
private theorem c13 : B 3985940 12 = true := by decide +kernel
private theorem c14 : B 3990036 12 = true := by decide +kernel
private theorem c15 : B 3994132 12 = true := by decide +kernel
private theorem c16 : B 3998228 12 = true := by decide +kernel
private theorem c17 : B 4002324 12 = true := by decide +kernel
private theorem c18 : B 4006420 12 = true := by decide +kernel
private theorem c19 : B 4010516 12 = true := by decide +kernel
private theorem c20 : B 4014612 12 = true := by decide +kernel
private theorem c21 : B 4018708 12 = true := by decide +kernel
private theorem c22 : B 4022804 12 = true := by decide +kernel
private theorem c23 : B 4026900 12 = true := by decide +kernel
private theorem c24 : B 4030996 12 = true := by decide +kernel
private theorem c25 : B 4035092 12 = true := by decide +kernel
private theorem c26 : B 4039188 12 = true := by decide +kernel
private theorem c27 : B 4043284 12 = true := by decide +kernel
private theorem c28 : B 4047380 12 = true := by decide +kernel
private theorem c29 : B 4051476 12 = true := by decide +kernel
private theorem c30 : B 4055572 12 = true := by decide +kernel
private theorem c31 : B 4059668 12 = true := by decide +kernel
private theorem c32 : B 4063764 12 = true := by decide +kernel
private theorem c33 : B 4067860 12 = true := by decide +kernel
private theorem c34 : B 4071956 12 = true := by decide +kernel
private theorem c35 : B 4076052 12 = true := by decide +kernel
private theorem c36 : B 4080148 12 = true := by decide +kernel
private theorem c37 : B 4084244 12 = true := by decide +kernel
private theorem c38 : B 4088340 12 = true := by decide +kernel
private theorem c39 : B 4092436 12 = true := by decide +kernel
private theorem c40 : B 4096532 12 = true := by decide +kernel
private theorem c41 : B 4100628 12 = true := by decide +kernel
private theorem c42 : B 4104724 12 = true := by decide +kernel
private theorem c43 : B 4108820 12 = true := by decide +kernel
private theorem c44 : B 4112916 12 = true := by decide +kernel
private theorem c45 : B 4117012 12 = true := by decide +kernel
private theorem c46 : B 4121108 12 = true := by decide +kernel
private theorem c47 : B 4125204 12 = true := by decide +kernel
private theorem c48 : B 4129300 12 = true := by decide +kernel
private theorem c49 : B 4133396 12 = true := by decide +kernel
private theorem c50 : B 4137492 12 = true := by decide +kernel
private theorem c51 : B 4141588 12 = true := by decide +kernel
private theorem c52 : B 4145684 12 = true := by decide +kernel
private theorem c53 : B 4149780 12 = true := by decide +kernel
private theorem c54 : B 4153876 12 = true := by decide +kernel
private theorem c55 : B 4157972 12 = true := by decide +kernel
private theorem c56 : B 4162068 12 = true := by decide +kernel
private theorem c57 : B 4166164 12 = true := by decide +kernel
private theorem c58 : B 4170260 12 = true := by decide +kernel
private theorem c59 : B 4174356 12 = true := by decide +kernel
private theorem c60 : B 4178452 12 = true := by decide +kernel
private theorem c61 : B 4182548 12 = true := by decide +kernel
private theorem c62 : B 4186644 12 = true := by decide +kernel
private theorem c63 : B 4190740 12 = true := by decide +kernel
private theorem c64 : B 4194836 12 = true := by decide +kernel
private theorem c65 : B 4198932 12 = true := by decide +kernel
private theorem c66 : B 4203028 12 = true := by decide +kernel
private theorem c67 : B 4207124 12 = true := by decide +kernel
private theorem c68 : B 4211220 12 = true := by decide +kernel
private theorem c69 : B 4215316 12 = true := by decide +kernel
private theorem c70 : B 4219412 12 = true := by decide +kernel
private theorem c71 : B 4223508 12 = true := by decide +kernel
private theorem c72 : B 4227604 12 = true := by decide +kernel
private theorem c73 : B 4231700 12 = true := by decide +kernel
private theorem c74 : B 4235796 12 = true := by decide +kernel
private theorem c75 : B 4239892 12 = true := by decide +kernel
private theorem c76 : B 4243988 12 = true := by decide +kernel
private theorem c77 : B 4248084 12 = true := by decide +kernel
private theorem c78 : B 4252180 12 = true := by decide +kernel
private theorem c79 : B 4256276 12 = true := by decide +kernel
private theorem c80 : B 4260372 12 = true := by decide +kernel
private theorem c81 : B 4264468 12 = true := by decide +kernel
private theorem c82 : B 4268564 12 = true := by decide +kernel
private theorem c83 : B 4272660 12 = true := by decide +kernel
private theorem c84 : B 4276756 12 = true := by decide +kernel
private theorem c85 : B 4280852 12 = true := by decide +kernel
private theorem c86 : B 4284948 12 = true := by decide +kernel
private theorem c87 : B 4289044 12 = true := by decide +kernel
private theorem c88 : B 4293140 12 = true := by decide +kernel
private theorem c89 : B 4297236 12 = true := by decide +kernel
private theorem c90 : B 4301332 12 = true := by decide +kernel
private theorem c91 : B 4305428 12 = true := by decide +kernel
private theorem c92 : B 4309524 12 = true := by decide +kernel
private theorem c93 : B 4313620 12 = true := by decide +kernel
private theorem c94 : B 4317716 12 = true := by decide +kernel
private theorem c95 : B 4321812 12 = true := by decide +kernel
private theorem c96 : B 4325908 12 = true := by decide +kernel
private theorem c97 : B 4330004 12 = true := by decide +kernel
private theorem c98 : B 4334100 12 = true := by decide +kernel
private theorem c99 : B 4338196 12 = true := by decide +kernel
private theorem c100 : B 4342292 12 = true := by decide +kernel
private theorem c101 : B 4346388 12 = true := by decide +kernel
private theorem c102 : B 4350484 12 = true := by decide +kernel
private theorem c103 : B 4354580 12 = true := by decide +kernel
private theorem c104 : B 4358676 12 = true := by decide +kernel
private theorem c105 : B 4362772 12 = true := by decide +kernel
private theorem c106 : B 4366868 12 = true := by decide +kernel
private theorem c107 : B 4370964 12 = true := by decide +kernel
private theorem c108 : B 4375060 12 = true := by decide +kernel
private theorem c109 : B 4379156 12 = true := by decide +kernel
private theorem c110 : B 4383252 12 = true := by decide +kernel
private theorem c111 : B 4387348 12 = true := by decide +kernel
private theorem c112 : B 4391444 12 = true := by decide +kernel
private theorem c113 : B 4395540 12 = true := by decide +kernel
private theorem c114 : B 4399636 12 = true := by decide +kernel
private theorem c115 : B 4403732 12 = true := by decide +kernel
private theorem c116 : B 4407828 12 = true := by decide +kernel
private theorem c117 : B 4411924 12 = true := by decide +kernel
private theorem c118 : B 4416020 12 = true := by decide +kernel
private theorem c119 : B 4420116 12 = true := by decide +kernel
private theorem c120 : B 4424212 12 = true := by decide +kernel
private theorem c121 : B 4428308 12 = true := by decide +kernel
private theorem c122 : B 4432404 12 = true := by decide +kernel
private theorem c123 : B 4436500 12 = true := by decide +kernel
private theorem c124 : B 4440596 12 = true := by decide +kernel
private theorem c125 : B 4444692 12 = true := by decide +kernel
private theorem c126 : B 4448788 12 = true := by decide +kernel
private theorem c127 : B 4452884 12 = true := by decide +kernel
private theorem c128 : B 4456980 12 = true := by decide +kernel
private theorem c129 : B 4461076 12 = true := by decide +kernel
private theorem c130 : B 4465172 12 = true := by decide +kernel
private theorem c131 : B 4469268 12 = true := by decide +kernel
private theorem c132 : B 4473364 12 = true := by decide +kernel
private theorem c133 : B 4477460 12 = true := by decide +kernel
private theorem c134 : B 4481556 12 = true := by decide +kernel
private theorem c135 : B 4485652 12 = true := by decide +kernel
private theorem c136 : B 4489748 12 = true := by decide +kernel
private theorem c137 : B 4493844 12 = true := by decide +kernel
private theorem c138 : B 4497940 12 = true := by decide +kernel
private theorem c139 : B 4502036 12 = true := by decide +kernel
private theorem c140 : B 4506132 12 = true := by decide +kernel
private theorem c141 : B 4510228 12 = true := by decide +kernel
private theorem c142 : B 4514324 12 = true := by decide +kernel
private theorem c143 : B 4518420 12 = true := by decide +kernel
private theorem c144 : B 4522516 12 = true := by decide +kernel
private theorem c145 : B 4526612 12 = true := by decide +kernel
private theorem c146 : B 4530708 12 = true := by decide +kernel
private theorem c147 : B 4534804 12 = true := by decide +kernel
private theorem c148 : B 4538900 12 = true := by decide +kernel
private theorem c149 : B 4542996 12 = true := by decide +kernel
private theorem c150 : B 4547092 12 = true := by decide +kernel
private theorem c151 : B 4551188 12 = true := by decide +kernel
private theorem c152 : B 4555284 12 = true := by decide +kernel
private theorem c153 : B 4559380 12 = true := by decide +kernel
private theorem c154 : B 4563476 12 = true := by decide +kernel
private theorem c155 : B 4567572 12 = true := by decide +kernel
private theorem c156 : B 4571668 12 = true := by decide +kernel
private theorem c157 : B 4575764 12 = true := by decide +kernel
private theorem c158 : B 4579860 12 = true := by decide +kernel
private theorem c159 : B 4583956 12 = true := by decide +kernel
private theorem c160 : B 4588052 12 = true := by decide +kernel
private theorem c161 : B 4592148 12 = true := by decide +kernel
private theorem c162 : B 4596244 12 = true := by decide +kernel
private theorem c163 : B 4600340 12 = true := by decide +kernel
private theorem c164 : B 4604436 12 = true := by decide +kernel
private theorem c165 : B 4608532 12 = true := by decide +kernel
private theorem c166 : B 4612628 12 = true := by decide +kernel
private theorem c167 : B 4616724 12 = true := by decide +kernel
private theorem c168 : B 4620820 12 = true := by decide +kernel
private theorem c169 : B 4624916 12 = true := by decide +kernel
private theorem c170 : B 4629012 12 = true := by decide +kernel
private theorem c171 : B 4633108 12 = true := by decide +kernel
private theorem c172 : B 4637204 12 = true := by decide +kernel
private theorem c173 : B 4641300 12 = true := by decide +kernel
private theorem c174 : B 4645396 12 = true := by decide +kernel
private theorem c175 : B 4649492 12 = true := by decide +kernel
private theorem c176 : B 4653588 12 = true := by decide +kernel
private theorem c177 : B 4657684 12 = true := by decide +kernel
private theorem c178 : B 4661780 12 = true := by decide +kernel
private theorem c179 : B 4665876 12 = true := by decide +kernel
private theorem c180 : B 4669972 12 = true := by decide +kernel
private theorem c181 : B 4674068 12 = true := by decide +kernel
private theorem c182 : B 4678164 12 = true := by decide +kernel
private theorem c183 : B 4682260 12 = true := by decide +kernel
private theorem c184 : B 4686356 12 = true := by decide +kernel
private theorem c185 : B 4690452 12 = true := by decide +kernel
private theorem c186 : B 4694548 12 = true := by decide +kernel
private theorem c187 : B 4698644 12 = true := by decide +kernel
private theorem c188 : B 4702740 12 = true := by decide +kernel
private theorem c189 : B 4706836 12 = true := by decide +kernel
private theorem c190 : B 4710932 12 = true := by decide +kernel
private theorem c191 : B 4715028 12 = true := by decide +kernel
private theorem c192 : B 4719124 12 = true := by decide +kernel
private theorem c193 : B 4723220 12 = true := by decide +kernel
private theorem c194 : B 4727316 12 = true := by decide +kernel
private theorem c195 : B 4731412 12 = true := by decide +kernel
private theorem c196 : B 4735508 12 = true := by decide +kernel
private theorem c197 : B 4739604 12 = true := by decide +kernel
private theorem c198 : B 4743700 12 = true := by decide +kernel
private theorem c199 : B 4747796 12 = true := by decide +kernel
private theorem c200 : B 4751892 12 = true := by decide +kernel
private theorem c201 : B 4755988 12 = true := by decide +kernel
private theorem c202 : B 4760084 12 = true := by decide +kernel
private theorem c203 : B 4764180 12 = true := by decide +kernel
private theorem c204 : B 4768276 12 = true := by decide +kernel
private theorem c205 : B 4772372 12 = true := by decide +kernel
private theorem c206 : B 4776468 12 = true := by decide +kernel
private theorem c207 : B 4780564 12 = true := by decide +kernel
private theorem c208 : B 4784660 12 = true := by decide +kernel
private theorem c209 : B 4788756 12 = true := by decide +kernel
private theorem c210 : B 4792852 12 = true := by decide +kernel
private theorem c211 : B 4796948 12 = true := by decide +kernel
private theorem c212 : B 4801044 12 = true := by decide +kernel
private theorem c213 : B 4805140 12 = true := by decide +kernel
private theorem c214 : B 4809236 12 = true := by decide +kernel
private theorem c215 : B 4813332 12 = true := by decide +kernel
private theorem c216 : B 4817428 12 = true := by decide +kernel
private theorem c217 : B 4821524 12 = true := by decide +kernel
private theorem c218 : B 4825620 12 = true := by decide +kernel
private theorem c219 : B 4829716 12 = true := by decide +kernel
private theorem c220 : B 4833812 12 = true := by decide +kernel
private theorem c221 : B 4837908 12 = true := by decide +kernel
private theorem c222 : B 4842004 12 = true := by decide +kernel
private theorem c223 : B 4846100 12 = true := by decide +kernel
private theorem c224 : B 4850196 12 = true := by decide +kernel
private theorem c225 : B 4854292 12 = true := by decide +kernel
private theorem c226 : B 4858388 12 = true := by decide +kernel
private theorem c227 : B 4862484 12 = true := by decide +kernel
private theorem c228 : B 4866580 12 = true := by decide +kernel
private theorem c229 : B 4870676 12 = true := by decide +kernel
private theorem c230 : B 4874772 12 = true := by decide +kernel
private theorem c231 : B 4878868 12 = true := by decide +kernel
private theorem c232 : B 4882964 12 = true := by decide +kernel
private theorem c233 : B 4887060 12 = true := by decide +kernel
private theorem c234 : B 4891156 12 = true := by decide +kernel
private theorem c235 : B 4895252 12 = true := by decide +kernel
private theorem c236 : B 4899348 12 = true := by decide +kernel
private theorem c237 : B 4903444 12 = true := by decide +kernel
private theorem c238 : B 4907540 12 = true := by decide +kernel
private theorem c239 : B 4911636 12 = true := by decide +kernel
private theorem c240 : B 4915732 12 = true := by decide +kernel
private theorem c241 : B 4919828 12 = true := by decide +kernel
private theorem c242 : B 4923924 12 = true := by decide +kernel
private theorem c243 : B 4928020 12 = true := by decide +kernel
private theorem c244 : B 4932116 12 = true := by decide +kernel
private theorem c245 : B 4936212 12 = true := by decide +kernel
private theorem c246 : B 4940308 12 = true := by decide +kernel
private theorem c247 : B 4944404 12 = true := by decide +kernel
private theorem c248 : B 4948500 12 = true := by decide +kernel
private theorem c249 : B 4952596 12 = true := by decide +kernel
private theorem c250 : B 4956692 12 = true := by decide +kernel
private theorem c251 : B 4960788 12 = true := by decide +kernel
private theorem c252 : B 4964884 12 = true := by decide +kernel
private theorem c253 : B 4968980 12 = true := by decide +kernel
private theorem c254 : B 4973076 12 = true := by decide +kernel
private theorem c255 : B 4977172 12 = true := by decide +kernel
private theorem c256 : B 4981268 12 = true := by decide +kernel
private theorem c257 : B 4985364 12 = true := by decide +kernel
private theorem c258 : B 4989460 12 = true := by decide +kernel
private theorem c259 : B 4993556 12 = true := by decide +kernel
private theorem c260 : B 4997652 12 = true := by decide +kernel
private theorem c261 : B 5001748 12 = true := by decide +kernel
private theorem c262 : B 5005844 12 = true := by decide +kernel
private theorem c263 : B 5009940 12 = true := by decide +kernel
private theorem c264 : B 5014036 12 = true := by decide +kernel
private theorem c265 : B 5018132 12 = true := by decide +kernel
private theorem c266 : B 5022228 12 = true := by decide +kernel
private theorem c267 : B 5026324 12 = true := by decide +kernel
private theorem c268 : B 5030420 12 = true := by decide +kernel
private theorem c269 : B 5034516 12 = true := by decide +kernel
private theorem c270 : B 5038612 12 = true := by decide +kernel
private theorem c271 : B 5042708 12 = true := by decide +kernel
private theorem c272 : B 5046804 12 = true := by decide +kernel
private theorem c273 : B 5050900 12 = true := by decide +kernel
private theorem c274 : B 5054996 12 = true := by decide +kernel
private theorem c275 : B 5059092 12 = true := by decide +kernel
private theorem c276 : B 5063188 12 = true := by decide +kernel
private theorem c277 : B 5067284 12 = true := by decide +kernel
private theorem c278 : B 5071380 12 = true := by decide +kernel
private theorem c279 : B 5075476 12 = true := by decide +kernel
private theorem c280 : B 5079572 12 = true := by decide +kernel
private theorem c281 : B 5083668 12 = true := by decide +kernel
private theorem c282 : B 5087764 12 = true := by decide +kernel
private theorem c283 : B 5091860 12 = true := by decide +kernel
private theorem c284 : B 5095956 12 = true := by decide +kernel
private theorem c285 : B 5100052 12 = true := by decide +kernel
private theorem c286 : B 5104148 12 = true := by decide +kernel
private theorem c287 : B 5108244 12 = true := by decide +kernel
private theorem c288 : B 5112340 12 = true := by decide +kernel
private theorem c289 : B 5116436 12 = true := by decide +kernel
private theorem c290 : B 5120532 12 = true := by decide +kernel
private theorem c291 : B 5124628 12 = true := by decide +kernel
private theorem c292 : B 5128724 12 = true := by decide +kernel
private theorem c293 : B 5132820 12 = true := by decide +kernel
private theorem c294 : B 5136916 12 = true := by decide +kernel
private theorem c295 : B 5141012 12 = true := by decide +kernel
private theorem c296 : B 5145108 12 = true := by decide +kernel
private theorem c297 : B 5149204 12 = true := by decide +kernel
private theorem c298 : B 5153300 12 = true := by decide +kernel
private theorem c299 : B 5157396 12 = true := by decide +kernel
private theorem c300 : B 5161492 12 = true := by decide +kernel
private theorem c301 : B 5165588 12 = true := by decide +kernel
private theorem c302 : B 5169684 12 = true := by decide +kernel
private theorem c303 : B 5173780 12 = true := by decide +kernel
private theorem c304 : B 5177876 12 = true := by decide +kernel
private theorem c305 : B 5181972 12 = true := by decide +kernel
private theorem c306 : B 5186068 12 = true := by decide +kernel
private theorem c307 : B 5190164 12 = true := by decide +kernel
private theorem c308 : B 5194260 12 = true := by decide +kernel
private theorem c309 : B 5198356 12 = true := by decide +kernel
private theorem c310 : B 5202452 12 = true := by decide +kernel
private theorem c311 : B 5206548 12 = true := by decide +kernel
private theorem c312 : B 5210644 12 = true := by decide +kernel
private theorem c313 : B 5214740 12 = true := by decide +kernel
private theorem c314 : B 5218836 12 = true := by decide +kernel
private theorem c315 : B 5222932 12 = true := by decide +kernel
private theorem c316 : B 5227028 12 = true := by decide +kernel
private theorem c317 : B 5231124 12 = true := by decide +kernel
private theorem c318 : B 5235220 12 = true := by decide +kernel
private theorem c319 : B 5239316 12 = true := by decide +kernel
private theorem c320 : B 5243412 12 = true := by decide +kernel
private theorem c321 : B 5247508 12 = true := by decide +kernel
private theorem c322 : B 5251604 12 = true := by decide +kernel
private theorem c323 : B 5255700 12 = true := by decide +kernel
private theorem c324 : B 5259796 12 = true := by decide +kernel
private theorem c325 : B 5263892 12 = true := by decide +kernel
private theorem c326 : B 5267988 12 = true := by decide +kernel
private theorem c327 : B 5272084 12 = true := by decide +kernel
private theorem c328 : B 5276180 12 = true := by decide +kernel
private theorem c329 : B 5280276 12 = true := by decide +kernel
private theorem c330 : B 5284372 12 = true := by decide +kernel
private theorem c331 : B 5288468 12 = true := by decide +kernel
private theorem c332 : B 5292564 12 = true := by decide +kernel
private theorem c333 : B 5296660 12 = true := by decide +kernel
private theorem c334 : B 5300756 12 = true := by decide +kernel
private theorem c335 : B 5304852 12 = true := by decide +kernel
private theorem c336 : B 5308948 12 = true := by decide +kernel
private theorem c337 : B 5313044 12 = true := by decide +kernel
private theorem c338 : B 5317140 12 = true := by decide +kernel
private theorem c339 : B 5321236 12 = true := by decide +kernel
private theorem c340 : B 5325332 12 = true := by decide +kernel
private theorem c341 : B 5329428 12 = true := by decide +kernel
private theorem c342 : B 5333524 12 = true := by decide +kernel
private theorem c343 : B 5337620 12 = true := by decide +kernel
private theorem c344 : B 5341716 12 = true := by decide +kernel
private theorem c345 : B 5345812 12 = true := by decide +kernel
private theorem c346 : B 5349908 12 = true := by decide +kernel
private theorem c347 : B 5354004 12 = true := by decide +kernel
private theorem c348 : B 5358100 12 = true := by decide +kernel
private theorem c349 : B 5362196 12 = true := by decide +kernel
private theorem c350 : B 5366292 12 = true := by decide +kernel
private theorem c351 : B 5370388 12 = true := by decide +kernel
private theorem c352 : B 5374484 12 = true := by decide +kernel
private theorem c353 : B 5378580 12 = true := by decide +kernel
private theorem c354 : B 5382676 12 = true := by decide +kernel
private theorem c355 : B 5386772 12 = true := by decide +kernel
private theorem c356 : B 5390868 12 = true := by decide +kernel
private theorem c357 : B 5394964 12 = true := by decide +kernel
private theorem c358 : B 5399060 12 = true := by decide +kernel
private theorem c359 : B 5403156 12 = true := by decide +kernel
private theorem c360 : B 5407252 12 = true := by decide +kernel
private theorem c361 : B 5411348 12 = true := by decide +kernel
private theorem c362 : B 5415444 12 = true := by decide +kernel
private theorem c363 : B 5419540 12 = true := by decide +kernel
private theorem c364 : B 5423636 12 = true := by decide +kernel
private theorem c365 : B 5427732 12 = true := by decide +kernel
private theorem c366 : B 5431828 12 = true := by decide +kernel
private theorem c367 : B 5435924 12 = true := by decide +kernel
private theorem c368 : B 5440020 12 = true := by decide +kernel
private theorem c369 : B 5444116 12 = true := by decide +kernel
private theorem c370 : B 5448212 12 = true := by decide +kernel
private theorem c371 : B 5452308 12 = true := by decide +kernel
private theorem c372 : B 5456404 12 = true := by decide +kernel
private theorem c373 : B 5460500 12 = true := by decide +kernel
private theorem c374 : B 5464596 12 = true := by decide +kernel
private theorem c375 : B 5468692 12 = true := by decide +kernel
private theorem c376 : B 5472788 12 = true := by decide +kernel
private theorem c377 : B 5476884 12 = true := by decide +kernel
private theorem c378 : B 5480980 12 = true := by decide +kernel
private theorem c379 : B 5485076 12 = true := by decide +kernel
private theorem c380 : B 5489172 12 = true := by decide +kernel
private theorem c381 : B 5493268 12 = true := by decide +kernel
private theorem c382 : B 5497364 12 = true := by decide +kernel
private theorem c383 : B 5501460 12 = true := by decide +kernel
private theorem c384 : B 5505556 12 = true := by decide +kernel
private theorem c385 : B 5509652 12 = true := by decide +kernel
private theorem c386 : B 5513748 12 = true := by decide +kernel
private theorem c387 : B 5517844 12 = true := by decide +kernel
private theorem c388 : B 5521940 12 = true := by decide +kernel
private theorem c389 : B 5526036 12 = true := by decide +kernel
private theorem c390 : B 5530132 12 = true := by decide +kernel
private theorem c391 : B 5534228 12 = true := by decide +kernel
private theorem c392 : B 5538324 12 = true := by decide +kernel
private theorem c393 : B 5542420 12 = true := by decide +kernel
private theorem c394 : B 5546516 12 = true := by decide +kernel
private theorem c395 : B 5550612 12 = true := by decide +kernel
private theorem c396 : B 5554708 12 = true := by decide +kernel
private theorem c397 : B 5558804 12 = true := by decide +kernel
private theorem c398 : B 5562900 12 = true := by decide +kernel
private theorem c399 : B 5566996 12 = true := by decide +kernel
private theorem c400 : B 5571092 12 = true := by decide +kernel
private theorem c401 : B 5575188 12 = true := by decide +kernel
private theorem c402 : B 5579284 12 = true := by decide +kernel
private theorem c403 : B 5583380 12 = true := by decide +kernel
private theorem c404 : B 5587476 12 = true := by decide +kernel
private theorem c405 : B 5591572 12 = true := by decide +kernel
private theorem c406 : B 5595668 12 = true := by decide +kernel
private theorem c407 : B 5599764 12 = true := by decide +kernel
private theorem c408 : B 5603860 12 = true := by decide +kernel
private theorem c409 : B 5607956 12 = true := by decide +kernel
private theorem c410 : B 5612052 12 = true := by decide +kernel
private theorem c411 : B 5616148 12 = true := by decide +kernel
private theorem c412 : B 5620244 12 = true := by decide +kernel
private theorem c413 : B 5624340 12 = true := by decide +kernel
private theorem c414 : B 5628436 12 = true := by decide +kernel
private theorem c415 : B 5632532 12 = true := by decide +kernel
private theorem c416 : B 5636628 12 = true := by decide +kernel
private theorem c417 : B 5640724 12 = true := by decide +kernel
private theorem c418 : B 5644820 12 = true := by decide +kernel
private theorem c419 : B 5648916 12 = true := by decide +kernel
private theorem c420 : B 5653012 12 = true := by decide +kernel
private theorem c421 : B 5657108 12 = true := by decide +kernel
private theorem c422 : B 5661204 12 = true := by decide +kernel
private theorem c423 : B 5665300 12 = true := by decide +kernel
private theorem c424 : B 5669396 12 = true := by decide +kernel
private theorem c425 : B 5673492 12 = true := by decide +kernel
private theorem c426 : B 5677588 12 = true := by decide +kernel
private theorem c427 : B 5681684 12 = true := by decide +kernel
private theorem c428 : B 5685780 12 = true := by decide +kernel
private theorem c429 : B 5689876 12 = true := by decide +kernel
private theorem c430 : B 5693972 12 = true := by decide +kernel
private theorem c431 : B 5698068 12 = true := by decide +kernel
private theorem c432 : B 5702164 12 = true := by decide +kernel
private theorem c433 : B 5706260 12 = true := by decide +kernel
private theorem c434 : B 5710356 12 = true := by decide +kernel
private theorem c435 : B 5714452 12 = true := by decide +kernel
private theorem c436 : B 5718548 12 = true := by decide +kernel
private theorem c437 : B 5722644 12 = true := by decide +kernel
private theorem c438 : B 5726740 12 = true := by decide +kernel
private theorem c439 : B 5730836 12 = true := by decide +kernel
private theorem c440 : B 5734932 12 = true := by decide +kernel
private theorem c441 : B 5739028 12 = true := by decide +kernel
private theorem c442 : B 5743124 12 = true := by decide +kernel
private theorem c443 : B 5747220 12 = true := by decide +kernel
private theorem c444 : B 5751316 12 = true := by decide +kernel
private theorem c445 : B 5755412 12 = true := by decide +kernel
private theorem c446 : B 5759508 12 = true := by decide +kernel
private theorem c447 : B 5763604 12 = true := by decide +kernel
private theorem c448 : B 5767700 12 = true := by decide +kernel
private theorem c449 : B 5771796 12 = true := by decide +kernel
private theorem c450 : B 5775892 12 = true := by decide +kernel
private theorem c451 : B 5779988 12 = true := by decide +kernel
private theorem c452 : B 5784084 12 = true := by decide +kernel
private theorem c453 : B 5788180 12 = true := by decide +kernel
private theorem c454 : B 5792276 12 = true := by decide +kernel
private theorem c455 : B 5796372 12 = true := by decide +kernel
private theorem c456 : B 5800468 12 = true := by decide +kernel
private theorem c457 : B 5804564 12 = true := by decide +kernel
private theorem c458 : B 5808660 12 = true := by decide +kernel
private theorem c459 : B 5812756 12 = true := by decide +kernel
private theorem c460 : B 5816852 12 = true := by decide +kernel
private theorem c461 : B 5820948 12 = true := by decide +kernel
private theorem c462 : B 5825044 12 = true := by decide +kernel
private theorem c463 : B 5829140 12 = true := by decide +kernel
private theorem c464 : B 5833236 12 = true := by decide +kernel
private theorem c465 : B 5837332 12 = true := by decide +kernel
private theorem c466 : B 5841428 12 = true := by decide +kernel
private theorem c467 : B 5845524 12 = true := by decide +kernel
private theorem c468 : B 5849620 12 = true := by decide +kernel
private theorem c469 : B 5853716 12 = true := by decide +kernel
private theorem c470 : B 5857812 12 = true := by decide +kernel
private theorem c471 : B 5861908 12 = true := by decide +kernel
private theorem c472 : B 5866004 12 = true := by decide +kernel
private theorem c473 : B 5870100 12 = true := by decide +kernel
private theorem c474 : B 5874196 12 = true := by decide +kernel
private theorem c475 : B 5878292 12 = true := by decide +kernel
private theorem c476 : B 5882388 12 = true := by decide +kernel
private theorem c477 : B 5886484 12 = true := by decide +kernel
private theorem c478 : B 5890580 12 = true := by decide +kernel
private theorem c479 : B 5894676 12 = true := by decide +kernel
private theorem c480 : B 5898772 12 = true := by decide +kernel
private theorem c481 : B 5902868 12 = true := by decide +kernel
private theorem c482 : B 5906964 12 = true := by decide +kernel
private theorem c483 : B 5911060 12 = true := by decide +kernel
private theorem c484 : B 5915156 12 = true := by decide +kernel
private theorem c485 : B 5919252 12 = true := by decide +kernel
private theorem c486 : B 5923348 12 = true := by decide +kernel
private theorem c487 : B 5927444 12 = true := by decide +kernel
private theorem c488 : B 5931540 12 = true := by decide +kernel
private theorem c489 : B 5935636 12 = true := by decide +kernel
private theorem c490 : B 5939732 12 = true := by decide +kernel
private theorem c491 : B 5943828 12 = true := by decide +kernel
private theorem c492 : B 5947924 12 = true := by decide +kernel
private theorem c493 : B 5952020 12 = true := by decide +kernel
private theorem c494 : B 5956116 12 = true := by decide +kernel
private theorem c495 : B 5960212 12 = true := by decide +kernel
private theorem c496 : B 5964308 12 = true := by decide +kernel
private theorem c497 : B 5968404 12 = true := by decide +kernel
private theorem c498 : B 5972500 12 = true := by decide +kernel
private theorem c499 : B 5976596 12 = true := by decide +kernel
private theorem c500 : B 5980692 12 = true := by decide +kernel
private theorem c501 : B 5984788 12 = true := by decide +kernel
private theorem c502 : B 5988884 12 = true := by decide +kernel
private theorem c503 : B 5992980 12 = true := by decide +kernel
private theorem c504 : B 5997076 12 = true := by decide +kernel
private theorem c505 : B 6001172 12 = true := by decide +kernel
private theorem c506 : B 6005268 12 = true := by decide +kernel
private theorem c507 : B 6009364 12 = true := by decide +kernel
private theorem c508 : B 6013460 12 = true := by decide +kernel
private theorem c509 : B 6017556 12 = true := by decide +kernel
private theorem c510 : B 6021652 12 = true := by decide +kernel
private theorem c511 : B 6025748 12 = true := by decide +kernel
private theorem c512 : B 6029844 12 = true := by decide +kernel
private theorem c513 : B 6033940 12 = true := by decide +kernel
private theorem c514 : B 6038036 12 = true := by decide +kernel
private theorem c515 : B 6042132 12 = true := by decide +kernel
private theorem c516 : B 6046228 12 = true := by decide +kernel
private theorem c517 : B 6050324 12 = true := by decide +kernel
private theorem c518 : B 6054420 12 = true := by decide +kernel
private theorem c519 : B 6058516 12 = true := by decide +kernel
private theorem c520 : B 6062612 12 = true := by decide +kernel
private theorem c521 : B 6066708 12 = true := by decide +kernel
private theorem c522 : B 6070804 12 = true := by decide +kernel
private theorem c523 : B 6074900 12 = true := by decide +kernel
private theorem c524 : B 6078996 12 = true := by decide +kernel
private theorem c525 : B 6083092 12 = true := by decide +kernel
private theorem c526 : B 6087188 12 = true := by decide +kernel
private theorem c527 : B 6091284 12 = true := by decide +kernel
private theorem c528 : B 6095380 12 = true := by decide +kernel
private theorem c529 : B 6099476 12 = true := by decide +kernel
private theorem c530 : B 6103572 12 = true := by decide +kernel
private theorem c531 : B 6107668 12 = true := by decide +kernel
private theorem c532 : B 6111764 12 = true := by decide +kernel
private theorem c533 : B 6115860 12 = true := by decide +kernel
private theorem c534 : B 6119956 12 = true := by decide +kernel
private theorem c535 : B 6124052 12 = true := by decide +kernel
private theorem c536 : B 6128148 12 = true := by decide +kernel
private theorem c537 : B 6132244 12 = true := by decide +kernel
private theorem c538 : B 6136340 12 = true := by decide +kernel
private theorem c539 : B 6140436 12 = true := by decide +kernel
private theorem c540 : B 6144532 12 = true := by decide +kernel
private theorem c541 : B 6148628 12 = true := by decide +kernel
private theorem c542 : B 6152724 12 = true := by decide +kernel
private theorem c543 : B 6156820 12 = true := by decide +kernel
private theorem c544 : B 6160916 12 = true := by decide +kernel
private theorem c545 : B 6165012 12 = true := by decide +kernel
private theorem c546 : B 6169108 12 = true := by decide +kernel
private theorem c547 : B 6173204 12 = true := by decide +kernel
private theorem c548 : B 6177300 12 = true := by decide +kernel
private theorem c549 : B 6181396 12 = true := by decide +kernel
private theorem c550 : B 6185492 12 = true := by decide +kernel
private theorem c551 : B 6189588 12 = true := by decide +kernel
private theorem c552 : B 6193684 12 = true := by decide +kernel
private theorem c553 : B 6197780 12 = true := by decide +kernel
private theorem c554 : B 6201876 12 = true := by decide +kernel
private theorem c555 : B 6205972 12 = true := by decide +kernel
private theorem c556 : B 6210068 12 = true := by decide +kernel
private theorem c557 : B 6214164 12 = true := by decide +kernel
private theorem c558 : B 6218260 12 = true := by decide +kernel
private theorem c559 : B 6222356 12 = true := by decide +kernel
private theorem c560 : B 6226452 12 = true := by decide +kernel
private theorem c561 : B 6230548 12 = true := by decide +kernel
private theorem c562 : B 6234644 12 = true := by decide +kernel
private theorem c563 : B 6238740 12 = true := by decide +kernel
private theorem c564 : B 6242836 12 = true := by decide +kernel
private theorem c565 : B 6246932 12 = true := by decide +kernel
private theorem c566 : B 6251028 12 = true := by decide +kernel
private theorem c567 : B 6255124 12 = true := by decide +kernel
private theorem c568 : B 6259220 12 = true := by decide +kernel
private theorem c569 : B 6263316 12 = true := by decide +kernel
private theorem c570 : B 6267412 12 = true := by decide +kernel
private theorem c571 : B 6271508 12 = true := by decide +kernel
private theorem c572 : B 6275604 12 = true := by decide +kernel
private theorem c573 : B 6279700 12 = true := by decide +kernel
private theorem c574 : B 6283796 12 = true := by decide +kernel
private theorem c575 : B 6287892 12 = true := by decide +kernel
private theorem c576 : B 6291988 12 = true := by decide +kernel
private theorem c577 : B 6296084 12 = true := by decide +kernel
private theorem c578 : B 6300180 12 = true := by decide +kernel
private theorem c579 : B 6304276 12 = true := by decide +kernel
private theorem c580 : B 6308372 12 = true := by decide +kernel
private theorem c581 : B 6312468 12 = true := by decide +kernel
private theorem c582 : B 6316564 12 = true := by decide +kernel
private theorem c583 : B 6320660 12 = true := by decide +kernel
private theorem c584 : B 6324756 12 = true := by decide +kernel
private theorem c585 : B 6328852 12 = true := by decide +kernel
private theorem c586 : B 6332948 12 = true := by decide +kernel
private theorem c587 : B 6337044 12 = true := by decide +kernel
private theorem c588 : B 6341140 12 = true := by decide +kernel
private theorem c589 : B 6345236 12 = true := by decide +kernel
private theorem c590 : B 6349332 12 = true := by decide +kernel
private theorem c591 : B 6353428 12 = true := by decide +kernel
private theorem c592 : B 6357524 12 = true := by decide +kernel
private theorem c593 : B 6361620 12 = true := by decide +kernel
private theorem c594 : B 6365716 12 = true := by decide +kernel
private theorem c595 : B 6369812 12 = true := by decide +kernel
private theorem c596 : B 6373908 12 = true := by decide +kernel
private theorem c597 : B 6378004 12 = true := by decide +kernel
private theorem c598 : B 6382100 12 = true := by decide +kernel
private theorem c599 : B 6386196 12 = true := by decide +kernel
private theorem c600 : B 6390292 12 = true := by decide +kernel
private theorem c601 : B 6394388 12 = true := by decide +kernel
private theorem c602 : B 6398484 12 = true := by decide +kernel
private theorem c603 : B 6402580 12 = true := by decide +kernel
private theorem c604 : B 6406676 12 = true := by decide +kernel
private theorem c605 : B 6410772 12 = true := by decide +kernel
private theorem c606 : B 6414868 12 = true := by decide +kernel
private theorem c607 : B 6418964 12 = true := by decide +kernel
private theorem c608 : B 6423060 12 = true := by decide +kernel
private theorem c609 : B 6427156 12 = true := by decide +kernel
private theorem c610 : B 6431252 12 = true := by decide +kernel
private theorem c611 : B 6435348 12 = true := by decide +kernel
private theorem c612 : B 6439444 12 = true := by decide +kernel
private theorem c613 : B 6443540 12 = true := by decide +kernel
private theorem c614 : B 6447636 12 = true := by decide +kernel
private theorem c615 : B 6451732 12 = true := by decide +kernel
private theorem c616 : B 6455828 12 = true := by decide +kernel
private theorem c617 : B 6459924 12 = true := by decide +kernel
private theorem c618 : B 6464020 12 = true := by decide +kernel
private theorem c619 : B 6468116 12 = true := by decide +kernel
private theorem c620 : B 6472212 12 = true := by decide +kernel
private theorem c621 : B 6476308 12 = true := by decide +kernel
private theorem c622 : B 6480404 12 = true := by decide +kernel
private theorem c623 : B 6484500 12 = true := by decide +kernel
private theorem c624 : B 6488596 12 = true := by decide +kernel
private theorem c625 : B 6492692 12 = true := by decide +kernel
private theorem c626 : B 6496788 12 = true := by decide +kernel
private theorem c627 : B 6500884 12 = true := by decide +kernel
private theorem c628 : B 6504980 12 = true := by decide +kernel
private theorem c629 : B 6509076 12 = true := by decide +kernel
private theorem c630 : B 6513172 12 = true := by decide +kernel
private theorem c631 : B 6517268 12 = true := by decide +kernel
private theorem c632 : B 6521364 12 = true := by decide +kernel
private theorem c633 : B 6525460 12 = true := by decide +kernel
private theorem c634 : B 6529556 12 = true := by decide +kernel
private theorem c635 : B 6533652 12 = true := by decide +kernel
private theorem c636 : B 6537748 12 = true := by decide +kernel
private theorem c637 : B 6541844 12 = true := by decide +kernel
private theorem c638 : B 6545940 12 = true := by decide +kernel
private theorem c639 : B 6550036 12 = true := by decide +kernel
private theorem c640 : B 6554132 12 = true := by decide +kernel
private theorem c641 : B 6558228 12 = true := by decide +kernel
private theorem c642 : B 6562324 12 = true := by decide +kernel
private theorem c643 : B 6566420 12 = true := by decide +kernel
private theorem c644 : B 6570516 12 = true := by decide +kernel
private theorem c645 : B 6574612 12 = true := by decide +kernel
private theorem c646 : B 6578708 12 = true := by decide +kernel
private theorem c647 : B 6582804 12 = true := by decide +kernel
private theorem c648 : B 6586900 12 = true := by decide +kernel
private theorem c649 : B 6590996 12 = true := by decide +kernel
private theorem c650 : B 6595092 12 = true := by decide +kernel
private theorem c651 : B 6599188 12 = true := by decide +kernel
private theorem c652 : B 6603284 12 = true := by decide +kernel
private theorem c653 : B 6607380 12 = true := by decide +kernel
private theorem c654 : B 6611476 12 = true := by decide +kernel
private theorem c655 : B 6615572 12 = true := by decide +kernel
private theorem c656 : B 6619668 12 = true := by decide +kernel
private theorem c657 : B 6623764 12 = true := by decide +kernel
private theorem c658 : B 6627860 12 = true := by decide +kernel
private theorem c659 : B 6631956 12 = true := by decide +kernel
private theorem c660 : B 6636052 12 = true := by decide +kernel
private theorem c661 : B 6640148 12 = true := by decide +kernel
private theorem c662 : B 6644244 12 = true := by decide +kernel
private theorem c663 : B 6648340 12 = true := by decide +kernel
private theorem c664 : B 6652436 12 = true := by decide +kernel
private theorem c665 : B 6656532 12 = true := by decide +kernel
private theorem c666 : B 6660628 12 = true := by decide +kernel
private theorem c667 : B 6664724 12 = true := by decide +kernel
private theorem c668 : B 6668820 12 = true := by decide +kernel
private theorem c669 : B 6672916 12 = true := by decide +kernel
private theorem c670 : B 6677012 12 = true := by decide +kernel
private theorem c671 : B 6681108 12 = true := by decide +kernel
private theorem c672 : B 6685204 12 = true := by decide +kernel
private theorem c673 : B 6689300 12 = true := by decide +kernel
private theorem c674 : B 6693396 12 = true := by decide +kernel
private theorem c675 : B 6697492 12 = true := by decide +kernel
private theorem c676 : B 6701588 12 = true := by decide +kernel
private theorem c677 : B 6705684 12 = true := by decide +kernel
private theorem c678 : B 6709780 12 = true := by decide +kernel
private theorem c679 : B 6713876 12 = true := by decide +kernel
private theorem c680 : B 6717972 12 = true := by decide +kernel
private theorem c681 : B 6722068 12 = true := by decide +kernel
private theorem c682 : B 6726164 12 = true := by decide +kernel
private theorem c683 : B 6730260 12 = true := by decide +kernel
private theorem c684 : B 6734356 12 = true := by decide +kernel
private theorem c685 : B 6738452 12 = true := by decide +kernel
private theorem c686 : B 6742548 12 = true := by decide +kernel
private theorem c687 : B 6746644 12 = true := by decide +kernel
private theorem c688 : B 6750740 12 = true := by decide +kernel
private theorem c689 : B 6754836 12 = true := by decide +kernel
private theorem c690 : B 6758932 12 = true := by decide +kernel
private theorem c691 : B 6763028 12 = true := by decide +kernel
private theorem c692 : B 6767124 12 = true := by decide +kernel
private theorem c693 : B 6771220 12 = true := by decide +kernel
private theorem c694 : B 6775316 12 = true := by decide +kernel
private theorem c695 : B 6779412 12 = true := by decide +kernel
private theorem c696 : B 6783508 12 = true := by decide +kernel
private theorem c697 : B 6787604 12 = true := by decide +kernel
private theorem c698 : B 6791700 12 = true := by decide +kernel
private theorem c699 : B 6795796 12 = true := by decide +kernel
private theorem c700 : B 6799892 12 = true := by decide +kernel
private theorem c701 : B 6803988 12 = true := by decide +kernel
private theorem c702 : B 6808084 12 = true := by decide +kernel
private theorem c703 : B 6812180 12 = true := by decide +kernel
private theorem c704 : B 6816276 12 = true := by decide +kernel
private theorem c705 : B 6820372 12 = true := by decide +kernel
private theorem c706 : B 6824468 12 = true := by decide +kernel
private theorem c707 : B 6828564 12 = true := by decide +kernel
private theorem c708 : B 6832660 12 = true := by decide +kernel
private theorem c709 : B 6836756 12 = true := by decide +kernel
private theorem c710 : B 6840852 12 = true := by decide +kernel
private theorem c711 : B 6844948 12 = true := by decide +kernel
private theorem c712 : B 6849044 12 = true := by decide +kernel
private theorem c713 : B 6853140 12 = true := by decide +kernel
private theorem c714 : B 6857236 12 = true := by decide +kernel
private theorem c715 : B 6861332 12 = true := by decide +kernel
private theorem c716 : B 6865428 12 = true := by decide +kernel
private theorem c717 : B 6869524 12 = true := by decide +kernel
private theorem c718 : B 6873620 12 = true := by decide +kernel
private theorem c719 : B 6877716 12 = true := by decide +kernel
private theorem c720 : B 6881812 12 = true := by decide +kernel
private theorem c721 : B 6885908 12 = true := by decide +kernel
private theorem c722 : B 6890004 12 = true := by decide +kernel
private theorem c723 : B 6894100 12 = true := by decide +kernel
private theorem c724 : B 6898196 12 = true := by decide +kernel
private theorem c725 : B 6902292 12 = true := by decide +kernel
private theorem c726 : B 6906388 12 = true := by decide +kernel
private theorem c727 : B 6910484 12 = true := by decide +kernel
private theorem c728 : B 6914580 12 = true := by decide +kernel
private theorem c729 : B 6918676 12 = true := by decide +kernel
private theorem c730 : B 6922772 12 = true := by decide +kernel
private theorem c731 : B 6926868 12 = true := by decide +kernel
private theorem c732 : B 6930964 12 = true := by decide +kernel
private theorem c733 : B 6935060 12 = true := by decide +kernel
private theorem c734 : B 6939156 12 = true := by decide +kernel
private theorem c735 : B 6943252 12 = true := by decide +kernel
private theorem c736 : B 6947348 12 = true := by decide +kernel
private theorem c737 : B 6951444 12 = true := by decide +kernel
private theorem c738 : B 6955540 12 = true := by decide +kernel
private theorem c739 : B 6959636 12 = true := by decide +kernel
private theorem c740 : B 6963732 12 = true := by decide +kernel
private theorem c741 : B 6967828 12 = true := by decide +kernel
private theorem c742 : B 6971924 12 = true := by decide +kernel
private theorem c743 : B 6976020 12 = true := by decide +kernel
private theorem c744 : B 6980116 12 = true := by decide +kernel
private theorem c745 : B 6984212 12 = true := by decide +kernel
private theorem c746 : B 6988308 12 = true := by decide +kernel
private theorem c747 : B 6992404 12 = true := by decide +kernel
private theorem c748 : B 6996500 12 = true := by decide +kernel
private theorem c749 : B 7000596 12 = true := by decide +kernel
private theorem c750 : B 7004692 12 = true := by decide +kernel
private theorem c751 : B 7008788 12 = true := by decide +kernel
private theorem c752 : B 7012884 12 = true := by decide +kernel
private theorem c753 : B 7016980 12 = true := by decide +kernel
private theorem c754 : B 7021076 12 = true := by decide +kernel
private theorem c755 : B 7025172 12 = true := by decide +kernel
private theorem c756 : B 7029268 12 = true := by decide +kernel
private theorem c757 : B 7033364 12 = true := by decide +kernel
private theorem c758 : B 7037460 12 = true := by decide +kernel
private theorem c759 : B 7041556 12 = true := by decide +kernel
private theorem c760 : B 7045652 12 = true := by decide +kernel
private theorem c761 : B 7049748 12 = true := by decide +kernel
private theorem c762 : B 7053844 12 = true := by decide +kernel
private theorem c763 : B 7057940 12 = true := by decide +kernel
private theorem c764 : B 7062036 12 = true := by decide +kernel
private theorem c765 : B 7066132 12 = true := by decide +kernel
private theorem c766 : B 7070228 12 = true := by decide +kernel
private theorem c767 : B 7074324 12 = true := by decide +kernel
private theorem c768 : B 7078420 12 = true := by decide +kernel
private theorem c769 : B 7082516 12 = true := by decide +kernel
private theorem c770 : B 7086612 12 = true := by decide +kernel
private theorem c771 : B 7090708 12 = true := by decide +kernel
private theorem c772 : B 7094804 12 = true := by decide +kernel
private theorem c773 : B 7098900 12 = true := by decide +kernel
private theorem c774 : B 7102996 12 = true := by decide +kernel
private theorem c775 : B 7107092 12 = true := by decide +kernel
private theorem c776 : B 7111188 12 = true := by decide +kernel
private theorem c777 : B 7115284 12 = true := by decide +kernel
private theorem c778 : B 7119380 12 = true := by decide +kernel
private theorem c779 : B 7123476 12 = true := by decide +kernel
private theorem c780 : B 7127572 12 = true := by decide +kernel
private theorem c781 : B 7131668 12 = true := by decide +kernel
private theorem c782 : B 7135764 12 = true := by decide +kernel
private theorem c783 : B 7139860 12 = true := by decide +kernel
private theorem c784 : B 7143956 12 = true := by decide +kernel
private theorem c785 : B 7148052 12 = true := by decide +kernel
private theorem c786 : B 7152148 12 = true := by decide +kernel
private theorem c787 : B 7156244 12 = true := by decide +kernel
private theorem c788 : B 7160340 12 = true := by decide +kernel
private theorem c789 : B 7164436 12 = true := by decide +kernel
private theorem c790 : B 7168532 12 = true := by decide +kernel
private theorem c791 : B 7172628 12 = true := by decide +kernel
private theorem c792 : B 7176724 12 = true := by decide +kernel
private theorem c793 : B 7180820 12 = true := by decide +kernel
private theorem c794 : B 7184916 12 = true := by decide +kernel
private theorem c795 : B 7189012 12 = true := by decide +kernel
private theorem c796 : B 7193108 12 = true := by decide +kernel
private theorem c797 : B 7197204 12 = true := by decide +kernel
private theorem c798 : B 7201300 12 = true := by decide +kernel
private theorem c799 : B 7205396 12 = true := by decide +kernel
private theorem c800 : B 7209492 12 = true := by decide +kernel
private theorem c801 : B 7213588 12 = true := by decide +kernel
private theorem c802 : B 7217684 12 = true := by decide +kernel
private theorem c803 : B 7221780 12 = true := by decide +kernel
private theorem c804 : B 7225876 12 = true := by decide +kernel
private theorem c805 : B 7229972 12 = true := by decide +kernel
private theorem c806 : B 7234068 12 = true := by decide +kernel
private theorem c807 : B 7238164 12 = true := by decide +kernel
private theorem c808 : B 7242260 12 = true := by decide +kernel
private theorem c809 : B 7246356 12 = true := by decide +kernel
private theorem c810 : B 7250452 12 = true := by decide +kernel
private theorem c811 : B 7254548 12 = true := by decide +kernel
private theorem c812 : B 7258644 12 = true := by decide +kernel
private theorem c813 : B 7262740 12 = true := by decide +kernel
private theorem c814 : B 7266836 12 = true := by decide +kernel
private theorem c815 : B 7270932 12 = true := by decide +kernel
private theorem c816 : B 7275028 12 = true := by decide +kernel
private theorem c817 : B 7279124 12 = true := by decide +kernel
private theorem c818 : B 7283220 12 = true := by decide +kernel
private theorem c819 : B 7287316 12 = true := by decide +kernel
private theorem c820 : B 7291412 12 = true := by decide +kernel
private theorem c821 : B 7295508 12 = true := by decide +kernel
private theorem c822 : B 7299604 12 = true := by decide +kernel
private theorem c823 : B 7303700 12 = true := by decide +kernel
private theorem c824 : B 7307796 12 = true := by decide +kernel
private theorem c825 : B 7311892 12 = true := by decide +kernel
private theorem c826 : B 7315988 12 = true := by decide +kernel
private theorem c827 : B 7320084 12 = true := by decide +kernel
private theorem c828 : B 7324180 12 = true := by decide +kernel
private theorem c829 : B 7328276 12 = true := by decide +kernel
private theorem c830 : B 7332372 12 = true := by decide +kernel
private theorem c831 : B 7336468 12 = true := by decide +kernel
private theorem c832 : B 7340564 12 = true := by decide +kernel
private theorem c833 : B 7344660 12 = true := by decide +kernel
private theorem c834 : B 7348756 12 = true := by decide +kernel
private theorem c835 : B 7352852 12 = true := by decide +kernel
private theorem c836 : B 7356948 12 = true := by decide +kernel
private theorem c837 : B 7361044 12 = true := by decide +kernel
private theorem c838 : B 7365140 12 = true := by decide +kernel
private theorem c839 : B 7369236 12 = true := by decide +kernel
private theorem c840 : B 7373332 12 = true := by decide +kernel
private theorem c841 : B 7377428 12 = true := by decide +kernel
private theorem c842 : B 7381524 12 = true := by decide +kernel
private theorem c843 : B 7385620 12 = true := by decide +kernel
private theorem c844 : B 7389716 12 = true := by decide +kernel
private theorem c845 : B 7393812 12 = true := by decide +kernel
private theorem c846 : B 7397908 12 = true := by decide +kernel
private theorem c847 : B 7402004 12 = true := by decide +kernel
private theorem c848 : B 7406100 12 = true := by decide +kernel
private theorem c849 : B 7410196 12 = true := by decide +kernel
private theorem c850 : B 7414292 12 = true := by decide +kernel
private theorem c851 : B 7418388 12 = true := by decide +kernel
private theorem c852 : B 7422484 12 = true := by decide +kernel
private theorem c853 : B 7426580 12 = true := by decide +kernel
private theorem c854 : B 7430676 12 = true := by decide +kernel
private theorem c855 : B 7434772 12 = true := by decide +kernel
private theorem c856 : B 7438868 12 = true := by decide +kernel
private theorem c857 : B 7442964 12 = true := by decide +kernel
private theorem c858 : B 7447060 12 = true := by decide +kernel
private theorem c859 : B 7451156 12 = true := by decide +kernel
private theorem c860 : B 7455252 12 = true := by decide +kernel
private theorem c861 : B 7459348 12 = true := by decide +kernel
private theorem c862 : B 7463444 12 = true := by decide +kernel
private theorem c863 : B 7467540 12 = true := by decide +kernel
private theorem c864 : B 7471636 12 = true := by decide +kernel
private theorem c865 : B 7475732 12 = true := by decide +kernel
private theorem c866 : B 7479828 12 = true := by decide +kernel
private theorem c867 : B 7483924 12 = true := by decide +kernel
private theorem c868 : B 7488020 12 = true := by decide +kernel
private theorem c869 : B 7492116 12 = true := by decide +kernel
private theorem c870 : B 7496212 12 = true := by decide +kernel
private theorem c871 : B 7500308 12 = true := by decide +kernel
private theorem c872 : B 7504404 12 = true := by decide +kernel
private theorem c873 : B 7508500 12 = true := by decide +kernel
private theorem c874 : B 7512596 12 = true := by decide +kernel
private theorem c875 : B 7516692 12 = true := by decide +kernel
private theorem c876 : B 7520788 12 = true := by decide +kernel
private theorem c877 : B 7524884 12 = true := by decide +kernel
private theorem c878 : B 7528980 12 = true := by decide +kernel
private theorem c879 : B 7533076 12 = true := by decide +kernel
private theorem c880 : B 7537172 12 = true := by decide +kernel
private theorem c881 : B 7541268 12 = true := by decide +kernel
private theorem c882 : B 7545364 12 = true := by decide +kernel
private theorem c883 : B 7549460 12 = true := by decide +kernel
private theorem c884 : B 7553556 12 = true := by decide +kernel
private theorem c885 : B 7557652 12 = true := by decide +kernel
private theorem c886 : B 7561748 12 = true := by decide +kernel
private theorem c887 : B 7565844 12 = true := by decide +kernel
private theorem c888 : B 7569940 12 = true := by decide +kernel
private theorem c889 : B 7574036 12 = true := by decide +kernel
private theorem c890 : B 7578132 12 = true := by decide +kernel
private theorem c891 : B 7582228 12 = true := by decide +kernel
private theorem c892 : B 7586324 12 = true := by decide +kernel
private theorem c893 : B 7590420 12 = true := by decide +kernel
private theorem c894 : B 7594516 12 = true := by decide +kernel
private theorem c895 : B 7598612 12 = true := by decide +kernel
private theorem c896 : B 7602708 12 = true := by decide +kernel
private theorem c897 : B 7606804 12 = true := by decide +kernel
private theorem c898 : B 7610900 12 = true := by decide +kernel
private theorem c899 : B 7614996 12 = true := by decide +kernel
private theorem c900 : B 7619092 12 = true := by decide +kernel
private theorem c901 : B 7623188 12 = true := by decide +kernel
private theorem c902 : B 7627284 12 = true := by decide +kernel
private theorem c903 : B 7631380 12 = true := by decide +kernel
private theorem c904 : B 7635476 12 = true := by decide +kernel
private theorem c905 : B 7639572 12 = true := by decide +kernel
private theorem c906 : B 7643668 12 = true := by decide +kernel
private theorem c907 : B 7647764 12 = true := by decide +kernel
private theorem c908 : B 7651860 12 = true := by decide +kernel
private theorem c909 : B 7655956 12 = true := by decide +kernel
private theorem c910 : B 7660052 12 = true := by decide +kernel
private theorem c911 : B 7664148 12 = true := by decide +kernel
private theorem c912 : B 7668244 12 = true := by decide +kernel
private theorem c913 : B 7672340 12 = true := by decide +kernel
private theorem c914 : B 7676436 12 = true := by decide +kernel
private theorem c915 : B 7680532 12 = true := by decide +kernel
private theorem c916 : B 7684628 12 = true := by decide +kernel
private theorem c917 : B 7688724 12 = true := by decide +kernel
private theorem c918 : B 7692820 12 = true := by decide +kernel
private theorem c919 : B 7696916 12 = true := by decide +kernel
private theorem c920 : B 7701012 12 = true := by decide +kernel
private theorem c921 : B 7705108 12 = true := by decide +kernel
private theorem c922 : B 7709204 12 = true := by decide +kernel
private theorem c923 : B 7713300 12 = true := by decide +kernel
private theorem c924 : B 7717396 12 = true := by decide +kernel
private theorem c925 : B 7721492 12 = true := by decide +kernel
private theorem c926 : B 7725588 12 = true := by decide +kernel
private theorem c927 : B 7729684 12 = true := by decide +kernel
private theorem c928 : B 7733780 12 = true := by decide +kernel
private theorem c929 : B 7737876 12 = true := by decide +kernel

private theorem r0 : R 3932692 3936788 := seg c0
private theorem r1 : R 3932692 3940884 := joinSeg r0 (seg c1)
private theorem r2 : R 3932692 3944980 := joinSeg r1 (seg c2)
private theorem r3 : R 3932692 3949076 := joinSeg r2 (seg c3)
private theorem r4 : R 3932692 3953172 := joinSeg r3 (seg c4)
private theorem r5 : R 3932692 3957268 := joinSeg r4 (seg c5)
private theorem r6 : R 3932692 3961364 := joinSeg r5 (seg c6)
private theorem r7 : R 3932692 3965460 := joinSeg r6 (seg c7)
private theorem r8 : R 3932692 3969556 := joinSeg r7 (seg c8)
private theorem r9 : R 3932692 3973652 := joinSeg r8 (seg c9)
private theorem r10 : R 3932692 3977748 := joinSeg r9 (seg c10)
private theorem r11 : R 3932692 3981844 := joinSeg r10 (seg c11)
private theorem r12 : R 3932692 3985940 := joinSeg r11 (seg c12)
private theorem r13 : R 3932692 3990036 := joinSeg r12 (seg c13)
private theorem r14 : R 3932692 3994132 := joinSeg r13 (seg c14)
private theorem r15 : R 3932692 3998228 := joinSeg r14 (seg c15)
private theorem r16 : R 3932692 4002324 := joinSeg r15 (seg c16)
private theorem r17 : R 3932692 4006420 := joinSeg r16 (seg c17)
private theorem r18 : R 3932692 4010516 := joinSeg r17 (seg c18)
private theorem r19 : R 3932692 4014612 := joinSeg r18 (seg c19)
private theorem r20 : R 3932692 4018708 := joinSeg r19 (seg c20)
private theorem r21 : R 3932692 4022804 := joinSeg r20 (seg c21)
private theorem r22 : R 3932692 4026900 := joinSeg r21 (seg c22)
private theorem r23 : R 3932692 4030996 := joinSeg r22 (seg c23)
private theorem r24 : R 3932692 4035092 := joinSeg r23 (seg c24)
private theorem r25 : R 3932692 4039188 := joinSeg r24 (seg c25)
private theorem r26 : R 3932692 4043284 := joinSeg r25 (seg c26)
private theorem r27 : R 3932692 4047380 := joinSeg r26 (seg c27)
private theorem r28 : R 3932692 4051476 := joinSeg r27 (seg c28)
private theorem r29 : R 3932692 4055572 := joinSeg r28 (seg c29)
private theorem r30 : R 3932692 4059668 := joinSeg r29 (seg c30)
private theorem r31 : R 3932692 4063764 := joinSeg r30 (seg c31)
private theorem r32 : R 3932692 4067860 := joinSeg r31 (seg c32)
private theorem r33 : R 3932692 4071956 := joinSeg r32 (seg c33)
private theorem r34 : R 3932692 4076052 := joinSeg r33 (seg c34)
private theorem r35 : R 3932692 4080148 := joinSeg r34 (seg c35)
private theorem r36 : R 3932692 4084244 := joinSeg r35 (seg c36)
private theorem r37 : R 3932692 4088340 := joinSeg r36 (seg c37)
private theorem r38 : R 3932692 4092436 := joinSeg r37 (seg c38)
private theorem r39 : R 3932692 4096532 := joinSeg r38 (seg c39)
private theorem r40 : R 3932692 4100628 := joinSeg r39 (seg c40)
private theorem r41 : R 3932692 4104724 := joinSeg r40 (seg c41)
private theorem r42 : R 3932692 4108820 := joinSeg r41 (seg c42)
private theorem r43 : R 3932692 4112916 := joinSeg r42 (seg c43)
private theorem r44 : R 3932692 4117012 := joinSeg r43 (seg c44)
private theorem r45 : R 3932692 4121108 := joinSeg r44 (seg c45)
private theorem r46 : R 3932692 4125204 := joinSeg r45 (seg c46)
private theorem r47 : R 3932692 4129300 := joinSeg r46 (seg c47)
private theorem r48 : R 3932692 4133396 := joinSeg r47 (seg c48)
private theorem r49 : R 3932692 4137492 := joinSeg r48 (seg c49)
private theorem r50 : R 3932692 4141588 := joinSeg r49 (seg c50)
private theorem r51 : R 3932692 4145684 := joinSeg r50 (seg c51)
private theorem r52 : R 3932692 4149780 := joinSeg r51 (seg c52)
private theorem r53 : R 3932692 4153876 := joinSeg r52 (seg c53)
private theorem r54 : R 3932692 4157972 := joinSeg r53 (seg c54)
private theorem r55 : R 3932692 4162068 := joinSeg r54 (seg c55)
private theorem r56 : R 3932692 4166164 := joinSeg r55 (seg c56)
private theorem r57 : R 3932692 4170260 := joinSeg r56 (seg c57)
private theorem r58 : R 3932692 4174356 := joinSeg r57 (seg c58)
private theorem r59 : R 3932692 4178452 := joinSeg r58 (seg c59)
private theorem r60 : R 3932692 4182548 := joinSeg r59 (seg c60)
private theorem r61 : R 3932692 4186644 := joinSeg r60 (seg c61)
private theorem r62 : R 3932692 4190740 := joinSeg r61 (seg c62)
private theorem r63 : R 3932692 4194836 := joinSeg r62 (seg c63)
private theorem r64 : R 3932692 4198932 := joinSeg r63 (seg c64)
private theorem r65 : R 3932692 4203028 := joinSeg r64 (seg c65)
private theorem r66 : R 3932692 4207124 := joinSeg r65 (seg c66)
private theorem r67 : R 3932692 4211220 := joinSeg r66 (seg c67)
private theorem r68 : R 3932692 4215316 := joinSeg r67 (seg c68)
private theorem r69 : R 3932692 4219412 := joinSeg r68 (seg c69)
private theorem r70 : R 3932692 4223508 := joinSeg r69 (seg c70)
private theorem r71 : R 3932692 4227604 := joinSeg r70 (seg c71)
private theorem r72 : R 3932692 4231700 := joinSeg r71 (seg c72)
private theorem r73 : R 3932692 4235796 := joinSeg r72 (seg c73)
private theorem r74 : R 3932692 4239892 := joinSeg r73 (seg c74)
private theorem r75 : R 3932692 4243988 := joinSeg r74 (seg c75)
private theorem r76 : R 3932692 4248084 := joinSeg r75 (seg c76)
private theorem r77 : R 3932692 4252180 := joinSeg r76 (seg c77)
private theorem r78 : R 3932692 4256276 := joinSeg r77 (seg c78)
private theorem r79 : R 3932692 4260372 := joinSeg r78 (seg c79)
private theorem r80 : R 3932692 4264468 := joinSeg r79 (seg c80)
private theorem r81 : R 3932692 4268564 := joinSeg r80 (seg c81)
private theorem r82 : R 3932692 4272660 := joinSeg r81 (seg c82)
private theorem r83 : R 3932692 4276756 := joinSeg r82 (seg c83)
private theorem r84 : R 3932692 4280852 := joinSeg r83 (seg c84)
private theorem r85 : R 3932692 4284948 := joinSeg r84 (seg c85)
private theorem r86 : R 3932692 4289044 := joinSeg r85 (seg c86)
private theorem r87 : R 3932692 4293140 := joinSeg r86 (seg c87)
private theorem r88 : R 3932692 4297236 := joinSeg r87 (seg c88)
private theorem r89 : R 3932692 4301332 := joinSeg r88 (seg c89)
private theorem r90 : R 3932692 4305428 := joinSeg r89 (seg c90)
private theorem r91 : R 3932692 4309524 := joinSeg r90 (seg c91)
private theorem r92 : R 3932692 4313620 := joinSeg r91 (seg c92)
private theorem r93 : R 3932692 4317716 := joinSeg r92 (seg c93)
private theorem r94 : R 3932692 4321812 := joinSeg r93 (seg c94)
private theorem r95 : R 3932692 4325908 := joinSeg r94 (seg c95)
private theorem r96 : R 3932692 4330004 := joinSeg r95 (seg c96)
private theorem r97 : R 3932692 4334100 := joinSeg r96 (seg c97)
private theorem r98 : R 3932692 4338196 := joinSeg r97 (seg c98)
private theorem r99 : R 3932692 4342292 := joinSeg r98 (seg c99)
private theorem r100 : R 3932692 4346388 := joinSeg r99 (seg c100)
private theorem r101 : R 3932692 4350484 := joinSeg r100 (seg c101)
private theorem r102 : R 3932692 4354580 := joinSeg r101 (seg c102)
private theorem r103 : R 3932692 4358676 := joinSeg r102 (seg c103)
private theorem r104 : R 3932692 4362772 := joinSeg r103 (seg c104)
private theorem r105 : R 3932692 4366868 := joinSeg r104 (seg c105)
private theorem r106 : R 3932692 4370964 := joinSeg r105 (seg c106)
private theorem r107 : R 3932692 4375060 := joinSeg r106 (seg c107)
private theorem r108 : R 3932692 4379156 := joinSeg r107 (seg c108)
private theorem r109 : R 3932692 4383252 := joinSeg r108 (seg c109)
private theorem r110 : R 3932692 4387348 := joinSeg r109 (seg c110)
private theorem r111 : R 3932692 4391444 := joinSeg r110 (seg c111)
private theorem r112 : R 3932692 4395540 := joinSeg r111 (seg c112)
private theorem r113 : R 3932692 4399636 := joinSeg r112 (seg c113)
private theorem r114 : R 3932692 4403732 := joinSeg r113 (seg c114)
private theorem r115 : R 3932692 4407828 := joinSeg r114 (seg c115)
private theorem r116 : R 3932692 4411924 := joinSeg r115 (seg c116)
private theorem r117 : R 3932692 4416020 := joinSeg r116 (seg c117)
private theorem r118 : R 3932692 4420116 := joinSeg r117 (seg c118)
private theorem r119 : R 3932692 4424212 := joinSeg r118 (seg c119)
private theorem r120 : R 3932692 4428308 := joinSeg r119 (seg c120)
private theorem r121 : R 3932692 4432404 := joinSeg r120 (seg c121)
private theorem r122 : R 3932692 4436500 := joinSeg r121 (seg c122)
private theorem r123 : R 3932692 4440596 := joinSeg r122 (seg c123)
private theorem r124 : R 3932692 4444692 := joinSeg r123 (seg c124)
private theorem r125 : R 3932692 4448788 := joinSeg r124 (seg c125)
private theorem r126 : R 3932692 4452884 := joinSeg r125 (seg c126)
private theorem r127 : R 3932692 4456980 := joinSeg r126 (seg c127)
private theorem r128 : R 3932692 4461076 := joinSeg r127 (seg c128)
private theorem r129 : R 3932692 4465172 := joinSeg r128 (seg c129)
private theorem r130 : R 3932692 4469268 := joinSeg r129 (seg c130)
private theorem r131 : R 3932692 4473364 := joinSeg r130 (seg c131)
private theorem r132 : R 3932692 4477460 := joinSeg r131 (seg c132)
private theorem r133 : R 3932692 4481556 := joinSeg r132 (seg c133)
private theorem r134 : R 3932692 4485652 := joinSeg r133 (seg c134)
private theorem r135 : R 3932692 4489748 := joinSeg r134 (seg c135)
private theorem r136 : R 3932692 4493844 := joinSeg r135 (seg c136)
private theorem r137 : R 3932692 4497940 := joinSeg r136 (seg c137)
private theorem r138 : R 3932692 4502036 := joinSeg r137 (seg c138)
private theorem r139 : R 3932692 4506132 := joinSeg r138 (seg c139)
private theorem r140 : R 3932692 4510228 := joinSeg r139 (seg c140)
private theorem r141 : R 3932692 4514324 := joinSeg r140 (seg c141)
private theorem r142 : R 3932692 4518420 := joinSeg r141 (seg c142)
private theorem r143 : R 3932692 4522516 := joinSeg r142 (seg c143)
private theorem r144 : R 3932692 4526612 := joinSeg r143 (seg c144)
private theorem r145 : R 3932692 4530708 := joinSeg r144 (seg c145)
private theorem r146 : R 3932692 4534804 := joinSeg r145 (seg c146)
private theorem r147 : R 3932692 4538900 := joinSeg r146 (seg c147)
private theorem r148 : R 3932692 4542996 := joinSeg r147 (seg c148)
private theorem r149 : R 3932692 4547092 := joinSeg r148 (seg c149)
private theorem r150 : R 3932692 4551188 := joinSeg r149 (seg c150)
private theorem r151 : R 3932692 4555284 := joinSeg r150 (seg c151)
private theorem r152 : R 3932692 4559380 := joinSeg r151 (seg c152)
private theorem r153 : R 3932692 4563476 := joinSeg r152 (seg c153)
private theorem r154 : R 3932692 4567572 := joinSeg r153 (seg c154)
private theorem r155 : R 3932692 4571668 := joinSeg r154 (seg c155)
private theorem r156 : R 3932692 4575764 := joinSeg r155 (seg c156)
private theorem r157 : R 3932692 4579860 := joinSeg r156 (seg c157)
private theorem r158 : R 3932692 4583956 := joinSeg r157 (seg c158)
private theorem r159 : R 3932692 4588052 := joinSeg r158 (seg c159)
private theorem r160 : R 3932692 4592148 := joinSeg r159 (seg c160)
private theorem r161 : R 3932692 4596244 := joinSeg r160 (seg c161)
private theorem r162 : R 3932692 4600340 := joinSeg r161 (seg c162)
private theorem r163 : R 3932692 4604436 := joinSeg r162 (seg c163)
private theorem r164 : R 3932692 4608532 := joinSeg r163 (seg c164)
private theorem r165 : R 3932692 4612628 := joinSeg r164 (seg c165)
private theorem r166 : R 3932692 4616724 := joinSeg r165 (seg c166)
private theorem r167 : R 3932692 4620820 := joinSeg r166 (seg c167)
private theorem r168 : R 3932692 4624916 := joinSeg r167 (seg c168)
private theorem r169 : R 3932692 4629012 := joinSeg r168 (seg c169)
private theorem r170 : R 3932692 4633108 := joinSeg r169 (seg c170)
private theorem r171 : R 3932692 4637204 := joinSeg r170 (seg c171)
private theorem r172 : R 3932692 4641300 := joinSeg r171 (seg c172)
private theorem r173 : R 3932692 4645396 := joinSeg r172 (seg c173)
private theorem r174 : R 3932692 4649492 := joinSeg r173 (seg c174)
private theorem r175 : R 3932692 4653588 := joinSeg r174 (seg c175)
private theorem r176 : R 3932692 4657684 := joinSeg r175 (seg c176)
private theorem r177 : R 3932692 4661780 := joinSeg r176 (seg c177)
private theorem r178 : R 3932692 4665876 := joinSeg r177 (seg c178)
private theorem r179 : R 3932692 4669972 := joinSeg r178 (seg c179)
private theorem r180 : R 3932692 4674068 := joinSeg r179 (seg c180)
private theorem r181 : R 3932692 4678164 := joinSeg r180 (seg c181)
private theorem r182 : R 3932692 4682260 := joinSeg r181 (seg c182)
private theorem r183 : R 3932692 4686356 := joinSeg r182 (seg c183)
private theorem r184 : R 3932692 4690452 := joinSeg r183 (seg c184)
private theorem r185 : R 3932692 4694548 := joinSeg r184 (seg c185)
private theorem r186 : R 3932692 4698644 := joinSeg r185 (seg c186)
private theorem r187 : R 3932692 4702740 := joinSeg r186 (seg c187)
private theorem r188 : R 3932692 4706836 := joinSeg r187 (seg c188)
private theorem r189 : R 3932692 4710932 := joinSeg r188 (seg c189)
private theorem r190 : R 3932692 4715028 := joinSeg r189 (seg c190)
private theorem r191 : R 3932692 4719124 := joinSeg r190 (seg c191)
private theorem r192 : R 3932692 4723220 := joinSeg r191 (seg c192)
private theorem r193 : R 3932692 4727316 := joinSeg r192 (seg c193)
private theorem r194 : R 3932692 4731412 := joinSeg r193 (seg c194)
private theorem r195 : R 3932692 4735508 := joinSeg r194 (seg c195)
private theorem r196 : R 3932692 4739604 := joinSeg r195 (seg c196)
private theorem r197 : R 3932692 4743700 := joinSeg r196 (seg c197)
private theorem r198 : R 3932692 4747796 := joinSeg r197 (seg c198)
private theorem r199 : R 3932692 4751892 := joinSeg r198 (seg c199)
private theorem r200 : R 3932692 4755988 := joinSeg r199 (seg c200)
private theorem r201 : R 3932692 4760084 := joinSeg r200 (seg c201)
private theorem r202 : R 3932692 4764180 := joinSeg r201 (seg c202)
private theorem r203 : R 3932692 4768276 := joinSeg r202 (seg c203)
private theorem r204 : R 3932692 4772372 := joinSeg r203 (seg c204)
private theorem r205 : R 3932692 4776468 := joinSeg r204 (seg c205)
private theorem r206 : R 3932692 4780564 := joinSeg r205 (seg c206)
private theorem r207 : R 3932692 4784660 := joinSeg r206 (seg c207)
private theorem r208 : R 3932692 4788756 := joinSeg r207 (seg c208)
private theorem r209 : R 3932692 4792852 := joinSeg r208 (seg c209)
private theorem r210 : R 3932692 4796948 := joinSeg r209 (seg c210)
private theorem r211 : R 3932692 4801044 := joinSeg r210 (seg c211)
private theorem r212 : R 3932692 4805140 := joinSeg r211 (seg c212)
private theorem r213 : R 3932692 4809236 := joinSeg r212 (seg c213)
private theorem r214 : R 3932692 4813332 := joinSeg r213 (seg c214)
private theorem r215 : R 3932692 4817428 := joinSeg r214 (seg c215)
private theorem r216 : R 3932692 4821524 := joinSeg r215 (seg c216)
private theorem r217 : R 3932692 4825620 := joinSeg r216 (seg c217)
private theorem r218 : R 3932692 4829716 := joinSeg r217 (seg c218)
private theorem r219 : R 3932692 4833812 := joinSeg r218 (seg c219)
private theorem r220 : R 3932692 4837908 := joinSeg r219 (seg c220)
private theorem r221 : R 3932692 4842004 := joinSeg r220 (seg c221)
private theorem r222 : R 3932692 4846100 := joinSeg r221 (seg c222)
private theorem r223 : R 3932692 4850196 := joinSeg r222 (seg c223)
private theorem r224 : R 3932692 4854292 := joinSeg r223 (seg c224)
private theorem r225 : R 3932692 4858388 := joinSeg r224 (seg c225)
private theorem r226 : R 3932692 4862484 := joinSeg r225 (seg c226)
private theorem r227 : R 3932692 4866580 := joinSeg r226 (seg c227)
private theorem r228 : R 3932692 4870676 := joinSeg r227 (seg c228)
private theorem r229 : R 3932692 4874772 := joinSeg r228 (seg c229)
private theorem r230 : R 3932692 4878868 := joinSeg r229 (seg c230)
private theorem r231 : R 3932692 4882964 := joinSeg r230 (seg c231)
private theorem r232 : R 3932692 4887060 := joinSeg r231 (seg c232)
private theorem r233 : R 3932692 4891156 := joinSeg r232 (seg c233)
private theorem r234 : R 3932692 4895252 := joinSeg r233 (seg c234)
private theorem r235 : R 3932692 4899348 := joinSeg r234 (seg c235)
private theorem r236 : R 3932692 4903444 := joinSeg r235 (seg c236)
private theorem r237 : R 3932692 4907540 := joinSeg r236 (seg c237)
private theorem r238 : R 3932692 4911636 := joinSeg r237 (seg c238)
private theorem r239 : R 3932692 4915732 := joinSeg r238 (seg c239)
private theorem r240 : R 3932692 4919828 := joinSeg r239 (seg c240)
private theorem r241 : R 3932692 4923924 := joinSeg r240 (seg c241)
private theorem r242 : R 3932692 4928020 := joinSeg r241 (seg c242)
private theorem r243 : R 3932692 4932116 := joinSeg r242 (seg c243)
private theorem r244 : R 3932692 4936212 := joinSeg r243 (seg c244)
private theorem r245 : R 3932692 4940308 := joinSeg r244 (seg c245)
private theorem r246 : R 3932692 4944404 := joinSeg r245 (seg c246)
private theorem r247 : R 3932692 4948500 := joinSeg r246 (seg c247)
private theorem r248 : R 3932692 4952596 := joinSeg r247 (seg c248)
private theorem r249 : R 3932692 4956692 := joinSeg r248 (seg c249)
private theorem r250 : R 3932692 4960788 := joinSeg r249 (seg c250)
private theorem r251 : R 3932692 4964884 := joinSeg r250 (seg c251)
private theorem r252 : R 3932692 4968980 := joinSeg r251 (seg c252)
private theorem r253 : R 3932692 4973076 := joinSeg r252 (seg c253)
private theorem r254 : R 3932692 4977172 := joinSeg r253 (seg c254)
private theorem r255 : R 3932692 4981268 := joinSeg r254 (seg c255)
private theorem r256 : R 3932692 4985364 := joinSeg r255 (seg c256)
private theorem r257 : R 3932692 4989460 := joinSeg r256 (seg c257)
private theorem r258 : R 3932692 4993556 := joinSeg r257 (seg c258)
private theorem r259 : R 3932692 4997652 := joinSeg r258 (seg c259)
private theorem r260 : R 3932692 5001748 := joinSeg r259 (seg c260)
private theorem r261 : R 3932692 5005844 := joinSeg r260 (seg c261)
private theorem r262 : R 3932692 5009940 := joinSeg r261 (seg c262)
private theorem r263 : R 3932692 5014036 := joinSeg r262 (seg c263)
private theorem r264 : R 3932692 5018132 := joinSeg r263 (seg c264)
private theorem r265 : R 3932692 5022228 := joinSeg r264 (seg c265)
private theorem r266 : R 3932692 5026324 := joinSeg r265 (seg c266)
private theorem r267 : R 3932692 5030420 := joinSeg r266 (seg c267)
private theorem r268 : R 3932692 5034516 := joinSeg r267 (seg c268)
private theorem r269 : R 3932692 5038612 := joinSeg r268 (seg c269)
private theorem r270 : R 3932692 5042708 := joinSeg r269 (seg c270)
private theorem r271 : R 3932692 5046804 := joinSeg r270 (seg c271)
private theorem r272 : R 3932692 5050900 := joinSeg r271 (seg c272)
private theorem r273 : R 3932692 5054996 := joinSeg r272 (seg c273)
private theorem r274 : R 3932692 5059092 := joinSeg r273 (seg c274)
private theorem r275 : R 3932692 5063188 := joinSeg r274 (seg c275)
private theorem r276 : R 3932692 5067284 := joinSeg r275 (seg c276)
private theorem r277 : R 3932692 5071380 := joinSeg r276 (seg c277)
private theorem r278 : R 3932692 5075476 := joinSeg r277 (seg c278)
private theorem r279 : R 3932692 5079572 := joinSeg r278 (seg c279)
private theorem r280 : R 3932692 5083668 := joinSeg r279 (seg c280)
private theorem r281 : R 3932692 5087764 := joinSeg r280 (seg c281)
private theorem r282 : R 3932692 5091860 := joinSeg r281 (seg c282)
private theorem r283 : R 3932692 5095956 := joinSeg r282 (seg c283)
private theorem r284 : R 3932692 5100052 := joinSeg r283 (seg c284)
private theorem r285 : R 3932692 5104148 := joinSeg r284 (seg c285)
private theorem r286 : R 3932692 5108244 := joinSeg r285 (seg c286)
private theorem r287 : R 3932692 5112340 := joinSeg r286 (seg c287)
private theorem r288 : R 3932692 5116436 := joinSeg r287 (seg c288)
private theorem r289 : R 3932692 5120532 := joinSeg r288 (seg c289)
private theorem r290 : R 3932692 5124628 := joinSeg r289 (seg c290)
private theorem r291 : R 3932692 5128724 := joinSeg r290 (seg c291)
private theorem r292 : R 3932692 5132820 := joinSeg r291 (seg c292)
private theorem r293 : R 3932692 5136916 := joinSeg r292 (seg c293)
private theorem r294 : R 3932692 5141012 := joinSeg r293 (seg c294)
private theorem r295 : R 3932692 5145108 := joinSeg r294 (seg c295)
private theorem r296 : R 3932692 5149204 := joinSeg r295 (seg c296)
private theorem r297 : R 3932692 5153300 := joinSeg r296 (seg c297)
private theorem r298 : R 3932692 5157396 := joinSeg r297 (seg c298)
private theorem r299 : R 3932692 5161492 := joinSeg r298 (seg c299)
private theorem r300 : R 3932692 5165588 := joinSeg r299 (seg c300)
private theorem r301 : R 3932692 5169684 := joinSeg r300 (seg c301)
private theorem r302 : R 3932692 5173780 := joinSeg r301 (seg c302)
private theorem r303 : R 3932692 5177876 := joinSeg r302 (seg c303)
private theorem r304 : R 3932692 5181972 := joinSeg r303 (seg c304)
private theorem r305 : R 3932692 5186068 := joinSeg r304 (seg c305)
private theorem r306 : R 3932692 5190164 := joinSeg r305 (seg c306)
private theorem r307 : R 3932692 5194260 := joinSeg r306 (seg c307)
private theorem r308 : R 3932692 5198356 := joinSeg r307 (seg c308)
private theorem r309 : R 3932692 5202452 := joinSeg r308 (seg c309)
private theorem r310 : R 3932692 5206548 := joinSeg r309 (seg c310)
private theorem r311 : R 3932692 5210644 := joinSeg r310 (seg c311)
private theorem r312 : R 3932692 5214740 := joinSeg r311 (seg c312)
private theorem r313 : R 3932692 5218836 := joinSeg r312 (seg c313)
private theorem r314 : R 3932692 5222932 := joinSeg r313 (seg c314)
private theorem r315 : R 3932692 5227028 := joinSeg r314 (seg c315)
private theorem r316 : R 3932692 5231124 := joinSeg r315 (seg c316)
private theorem r317 : R 3932692 5235220 := joinSeg r316 (seg c317)
private theorem r318 : R 3932692 5239316 := joinSeg r317 (seg c318)
private theorem r319 : R 3932692 5243412 := joinSeg r318 (seg c319)
private theorem r320 : R 3932692 5247508 := joinSeg r319 (seg c320)
private theorem r321 : R 3932692 5251604 := joinSeg r320 (seg c321)
private theorem r322 : R 3932692 5255700 := joinSeg r321 (seg c322)
private theorem r323 : R 3932692 5259796 := joinSeg r322 (seg c323)
private theorem r324 : R 3932692 5263892 := joinSeg r323 (seg c324)
private theorem r325 : R 3932692 5267988 := joinSeg r324 (seg c325)
private theorem r326 : R 3932692 5272084 := joinSeg r325 (seg c326)
private theorem r327 : R 3932692 5276180 := joinSeg r326 (seg c327)
private theorem r328 : R 3932692 5280276 := joinSeg r327 (seg c328)
private theorem r329 : R 3932692 5284372 := joinSeg r328 (seg c329)
private theorem r330 : R 3932692 5288468 := joinSeg r329 (seg c330)
private theorem r331 : R 3932692 5292564 := joinSeg r330 (seg c331)
private theorem r332 : R 3932692 5296660 := joinSeg r331 (seg c332)
private theorem r333 : R 3932692 5300756 := joinSeg r332 (seg c333)
private theorem r334 : R 3932692 5304852 := joinSeg r333 (seg c334)
private theorem r335 : R 3932692 5308948 := joinSeg r334 (seg c335)
private theorem r336 : R 3932692 5313044 := joinSeg r335 (seg c336)
private theorem r337 : R 3932692 5317140 := joinSeg r336 (seg c337)
private theorem r338 : R 3932692 5321236 := joinSeg r337 (seg c338)
private theorem r339 : R 3932692 5325332 := joinSeg r338 (seg c339)
private theorem r340 : R 3932692 5329428 := joinSeg r339 (seg c340)
private theorem r341 : R 3932692 5333524 := joinSeg r340 (seg c341)
private theorem r342 : R 3932692 5337620 := joinSeg r341 (seg c342)
private theorem r343 : R 3932692 5341716 := joinSeg r342 (seg c343)
private theorem r344 : R 3932692 5345812 := joinSeg r343 (seg c344)
private theorem r345 : R 3932692 5349908 := joinSeg r344 (seg c345)
private theorem r346 : R 3932692 5354004 := joinSeg r345 (seg c346)
private theorem r347 : R 3932692 5358100 := joinSeg r346 (seg c347)
private theorem r348 : R 3932692 5362196 := joinSeg r347 (seg c348)
private theorem r349 : R 3932692 5366292 := joinSeg r348 (seg c349)
private theorem r350 : R 3932692 5370388 := joinSeg r349 (seg c350)
private theorem r351 : R 3932692 5374484 := joinSeg r350 (seg c351)
private theorem r352 : R 3932692 5378580 := joinSeg r351 (seg c352)
private theorem r353 : R 3932692 5382676 := joinSeg r352 (seg c353)
private theorem r354 : R 3932692 5386772 := joinSeg r353 (seg c354)
private theorem r355 : R 3932692 5390868 := joinSeg r354 (seg c355)
private theorem r356 : R 3932692 5394964 := joinSeg r355 (seg c356)
private theorem r357 : R 3932692 5399060 := joinSeg r356 (seg c357)
private theorem r358 : R 3932692 5403156 := joinSeg r357 (seg c358)
private theorem r359 : R 3932692 5407252 := joinSeg r358 (seg c359)
private theorem r360 : R 3932692 5411348 := joinSeg r359 (seg c360)
private theorem r361 : R 3932692 5415444 := joinSeg r360 (seg c361)
private theorem r362 : R 3932692 5419540 := joinSeg r361 (seg c362)
private theorem r363 : R 3932692 5423636 := joinSeg r362 (seg c363)
private theorem r364 : R 3932692 5427732 := joinSeg r363 (seg c364)
private theorem r365 : R 3932692 5431828 := joinSeg r364 (seg c365)
private theorem r366 : R 3932692 5435924 := joinSeg r365 (seg c366)
private theorem r367 : R 3932692 5440020 := joinSeg r366 (seg c367)
private theorem r368 : R 3932692 5444116 := joinSeg r367 (seg c368)
private theorem r369 : R 3932692 5448212 := joinSeg r368 (seg c369)
private theorem r370 : R 3932692 5452308 := joinSeg r369 (seg c370)
private theorem r371 : R 3932692 5456404 := joinSeg r370 (seg c371)
private theorem r372 : R 3932692 5460500 := joinSeg r371 (seg c372)
private theorem r373 : R 3932692 5464596 := joinSeg r372 (seg c373)
private theorem r374 : R 3932692 5468692 := joinSeg r373 (seg c374)
private theorem r375 : R 3932692 5472788 := joinSeg r374 (seg c375)
private theorem r376 : R 3932692 5476884 := joinSeg r375 (seg c376)
private theorem r377 : R 3932692 5480980 := joinSeg r376 (seg c377)
private theorem r378 : R 3932692 5485076 := joinSeg r377 (seg c378)
private theorem r379 : R 3932692 5489172 := joinSeg r378 (seg c379)
private theorem r380 : R 3932692 5493268 := joinSeg r379 (seg c380)
private theorem r381 : R 3932692 5497364 := joinSeg r380 (seg c381)
private theorem r382 : R 3932692 5501460 := joinSeg r381 (seg c382)
private theorem r383 : R 3932692 5505556 := joinSeg r382 (seg c383)
private theorem r384 : R 3932692 5509652 := joinSeg r383 (seg c384)
private theorem r385 : R 3932692 5513748 := joinSeg r384 (seg c385)
private theorem r386 : R 3932692 5517844 := joinSeg r385 (seg c386)
private theorem r387 : R 3932692 5521940 := joinSeg r386 (seg c387)
private theorem r388 : R 3932692 5526036 := joinSeg r387 (seg c388)
private theorem r389 : R 3932692 5530132 := joinSeg r388 (seg c389)
private theorem r390 : R 3932692 5534228 := joinSeg r389 (seg c390)
private theorem r391 : R 3932692 5538324 := joinSeg r390 (seg c391)
private theorem r392 : R 3932692 5542420 := joinSeg r391 (seg c392)
private theorem r393 : R 3932692 5546516 := joinSeg r392 (seg c393)
private theorem r394 : R 3932692 5550612 := joinSeg r393 (seg c394)
private theorem r395 : R 3932692 5554708 := joinSeg r394 (seg c395)
private theorem r396 : R 3932692 5558804 := joinSeg r395 (seg c396)
private theorem r397 : R 3932692 5562900 := joinSeg r396 (seg c397)
private theorem r398 : R 3932692 5566996 := joinSeg r397 (seg c398)
private theorem r399 : R 3932692 5571092 := joinSeg r398 (seg c399)
private theorem r400 : R 3932692 5575188 := joinSeg r399 (seg c400)
private theorem r401 : R 3932692 5579284 := joinSeg r400 (seg c401)
private theorem r402 : R 3932692 5583380 := joinSeg r401 (seg c402)
private theorem r403 : R 3932692 5587476 := joinSeg r402 (seg c403)
private theorem r404 : R 3932692 5591572 := joinSeg r403 (seg c404)
private theorem r405 : R 3932692 5595668 := joinSeg r404 (seg c405)
private theorem r406 : R 3932692 5599764 := joinSeg r405 (seg c406)
private theorem r407 : R 3932692 5603860 := joinSeg r406 (seg c407)
private theorem r408 : R 3932692 5607956 := joinSeg r407 (seg c408)
private theorem r409 : R 3932692 5612052 := joinSeg r408 (seg c409)
private theorem r410 : R 3932692 5616148 := joinSeg r409 (seg c410)
private theorem r411 : R 3932692 5620244 := joinSeg r410 (seg c411)
private theorem r412 : R 3932692 5624340 := joinSeg r411 (seg c412)
private theorem r413 : R 3932692 5628436 := joinSeg r412 (seg c413)
private theorem r414 : R 3932692 5632532 := joinSeg r413 (seg c414)
private theorem r415 : R 3932692 5636628 := joinSeg r414 (seg c415)
private theorem r416 : R 3932692 5640724 := joinSeg r415 (seg c416)
private theorem r417 : R 3932692 5644820 := joinSeg r416 (seg c417)
private theorem r418 : R 3932692 5648916 := joinSeg r417 (seg c418)
private theorem r419 : R 3932692 5653012 := joinSeg r418 (seg c419)
private theorem r420 : R 3932692 5657108 := joinSeg r419 (seg c420)
private theorem r421 : R 3932692 5661204 := joinSeg r420 (seg c421)
private theorem r422 : R 3932692 5665300 := joinSeg r421 (seg c422)
private theorem r423 : R 3932692 5669396 := joinSeg r422 (seg c423)
private theorem r424 : R 3932692 5673492 := joinSeg r423 (seg c424)
private theorem r425 : R 3932692 5677588 := joinSeg r424 (seg c425)
private theorem r426 : R 3932692 5681684 := joinSeg r425 (seg c426)
private theorem r427 : R 3932692 5685780 := joinSeg r426 (seg c427)
private theorem r428 : R 3932692 5689876 := joinSeg r427 (seg c428)
private theorem r429 : R 3932692 5693972 := joinSeg r428 (seg c429)
private theorem r430 : R 3932692 5698068 := joinSeg r429 (seg c430)
private theorem r431 : R 3932692 5702164 := joinSeg r430 (seg c431)
private theorem r432 : R 3932692 5706260 := joinSeg r431 (seg c432)
private theorem r433 : R 3932692 5710356 := joinSeg r432 (seg c433)
private theorem r434 : R 3932692 5714452 := joinSeg r433 (seg c434)
private theorem r435 : R 3932692 5718548 := joinSeg r434 (seg c435)
private theorem r436 : R 3932692 5722644 := joinSeg r435 (seg c436)
private theorem r437 : R 3932692 5726740 := joinSeg r436 (seg c437)
private theorem r438 : R 3932692 5730836 := joinSeg r437 (seg c438)
private theorem r439 : R 3932692 5734932 := joinSeg r438 (seg c439)
private theorem r440 : R 3932692 5739028 := joinSeg r439 (seg c440)
private theorem r441 : R 3932692 5743124 := joinSeg r440 (seg c441)
private theorem r442 : R 3932692 5747220 := joinSeg r441 (seg c442)
private theorem r443 : R 3932692 5751316 := joinSeg r442 (seg c443)
private theorem r444 : R 3932692 5755412 := joinSeg r443 (seg c444)
private theorem r445 : R 3932692 5759508 := joinSeg r444 (seg c445)
private theorem r446 : R 3932692 5763604 := joinSeg r445 (seg c446)
private theorem r447 : R 3932692 5767700 := joinSeg r446 (seg c447)
private theorem r448 : R 3932692 5771796 := joinSeg r447 (seg c448)
private theorem r449 : R 3932692 5775892 := joinSeg r448 (seg c449)
private theorem r450 : R 3932692 5779988 := joinSeg r449 (seg c450)
private theorem r451 : R 3932692 5784084 := joinSeg r450 (seg c451)
private theorem r452 : R 3932692 5788180 := joinSeg r451 (seg c452)
private theorem r453 : R 3932692 5792276 := joinSeg r452 (seg c453)
private theorem r454 : R 3932692 5796372 := joinSeg r453 (seg c454)
private theorem r455 : R 3932692 5800468 := joinSeg r454 (seg c455)
private theorem r456 : R 3932692 5804564 := joinSeg r455 (seg c456)
private theorem r457 : R 3932692 5808660 := joinSeg r456 (seg c457)
private theorem r458 : R 3932692 5812756 := joinSeg r457 (seg c458)
private theorem r459 : R 3932692 5816852 := joinSeg r458 (seg c459)
private theorem r460 : R 3932692 5820948 := joinSeg r459 (seg c460)
private theorem r461 : R 3932692 5825044 := joinSeg r460 (seg c461)
private theorem r462 : R 3932692 5829140 := joinSeg r461 (seg c462)
private theorem r463 : R 3932692 5833236 := joinSeg r462 (seg c463)
private theorem r464 : R 3932692 5837332 := joinSeg r463 (seg c464)
private theorem r465 : R 3932692 5841428 := joinSeg r464 (seg c465)
private theorem r466 : R 3932692 5845524 := joinSeg r465 (seg c466)
private theorem r467 : R 3932692 5849620 := joinSeg r466 (seg c467)
private theorem r468 : R 3932692 5853716 := joinSeg r467 (seg c468)
private theorem r469 : R 3932692 5857812 := joinSeg r468 (seg c469)
private theorem r470 : R 3932692 5861908 := joinSeg r469 (seg c470)
private theorem r471 : R 3932692 5866004 := joinSeg r470 (seg c471)
private theorem r472 : R 3932692 5870100 := joinSeg r471 (seg c472)
private theorem r473 : R 3932692 5874196 := joinSeg r472 (seg c473)
private theorem r474 : R 3932692 5878292 := joinSeg r473 (seg c474)
private theorem r475 : R 3932692 5882388 := joinSeg r474 (seg c475)
private theorem r476 : R 3932692 5886484 := joinSeg r475 (seg c476)
private theorem r477 : R 3932692 5890580 := joinSeg r476 (seg c477)
private theorem r478 : R 3932692 5894676 := joinSeg r477 (seg c478)
private theorem r479 : R 3932692 5898772 := joinSeg r478 (seg c479)
private theorem r480 : R 3932692 5902868 := joinSeg r479 (seg c480)
private theorem r481 : R 3932692 5906964 := joinSeg r480 (seg c481)
private theorem r482 : R 3932692 5911060 := joinSeg r481 (seg c482)
private theorem r483 : R 3932692 5915156 := joinSeg r482 (seg c483)
private theorem r484 : R 3932692 5919252 := joinSeg r483 (seg c484)
private theorem r485 : R 3932692 5923348 := joinSeg r484 (seg c485)
private theorem r486 : R 3932692 5927444 := joinSeg r485 (seg c486)
private theorem r487 : R 3932692 5931540 := joinSeg r486 (seg c487)
private theorem r488 : R 3932692 5935636 := joinSeg r487 (seg c488)
private theorem r489 : R 3932692 5939732 := joinSeg r488 (seg c489)
private theorem r490 : R 3932692 5943828 := joinSeg r489 (seg c490)
private theorem r491 : R 3932692 5947924 := joinSeg r490 (seg c491)
private theorem r492 : R 3932692 5952020 := joinSeg r491 (seg c492)
private theorem r493 : R 3932692 5956116 := joinSeg r492 (seg c493)
private theorem r494 : R 3932692 5960212 := joinSeg r493 (seg c494)
private theorem r495 : R 3932692 5964308 := joinSeg r494 (seg c495)
private theorem r496 : R 3932692 5968404 := joinSeg r495 (seg c496)
private theorem r497 : R 3932692 5972500 := joinSeg r496 (seg c497)
private theorem r498 : R 3932692 5976596 := joinSeg r497 (seg c498)
private theorem r499 : R 3932692 5980692 := joinSeg r498 (seg c499)
private theorem r500 : R 3932692 5984788 := joinSeg r499 (seg c500)
private theorem r501 : R 3932692 5988884 := joinSeg r500 (seg c501)
private theorem r502 : R 3932692 5992980 := joinSeg r501 (seg c502)
private theorem r503 : R 3932692 5997076 := joinSeg r502 (seg c503)
private theorem r504 : R 3932692 6001172 := joinSeg r503 (seg c504)
private theorem r505 : R 3932692 6005268 := joinSeg r504 (seg c505)
private theorem r506 : R 3932692 6009364 := joinSeg r505 (seg c506)
private theorem r507 : R 3932692 6013460 := joinSeg r506 (seg c507)
private theorem r508 : R 3932692 6017556 := joinSeg r507 (seg c508)
private theorem r509 : R 3932692 6021652 := joinSeg r508 (seg c509)
private theorem r510 : R 3932692 6025748 := joinSeg r509 (seg c510)
private theorem r511 : R 3932692 6029844 := joinSeg r510 (seg c511)
private theorem r512 : R 3932692 6033940 := joinSeg r511 (seg c512)
private theorem r513 : R 3932692 6038036 := joinSeg r512 (seg c513)
private theorem r514 : R 3932692 6042132 := joinSeg r513 (seg c514)
private theorem r515 : R 3932692 6046228 := joinSeg r514 (seg c515)
private theorem r516 : R 3932692 6050324 := joinSeg r515 (seg c516)
private theorem r517 : R 3932692 6054420 := joinSeg r516 (seg c517)
private theorem r518 : R 3932692 6058516 := joinSeg r517 (seg c518)
private theorem r519 : R 3932692 6062612 := joinSeg r518 (seg c519)
private theorem r520 : R 3932692 6066708 := joinSeg r519 (seg c520)
private theorem r521 : R 3932692 6070804 := joinSeg r520 (seg c521)
private theorem r522 : R 3932692 6074900 := joinSeg r521 (seg c522)
private theorem r523 : R 3932692 6078996 := joinSeg r522 (seg c523)
private theorem r524 : R 3932692 6083092 := joinSeg r523 (seg c524)
private theorem r525 : R 3932692 6087188 := joinSeg r524 (seg c525)
private theorem r526 : R 3932692 6091284 := joinSeg r525 (seg c526)
private theorem r527 : R 3932692 6095380 := joinSeg r526 (seg c527)
private theorem r528 : R 3932692 6099476 := joinSeg r527 (seg c528)
private theorem r529 : R 3932692 6103572 := joinSeg r528 (seg c529)
private theorem r530 : R 3932692 6107668 := joinSeg r529 (seg c530)
private theorem r531 : R 3932692 6111764 := joinSeg r530 (seg c531)
private theorem r532 : R 3932692 6115860 := joinSeg r531 (seg c532)
private theorem r533 : R 3932692 6119956 := joinSeg r532 (seg c533)
private theorem r534 : R 3932692 6124052 := joinSeg r533 (seg c534)
private theorem r535 : R 3932692 6128148 := joinSeg r534 (seg c535)
private theorem r536 : R 3932692 6132244 := joinSeg r535 (seg c536)
private theorem r537 : R 3932692 6136340 := joinSeg r536 (seg c537)
private theorem r538 : R 3932692 6140436 := joinSeg r537 (seg c538)
private theorem r539 : R 3932692 6144532 := joinSeg r538 (seg c539)
private theorem r540 : R 3932692 6148628 := joinSeg r539 (seg c540)
private theorem r541 : R 3932692 6152724 := joinSeg r540 (seg c541)
private theorem r542 : R 3932692 6156820 := joinSeg r541 (seg c542)
private theorem r543 : R 3932692 6160916 := joinSeg r542 (seg c543)
private theorem r544 : R 3932692 6165012 := joinSeg r543 (seg c544)
private theorem r545 : R 3932692 6169108 := joinSeg r544 (seg c545)
private theorem r546 : R 3932692 6173204 := joinSeg r545 (seg c546)
private theorem r547 : R 3932692 6177300 := joinSeg r546 (seg c547)
private theorem r548 : R 3932692 6181396 := joinSeg r547 (seg c548)
private theorem r549 : R 3932692 6185492 := joinSeg r548 (seg c549)
private theorem r550 : R 3932692 6189588 := joinSeg r549 (seg c550)
private theorem r551 : R 3932692 6193684 := joinSeg r550 (seg c551)
private theorem r552 : R 3932692 6197780 := joinSeg r551 (seg c552)
private theorem r553 : R 3932692 6201876 := joinSeg r552 (seg c553)
private theorem r554 : R 3932692 6205972 := joinSeg r553 (seg c554)
private theorem r555 : R 3932692 6210068 := joinSeg r554 (seg c555)
private theorem r556 : R 3932692 6214164 := joinSeg r555 (seg c556)
private theorem r557 : R 3932692 6218260 := joinSeg r556 (seg c557)
private theorem r558 : R 3932692 6222356 := joinSeg r557 (seg c558)
private theorem r559 : R 3932692 6226452 := joinSeg r558 (seg c559)
private theorem r560 : R 3932692 6230548 := joinSeg r559 (seg c560)
private theorem r561 : R 3932692 6234644 := joinSeg r560 (seg c561)
private theorem r562 : R 3932692 6238740 := joinSeg r561 (seg c562)
private theorem r563 : R 3932692 6242836 := joinSeg r562 (seg c563)
private theorem r564 : R 3932692 6246932 := joinSeg r563 (seg c564)
private theorem r565 : R 3932692 6251028 := joinSeg r564 (seg c565)
private theorem r566 : R 3932692 6255124 := joinSeg r565 (seg c566)
private theorem r567 : R 3932692 6259220 := joinSeg r566 (seg c567)
private theorem r568 : R 3932692 6263316 := joinSeg r567 (seg c568)
private theorem r569 : R 3932692 6267412 := joinSeg r568 (seg c569)
private theorem r570 : R 3932692 6271508 := joinSeg r569 (seg c570)
private theorem r571 : R 3932692 6275604 := joinSeg r570 (seg c571)
private theorem r572 : R 3932692 6279700 := joinSeg r571 (seg c572)
private theorem r573 : R 3932692 6283796 := joinSeg r572 (seg c573)
private theorem r574 : R 3932692 6287892 := joinSeg r573 (seg c574)
private theorem r575 : R 3932692 6291988 := joinSeg r574 (seg c575)
private theorem r576 : R 3932692 6296084 := joinSeg r575 (seg c576)
private theorem r577 : R 3932692 6300180 := joinSeg r576 (seg c577)
private theorem r578 : R 3932692 6304276 := joinSeg r577 (seg c578)
private theorem r579 : R 3932692 6308372 := joinSeg r578 (seg c579)
private theorem r580 : R 3932692 6312468 := joinSeg r579 (seg c580)
private theorem r581 : R 3932692 6316564 := joinSeg r580 (seg c581)
private theorem r582 : R 3932692 6320660 := joinSeg r581 (seg c582)
private theorem r583 : R 3932692 6324756 := joinSeg r582 (seg c583)
private theorem r584 : R 3932692 6328852 := joinSeg r583 (seg c584)
private theorem r585 : R 3932692 6332948 := joinSeg r584 (seg c585)
private theorem r586 : R 3932692 6337044 := joinSeg r585 (seg c586)
private theorem r587 : R 3932692 6341140 := joinSeg r586 (seg c587)
private theorem r588 : R 3932692 6345236 := joinSeg r587 (seg c588)
private theorem r589 : R 3932692 6349332 := joinSeg r588 (seg c589)
private theorem r590 : R 3932692 6353428 := joinSeg r589 (seg c590)
private theorem r591 : R 3932692 6357524 := joinSeg r590 (seg c591)
private theorem r592 : R 3932692 6361620 := joinSeg r591 (seg c592)
private theorem r593 : R 3932692 6365716 := joinSeg r592 (seg c593)
private theorem r594 : R 3932692 6369812 := joinSeg r593 (seg c594)
private theorem r595 : R 3932692 6373908 := joinSeg r594 (seg c595)
private theorem r596 : R 3932692 6378004 := joinSeg r595 (seg c596)
private theorem r597 : R 3932692 6382100 := joinSeg r596 (seg c597)
private theorem r598 : R 3932692 6386196 := joinSeg r597 (seg c598)
private theorem r599 : R 3932692 6390292 := joinSeg r598 (seg c599)
private theorem r600 : R 3932692 6394388 := joinSeg r599 (seg c600)
private theorem r601 : R 3932692 6398484 := joinSeg r600 (seg c601)
private theorem r602 : R 3932692 6402580 := joinSeg r601 (seg c602)
private theorem r603 : R 3932692 6406676 := joinSeg r602 (seg c603)
private theorem r604 : R 3932692 6410772 := joinSeg r603 (seg c604)
private theorem r605 : R 3932692 6414868 := joinSeg r604 (seg c605)
private theorem r606 : R 3932692 6418964 := joinSeg r605 (seg c606)
private theorem r607 : R 3932692 6423060 := joinSeg r606 (seg c607)
private theorem r608 : R 3932692 6427156 := joinSeg r607 (seg c608)
private theorem r609 : R 3932692 6431252 := joinSeg r608 (seg c609)
private theorem r610 : R 3932692 6435348 := joinSeg r609 (seg c610)
private theorem r611 : R 3932692 6439444 := joinSeg r610 (seg c611)
private theorem r612 : R 3932692 6443540 := joinSeg r611 (seg c612)
private theorem r613 : R 3932692 6447636 := joinSeg r612 (seg c613)
private theorem r614 : R 3932692 6451732 := joinSeg r613 (seg c614)
private theorem r615 : R 3932692 6455828 := joinSeg r614 (seg c615)
private theorem r616 : R 3932692 6459924 := joinSeg r615 (seg c616)
private theorem r617 : R 3932692 6464020 := joinSeg r616 (seg c617)
private theorem r618 : R 3932692 6468116 := joinSeg r617 (seg c618)
private theorem r619 : R 3932692 6472212 := joinSeg r618 (seg c619)
private theorem r620 : R 3932692 6476308 := joinSeg r619 (seg c620)
private theorem r621 : R 3932692 6480404 := joinSeg r620 (seg c621)
private theorem r622 : R 3932692 6484500 := joinSeg r621 (seg c622)
private theorem r623 : R 3932692 6488596 := joinSeg r622 (seg c623)
private theorem r624 : R 3932692 6492692 := joinSeg r623 (seg c624)
private theorem r625 : R 3932692 6496788 := joinSeg r624 (seg c625)
private theorem r626 : R 3932692 6500884 := joinSeg r625 (seg c626)
private theorem r627 : R 3932692 6504980 := joinSeg r626 (seg c627)
private theorem r628 : R 3932692 6509076 := joinSeg r627 (seg c628)
private theorem r629 : R 3932692 6513172 := joinSeg r628 (seg c629)
private theorem r630 : R 3932692 6517268 := joinSeg r629 (seg c630)
private theorem r631 : R 3932692 6521364 := joinSeg r630 (seg c631)
private theorem r632 : R 3932692 6525460 := joinSeg r631 (seg c632)
private theorem r633 : R 3932692 6529556 := joinSeg r632 (seg c633)
private theorem r634 : R 3932692 6533652 := joinSeg r633 (seg c634)
private theorem r635 : R 3932692 6537748 := joinSeg r634 (seg c635)
private theorem r636 : R 3932692 6541844 := joinSeg r635 (seg c636)
private theorem r637 : R 3932692 6545940 := joinSeg r636 (seg c637)
private theorem r638 : R 3932692 6550036 := joinSeg r637 (seg c638)
private theorem r639 : R 3932692 6554132 := joinSeg r638 (seg c639)
private theorem r640 : R 3932692 6558228 := joinSeg r639 (seg c640)
private theorem r641 : R 3932692 6562324 := joinSeg r640 (seg c641)
private theorem r642 : R 3932692 6566420 := joinSeg r641 (seg c642)
private theorem r643 : R 3932692 6570516 := joinSeg r642 (seg c643)
private theorem r644 : R 3932692 6574612 := joinSeg r643 (seg c644)
private theorem r645 : R 3932692 6578708 := joinSeg r644 (seg c645)
private theorem r646 : R 3932692 6582804 := joinSeg r645 (seg c646)
private theorem r647 : R 3932692 6586900 := joinSeg r646 (seg c647)
private theorem r648 : R 3932692 6590996 := joinSeg r647 (seg c648)
private theorem r649 : R 3932692 6595092 := joinSeg r648 (seg c649)
private theorem r650 : R 3932692 6599188 := joinSeg r649 (seg c650)
private theorem r651 : R 3932692 6603284 := joinSeg r650 (seg c651)
private theorem r652 : R 3932692 6607380 := joinSeg r651 (seg c652)
private theorem r653 : R 3932692 6611476 := joinSeg r652 (seg c653)
private theorem r654 : R 3932692 6615572 := joinSeg r653 (seg c654)
private theorem r655 : R 3932692 6619668 := joinSeg r654 (seg c655)
private theorem r656 : R 3932692 6623764 := joinSeg r655 (seg c656)
private theorem r657 : R 3932692 6627860 := joinSeg r656 (seg c657)
private theorem r658 : R 3932692 6631956 := joinSeg r657 (seg c658)
private theorem r659 : R 3932692 6636052 := joinSeg r658 (seg c659)
private theorem r660 : R 3932692 6640148 := joinSeg r659 (seg c660)
private theorem r661 : R 3932692 6644244 := joinSeg r660 (seg c661)
private theorem r662 : R 3932692 6648340 := joinSeg r661 (seg c662)
private theorem r663 : R 3932692 6652436 := joinSeg r662 (seg c663)
private theorem r664 : R 3932692 6656532 := joinSeg r663 (seg c664)
private theorem r665 : R 3932692 6660628 := joinSeg r664 (seg c665)
private theorem r666 : R 3932692 6664724 := joinSeg r665 (seg c666)
private theorem r667 : R 3932692 6668820 := joinSeg r666 (seg c667)
private theorem r668 : R 3932692 6672916 := joinSeg r667 (seg c668)
private theorem r669 : R 3932692 6677012 := joinSeg r668 (seg c669)
private theorem r670 : R 3932692 6681108 := joinSeg r669 (seg c670)
private theorem r671 : R 3932692 6685204 := joinSeg r670 (seg c671)
private theorem r672 : R 3932692 6689300 := joinSeg r671 (seg c672)
private theorem r673 : R 3932692 6693396 := joinSeg r672 (seg c673)
private theorem r674 : R 3932692 6697492 := joinSeg r673 (seg c674)
private theorem r675 : R 3932692 6701588 := joinSeg r674 (seg c675)
private theorem r676 : R 3932692 6705684 := joinSeg r675 (seg c676)
private theorem r677 : R 3932692 6709780 := joinSeg r676 (seg c677)
private theorem r678 : R 3932692 6713876 := joinSeg r677 (seg c678)
private theorem r679 : R 3932692 6717972 := joinSeg r678 (seg c679)
private theorem r680 : R 3932692 6722068 := joinSeg r679 (seg c680)
private theorem r681 : R 3932692 6726164 := joinSeg r680 (seg c681)
private theorem r682 : R 3932692 6730260 := joinSeg r681 (seg c682)
private theorem r683 : R 3932692 6734356 := joinSeg r682 (seg c683)
private theorem r684 : R 3932692 6738452 := joinSeg r683 (seg c684)
private theorem r685 : R 3932692 6742548 := joinSeg r684 (seg c685)
private theorem r686 : R 3932692 6746644 := joinSeg r685 (seg c686)
private theorem r687 : R 3932692 6750740 := joinSeg r686 (seg c687)
private theorem r688 : R 3932692 6754836 := joinSeg r687 (seg c688)
private theorem r689 : R 3932692 6758932 := joinSeg r688 (seg c689)
private theorem r690 : R 3932692 6763028 := joinSeg r689 (seg c690)
private theorem r691 : R 3932692 6767124 := joinSeg r690 (seg c691)
private theorem r692 : R 3932692 6771220 := joinSeg r691 (seg c692)
private theorem r693 : R 3932692 6775316 := joinSeg r692 (seg c693)
private theorem r694 : R 3932692 6779412 := joinSeg r693 (seg c694)
private theorem r695 : R 3932692 6783508 := joinSeg r694 (seg c695)
private theorem r696 : R 3932692 6787604 := joinSeg r695 (seg c696)
private theorem r697 : R 3932692 6791700 := joinSeg r696 (seg c697)
private theorem r698 : R 3932692 6795796 := joinSeg r697 (seg c698)
private theorem r699 : R 3932692 6799892 := joinSeg r698 (seg c699)
private theorem r700 : R 3932692 6803988 := joinSeg r699 (seg c700)
private theorem r701 : R 3932692 6808084 := joinSeg r700 (seg c701)
private theorem r702 : R 3932692 6812180 := joinSeg r701 (seg c702)
private theorem r703 : R 3932692 6816276 := joinSeg r702 (seg c703)
private theorem r704 : R 3932692 6820372 := joinSeg r703 (seg c704)
private theorem r705 : R 3932692 6824468 := joinSeg r704 (seg c705)
private theorem r706 : R 3932692 6828564 := joinSeg r705 (seg c706)
private theorem r707 : R 3932692 6832660 := joinSeg r706 (seg c707)
private theorem r708 : R 3932692 6836756 := joinSeg r707 (seg c708)
private theorem r709 : R 3932692 6840852 := joinSeg r708 (seg c709)
private theorem r710 : R 3932692 6844948 := joinSeg r709 (seg c710)
private theorem r711 : R 3932692 6849044 := joinSeg r710 (seg c711)
private theorem r712 : R 3932692 6853140 := joinSeg r711 (seg c712)
private theorem r713 : R 3932692 6857236 := joinSeg r712 (seg c713)
private theorem r714 : R 3932692 6861332 := joinSeg r713 (seg c714)
private theorem r715 : R 3932692 6865428 := joinSeg r714 (seg c715)
private theorem r716 : R 3932692 6869524 := joinSeg r715 (seg c716)
private theorem r717 : R 3932692 6873620 := joinSeg r716 (seg c717)
private theorem r718 : R 3932692 6877716 := joinSeg r717 (seg c718)
private theorem r719 : R 3932692 6881812 := joinSeg r718 (seg c719)
private theorem r720 : R 3932692 6885908 := joinSeg r719 (seg c720)
private theorem r721 : R 3932692 6890004 := joinSeg r720 (seg c721)
private theorem r722 : R 3932692 6894100 := joinSeg r721 (seg c722)
private theorem r723 : R 3932692 6898196 := joinSeg r722 (seg c723)
private theorem r724 : R 3932692 6902292 := joinSeg r723 (seg c724)
private theorem r725 : R 3932692 6906388 := joinSeg r724 (seg c725)
private theorem r726 : R 3932692 6910484 := joinSeg r725 (seg c726)
private theorem r727 : R 3932692 6914580 := joinSeg r726 (seg c727)
private theorem r728 : R 3932692 6918676 := joinSeg r727 (seg c728)
private theorem r729 : R 3932692 6922772 := joinSeg r728 (seg c729)
private theorem r730 : R 3932692 6926868 := joinSeg r729 (seg c730)
private theorem r731 : R 3932692 6930964 := joinSeg r730 (seg c731)
private theorem r732 : R 3932692 6935060 := joinSeg r731 (seg c732)
private theorem r733 : R 3932692 6939156 := joinSeg r732 (seg c733)
private theorem r734 : R 3932692 6943252 := joinSeg r733 (seg c734)
private theorem r735 : R 3932692 6947348 := joinSeg r734 (seg c735)
private theorem r736 : R 3932692 6951444 := joinSeg r735 (seg c736)
private theorem r737 : R 3932692 6955540 := joinSeg r736 (seg c737)
private theorem r738 : R 3932692 6959636 := joinSeg r737 (seg c738)
private theorem r739 : R 3932692 6963732 := joinSeg r738 (seg c739)
private theorem r740 : R 3932692 6967828 := joinSeg r739 (seg c740)
private theorem r741 : R 3932692 6971924 := joinSeg r740 (seg c741)
private theorem r742 : R 3932692 6976020 := joinSeg r741 (seg c742)
private theorem r743 : R 3932692 6980116 := joinSeg r742 (seg c743)
private theorem r744 : R 3932692 6984212 := joinSeg r743 (seg c744)
private theorem r745 : R 3932692 6988308 := joinSeg r744 (seg c745)
private theorem r746 : R 3932692 6992404 := joinSeg r745 (seg c746)
private theorem r747 : R 3932692 6996500 := joinSeg r746 (seg c747)
private theorem r748 : R 3932692 7000596 := joinSeg r747 (seg c748)
private theorem r749 : R 3932692 7004692 := joinSeg r748 (seg c749)
private theorem r750 : R 3932692 7008788 := joinSeg r749 (seg c750)
private theorem r751 : R 3932692 7012884 := joinSeg r750 (seg c751)
private theorem r752 : R 3932692 7016980 := joinSeg r751 (seg c752)
private theorem r753 : R 3932692 7021076 := joinSeg r752 (seg c753)
private theorem r754 : R 3932692 7025172 := joinSeg r753 (seg c754)
private theorem r755 : R 3932692 7029268 := joinSeg r754 (seg c755)
private theorem r756 : R 3932692 7033364 := joinSeg r755 (seg c756)
private theorem r757 : R 3932692 7037460 := joinSeg r756 (seg c757)
private theorem r758 : R 3932692 7041556 := joinSeg r757 (seg c758)
private theorem r759 : R 3932692 7045652 := joinSeg r758 (seg c759)
private theorem r760 : R 3932692 7049748 := joinSeg r759 (seg c760)
private theorem r761 : R 3932692 7053844 := joinSeg r760 (seg c761)
private theorem r762 : R 3932692 7057940 := joinSeg r761 (seg c762)
private theorem r763 : R 3932692 7062036 := joinSeg r762 (seg c763)
private theorem r764 : R 3932692 7066132 := joinSeg r763 (seg c764)
private theorem r765 : R 3932692 7070228 := joinSeg r764 (seg c765)
private theorem r766 : R 3932692 7074324 := joinSeg r765 (seg c766)
private theorem r767 : R 3932692 7078420 := joinSeg r766 (seg c767)
private theorem r768 : R 3932692 7082516 := joinSeg r767 (seg c768)
private theorem r769 : R 3932692 7086612 := joinSeg r768 (seg c769)
private theorem r770 : R 3932692 7090708 := joinSeg r769 (seg c770)
private theorem r771 : R 3932692 7094804 := joinSeg r770 (seg c771)
private theorem r772 : R 3932692 7098900 := joinSeg r771 (seg c772)
private theorem r773 : R 3932692 7102996 := joinSeg r772 (seg c773)
private theorem r774 : R 3932692 7107092 := joinSeg r773 (seg c774)
private theorem r775 : R 3932692 7111188 := joinSeg r774 (seg c775)
private theorem r776 : R 3932692 7115284 := joinSeg r775 (seg c776)
private theorem r777 : R 3932692 7119380 := joinSeg r776 (seg c777)
private theorem r778 : R 3932692 7123476 := joinSeg r777 (seg c778)
private theorem r779 : R 3932692 7127572 := joinSeg r778 (seg c779)
private theorem r780 : R 3932692 7131668 := joinSeg r779 (seg c780)
private theorem r781 : R 3932692 7135764 := joinSeg r780 (seg c781)
private theorem r782 : R 3932692 7139860 := joinSeg r781 (seg c782)
private theorem r783 : R 3932692 7143956 := joinSeg r782 (seg c783)
private theorem r784 : R 3932692 7148052 := joinSeg r783 (seg c784)
private theorem r785 : R 3932692 7152148 := joinSeg r784 (seg c785)
private theorem r786 : R 3932692 7156244 := joinSeg r785 (seg c786)
private theorem r787 : R 3932692 7160340 := joinSeg r786 (seg c787)
private theorem r788 : R 3932692 7164436 := joinSeg r787 (seg c788)
private theorem r789 : R 3932692 7168532 := joinSeg r788 (seg c789)
private theorem r790 : R 3932692 7172628 := joinSeg r789 (seg c790)
private theorem r791 : R 3932692 7176724 := joinSeg r790 (seg c791)
private theorem r792 : R 3932692 7180820 := joinSeg r791 (seg c792)
private theorem r793 : R 3932692 7184916 := joinSeg r792 (seg c793)
private theorem r794 : R 3932692 7189012 := joinSeg r793 (seg c794)
private theorem r795 : R 3932692 7193108 := joinSeg r794 (seg c795)
private theorem r796 : R 3932692 7197204 := joinSeg r795 (seg c796)
private theorem r797 : R 3932692 7201300 := joinSeg r796 (seg c797)
private theorem r798 : R 3932692 7205396 := joinSeg r797 (seg c798)
private theorem r799 : R 3932692 7209492 := joinSeg r798 (seg c799)
private theorem r800 : R 3932692 7213588 := joinSeg r799 (seg c800)
private theorem r801 : R 3932692 7217684 := joinSeg r800 (seg c801)
private theorem r802 : R 3932692 7221780 := joinSeg r801 (seg c802)
private theorem r803 : R 3932692 7225876 := joinSeg r802 (seg c803)
private theorem r804 : R 3932692 7229972 := joinSeg r803 (seg c804)
private theorem r805 : R 3932692 7234068 := joinSeg r804 (seg c805)
private theorem r806 : R 3932692 7238164 := joinSeg r805 (seg c806)
private theorem r807 : R 3932692 7242260 := joinSeg r806 (seg c807)
private theorem r808 : R 3932692 7246356 := joinSeg r807 (seg c808)
private theorem r809 : R 3932692 7250452 := joinSeg r808 (seg c809)
private theorem r810 : R 3932692 7254548 := joinSeg r809 (seg c810)
private theorem r811 : R 3932692 7258644 := joinSeg r810 (seg c811)
private theorem r812 : R 3932692 7262740 := joinSeg r811 (seg c812)
private theorem r813 : R 3932692 7266836 := joinSeg r812 (seg c813)
private theorem r814 : R 3932692 7270932 := joinSeg r813 (seg c814)
private theorem r815 : R 3932692 7275028 := joinSeg r814 (seg c815)
private theorem r816 : R 3932692 7279124 := joinSeg r815 (seg c816)
private theorem r817 : R 3932692 7283220 := joinSeg r816 (seg c817)
private theorem r818 : R 3932692 7287316 := joinSeg r817 (seg c818)
private theorem r819 : R 3932692 7291412 := joinSeg r818 (seg c819)
private theorem r820 : R 3932692 7295508 := joinSeg r819 (seg c820)
private theorem r821 : R 3932692 7299604 := joinSeg r820 (seg c821)
private theorem r822 : R 3932692 7303700 := joinSeg r821 (seg c822)
private theorem r823 : R 3932692 7307796 := joinSeg r822 (seg c823)
private theorem r824 : R 3932692 7311892 := joinSeg r823 (seg c824)
private theorem r825 : R 3932692 7315988 := joinSeg r824 (seg c825)
private theorem r826 : R 3932692 7320084 := joinSeg r825 (seg c826)
private theorem r827 : R 3932692 7324180 := joinSeg r826 (seg c827)
private theorem r828 : R 3932692 7328276 := joinSeg r827 (seg c828)
private theorem r829 : R 3932692 7332372 := joinSeg r828 (seg c829)
private theorem r830 : R 3932692 7336468 := joinSeg r829 (seg c830)
private theorem r831 : R 3932692 7340564 := joinSeg r830 (seg c831)
private theorem r832 : R 3932692 7344660 := joinSeg r831 (seg c832)
private theorem r833 : R 3932692 7348756 := joinSeg r832 (seg c833)
private theorem r834 : R 3932692 7352852 := joinSeg r833 (seg c834)
private theorem r835 : R 3932692 7356948 := joinSeg r834 (seg c835)
private theorem r836 : R 3932692 7361044 := joinSeg r835 (seg c836)
private theorem r837 : R 3932692 7365140 := joinSeg r836 (seg c837)
private theorem r838 : R 3932692 7369236 := joinSeg r837 (seg c838)
private theorem r839 : R 3932692 7373332 := joinSeg r838 (seg c839)
private theorem r840 : R 3932692 7377428 := joinSeg r839 (seg c840)
private theorem r841 : R 3932692 7381524 := joinSeg r840 (seg c841)
private theorem r842 : R 3932692 7385620 := joinSeg r841 (seg c842)
private theorem r843 : R 3932692 7389716 := joinSeg r842 (seg c843)
private theorem r844 : R 3932692 7393812 := joinSeg r843 (seg c844)
private theorem r845 : R 3932692 7397908 := joinSeg r844 (seg c845)
private theorem r846 : R 3932692 7402004 := joinSeg r845 (seg c846)
private theorem r847 : R 3932692 7406100 := joinSeg r846 (seg c847)
private theorem r848 : R 3932692 7410196 := joinSeg r847 (seg c848)
private theorem r849 : R 3932692 7414292 := joinSeg r848 (seg c849)
private theorem r850 : R 3932692 7418388 := joinSeg r849 (seg c850)
private theorem r851 : R 3932692 7422484 := joinSeg r850 (seg c851)
private theorem r852 : R 3932692 7426580 := joinSeg r851 (seg c852)
private theorem r853 : R 3932692 7430676 := joinSeg r852 (seg c853)
private theorem r854 : R 3932692 7434772 := joinSeg r853 (seg c854)
private theorem r855 : R 3932692 7438868 := joinSeg r854 (seg c855)
private theorem r856 : R 3932692 7442964 := joinSeg r855 (seg c856)
private theorem r857 : R 3932692 7447060 := joinSeg r856 (seg c857)
private theorem r858 : R 3932692 7451156 := joinSeg r857 (seg c858)
private theorem r859 : R 3932692 7455252 := joinSeg r858 (seg c859)
private theorem r860 : R 3932692 7459348 := joinSeg r859 (seg c860)
private theorem r861 : R 3932692 7463444 := joinSeg r860 (seg c861)
private theorem r862 : R 3932692 7467540 := joinSeg r861 (seg c862)
private theorem r863 : R 3932692 7471636 := joinSeg r862 (seg c863)
private theorem r864 : R 3932692 7475732 := joinSeg r863 (seg c864)
private theorem r865 : R 3932692 7479828 := joinSeg r864 (seg c865)
private theorem r866 : R 3932692 7483924 := joinSeg r865 (seg c866)
private theorem r867 : R 3932692 7488020 := joinSeg r866 (seg c867)
private theorem r868 : R 3932692 7492116 := joinSeg r867 (seg c868)
private theorem r869 : R 3932692 7496212 := joinSeg r868 (seg c869)
private theorem r870 : R 3932692 7500308 := joinSeg r869 (seg c870)
private theorem r871 : R 3932692 7504404 := joinSeg r870 (seg c871)
private theorem r872 : R 3932692 7508500 := joinSeg r871 (seg c872)
private theorem r873 : R 3932692 7512596 := joinSeg r872 (seg c873)
private theorem r874 : R 3932692 7516692 := joinSeg r873 (seg c874)
private theorem r875 : R 3932692 7520788 := joinSeg r874 (seg c875)
private theorem r876 : R 3932692 7524884 := joinSeg r875 (seg c876)
private theorem r877 : R 3932692 7528980 := joinSeg r876 (seg c877)
private theorem r878 : R 3932692 7533076 := joinSeg r877 (seg c878)
private theorem r879 : R 3932692 7537172 := joinSeg r878 (seg c879)
private theorem r880 : R 3932692 7541268 := joinSeg r879 (seg c880)
private theorem r881 : R 3932692 7545364 := joinSeg r880 (seg c881)
private theorem r882 : R 3932692 7549460 := joinSeg r881 (seg c882)
private theorem r883 : R 3932692 7553556 := joinSeg r882 (seg c883)
private theorem r884 : R 3932692 7557652 := joinSeg r883 (seg c884)
private theorem r885 : R 3932692 7561748 := joinSeg r884 (seg c885)
private theorem r886 : R 3932692 7565844 := joinSeg r885 (seg c886)
private theorem r887 : R 3932692 7569940 := joinSeg r886 (seg c887)
private theorem r888 : R 3932692 7574036 := joinSeg r887 (seg c888)
private theorem r889 : R 3932692 7578132 := joinSeg r888 (seg c889)
private theorem r890 : R 3932692 7582228 := joinSeg r889 (seg c890)
private theorem r891 : R 3932692 7586324 := joinSeg r890 (seg c891)
private theorem r892 : R 3932692 7590420 := joinSeg r891 (seg c892)
private theorem r893 : R 3932692 7594516 := joinSeg r892 (seg c893)
private theorem r894 : R 3932692 7598612 := joinSeg r893 (seg c894)
private theorem r895 : R 3932692 7602708 := joinSeg r894 (seg c895)
private theorem r896 : R 3932692 7606804 := joinSeg r895 (seg c896)
private theorem r897 : R 3932692 7610900 := joinSeg r896 (seg c897)
private theorem r898 : R 3932692 7614996 := joinSeg r897 (seg c898)
private theorem r899 : R 3932692 7619092 := joinSeg r898 (seg c899)
private theorem r900 : R 3932692 7623188 := joinSeg r899 (seg c900)
private theorem r901 : R 3932692 7627284 := joinSeg r900 (seg c901)
private theorem r902 : R 3932692 7631380 := joinSeg r901 (seg c902)
private theorem r903 : R 3932692 7635476 := joinSeg r902 (seg c903)
private theorem r904 : R 3932692 7639572 := joinSeg r903 (seg c904)
private theorem r905 : R 3932692 7643668 := joinSeg r904 (seg c905)
private theorem r906 : R 3932692 7647764 := joinSeg r905 (seg c906)
private theorem r907 : R 3932692 7651860 := joinSeg r906 (seg c907)
private theorem r908 : R 3932692 7655956 := joinSeg r907 (seg c908)
private theorem r909 : R 3932692 7660052 := joinSeg r908 (seg c909)
private theorem r910 : R 3932692 7664148 := joinSeg r909 (seg c910)
private theorem r911 : R 3932692 7668244 := joinSeg r910 (seg c911)
private theorem r912 : R 3932692 7672340 := joinSeg r911 (seg c912)
private theorem r913 : R 3932692 7676436 := joinSeg r912 (seg c913)
private theorem r914 : R 3932692 7680532 := joinSeg r913 (seg c914)
private theorem r915 : R 3932692 7684628 := joinSeg r914 (seg c915)
private theorem r916 : R 3932692 7688724 := joinSeg r915 (seg c916)
private theorem r917 : R 3932692 7692820 := joinSeg r916 (seg c917)
private theorem r918 : R 3932692 7696916 := joinSeg r917 (seg c918)
private theorem r919 : R 3932692 7701012 := joinSeg r918 (seg c919)
private theorem r920 : R 3932692 7705108 := joinSeg r919 (seg c920)
private theorem r921 : R 3932692 7709204 := joinSeg r920 (seg c921)
private theorem r922 : R 3932692 7713300 := joinSeg r921 (seg c922)
private theorem r923 : R 3932692 7717396 := joinSeg r922 (seg c923)
private theorem r924 : R 3932692 7721492 := joinSeg r923 (seg c924)
private theorem r925 : R 3932692 7725588 := joinSeg r924 (seg c925)
private theorem r926 : R 3932692 7729684 := joinSeg r925 (seg c926)
private theorem r927 : R 3932692 7733780 := joinSeg r926 (seg c927)
private theorem r928 : R 3932692 7737876 := joinSeg r927 (seg c928)
private theorem r929 : R 3932692 7741972 := joinSeg r928 (seg c929)

theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1.H2 :=
  fun i lo hi => r929 i lo (by omega)
