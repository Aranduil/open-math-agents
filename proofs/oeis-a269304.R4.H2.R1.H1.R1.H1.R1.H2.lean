import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1

-- Credit: @vavo

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open OMA.S_oeis_a269304

private def reach (x y : ℕ) : Prop := ∃ i : ℕ, step^[i] x = y

private lemma advance {x y z : ℕ} (e : step x = y) (h : reach y z) : reach x z := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, e, hi]⟩

private lemma stopAt (x : ℕ) : reach x x := ⟨0, rfl⟩

private lemma meet {x y z : ℕ} (a : reach x z) (b : reach y z) :
    ∃ i j : ℕ, step^[i] x = step^[j] y := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨i,j,hi.trans hj.symm⟩


private lemma pf1 : (1 : ℕ).primeFactors.sup id = 0 := by simp

private lemma factor (p q a b : ℕ) (hp : p.Prime) (hq : q ≠ 0)
    (ha : q.primeFactors.sup id = a) (hb : max p a = b) :
    (p*q).primeFactors.sup id = b := by
  rw [Nat.primeFactors_mul hp.ne_zero hq, Finset.sup_union, hp.primeFactors,
    Finset.sup_singleton, ha]
  exact hb

private lemma e1 : step 1 = 3 := by unfold step; rw [pf1]; decide
private lemma pf3 : (Nat.primeFactors 3).sup id = 3 := factor 3 1 0 3 (by norm_num) (by decide) pf1 (by decide)
private lemma e3 : step 3 = 5 := by unfold step; rw [pf3]; decide
private lemma pf5 : (Nat.primeFactors 5).sup id = 5 := factor 5 1 0 5 (by norm_num) (by decide) pf1 (by decide)
private lemma e5 : step 5 = 7 := by unfold step; rw [pf5]; decide
private lemma pf7 : (Nat.primeFactors 7).sup id = 7 := factor 7 1 0 7 (by norm_num) (by decide) pf1 (by decide)
private lemma e7 : step 7 = 9 := by unfold step; rw [pf7]; decide
private lemma pf9 : (Nat.primeFactors 9).sup id = 3 := factor 3 3 3 3 (by norm_num) (by decide) pf3 (by decide)
private lemma e9 : step 9 = 13 := by unfold step; rw [pf9]; decide
private lemma pf13 : (Nat.primeFactors 13).sup id = 13 := factor 13 1 0 13 (by norm_num) (by decide) pf1 (by decide)
private lemma e13 : step 13 = 15 := by unfold step; rw [pf13]; decide
private lemma pf15 : (Nat.primeFactors 15).sup id = 5 := factor 5 3 3 5 (by norm_num) (by decide) pf3 (by decide)
private lemma e15 : step 15 = 19 := by unfold step; rw [pf15]; decide
private lemma pf19 : (Nat.primeFactors 19).sup id = 19 := factor 19 1 0 19 (by norm_num) (by decide) pf1 (by decide)
private lemma e19 : step 19 = 21 := by unfold step; rw [pf19]; decide
private lemma pf21 : (Nat.primeFactors 21).sup id = 7 := factor 7 3 3 7 (by norm_num) (by decide) pf3 (by decide)
private lemma e21 : step 21 = 25 := by unfold step; rw [pf21]; decide
private lemma pf25 : (Nat.primeFactors 25).sup id = 5 := factor 5 5 5 5 (by norm_num) (by decide) pf5 (by decide)
private lemma e25 : step 25 = 31 := by unfold step; rw [pf25]; decide
private lemma pf31 : (Nat.primeFactors 31).sup id = 31 := factor 31 1 0 31 (by norm_num) (by decide) pf1 (by decide)
private lemma e31 : step 31 = 33 := by unfold step; rw [pf31]; decide
private lemma pf33 : (Nat.primeFactors 33).sup id = 11 := factor 11 3 3 11 (by norm_num) (by decide) pf3 (by decide)
private lemma e33 : step 33 = 37 := by unfold step; rw [pf33]; decide
private lemma pf37 : (Nat.primeFactors 37).sup id = 37 := factor 37 1 0 37 (by norm_num) (by decide) pf1 (by decide)
private lemma e37 : step 37 = 39 := by unfold step; rw [pf37]; decide
private lemma pf39 : (Nat.primeFactors 39).sup id = 13 := factor 13 3 3 13 (by norm_num) (by decide) pf3 (by decide)
private lemma e39 : step 39 = 43 := by unfold step; rw [pf39]; decide
private lemma pf43 : (Nat.primeFactors 43).sup id = 43 := factor 43 1 0 43 (by norm_num) (by decide) pf1 (by decide)
private lemma e43 : step 43 = 45 := by unfold step; rw [pf43]; decide
private lemma pf45 : (Nat.primeFactors 45).sup id = 5 := factor 5 9 3 5 (by norm_num) (by decide) pf9 (by decide)
private lemma e45 : step 45 = 55 := by unfold step; rw [pf45]; decide
private lemma pf55 : (Nat.primeFactors 55).sup id = 11 := factor 11 5 5 11 (by norm_num) (by decide) pf5 (by decide)
private lemma e55 : step 55 = 61 := by unfold step; rw [pf55]; decide
private lemma pf61 : (Nat.primeFactors 61).sup id = 61 := factor 61 1 0 61 (by norm_num) (by decide) pf1 (by decide)
private lemma e61 : step 61 = 63 := by unfold step; rw [pf61]; decide
private lemma pf63 : (Nat.primeFactors 63).sup id = 7 := factor 7 9 3 7 (by norm_num) (by decide) pf9 (by decide)
private lemma e63 : step 63 = 73 := by unfold step; rw [pf63]; decide
private lemma pf73 : (Nat.primeFactors 73).sup id = 73 := factor 73 1 0 73 (by norm_num) (by decide) pf1 (by decide)
private lemma e73 : step 73 = 75 := by unfold step; rw [pf73]; decide
private lemma pf75 : (Nat.primeFactors 75).sup id = 5 := factor 5 15 5 5 (by norm_num) (by decide) pf15 (by decide)
private lemma e75 : step 75 = 91 := by unfold step; rw [pf75]; decide
private lemma pf91 : (Nat.primeFactors 91).sup id = 13 := factor 13 7 7 13 (by norm_num) (by decide) pf7 (by decide)
private lemma e91 : step 91 = 99 := by unfold step; rw [pf91]; decide
private lemma pf99 : (Nat.primeFactors 99).sup id = 11 := factor 11 9 3 11 (by norm_num) (by decide) pf9 (by decide)
private lemma e99 : step 99 = 109 := by unfold step; rw [pf99]; decide
private lemma pf109 : (Nat.primeFactors 109).sup id = 109 := factor 109 1 0 109 (by norm_num) (by decide) pf1 (by decide)
private lemma e109 : step 109 = 111 := by unfold step; rw [pf109]; decide
private lemma pf111 : (Nat.primeFactors 111).sup id = 37 := factor 37 3 3 37 (by norm_num) (by decide) pf3 (by decide)
private lemma e111 : step 111 = 115 := by unfold step; rw [pf111]; decide
private lemma pf115 : (Nat.primeFactors 115).sup id = 23 := factor 23 5 5 23 (by norm_num) (by decide) pf5 (by decide)
private lemma e115 : step 115 = 121 := by unfold step; rw [pf115]; decide
private lemma pf11 : (Nat.primeFactors 11).sup id = 11 := factor 11 1 0 11 (by norm_num) (by decide) pf1 (by decide)
private lemma pf121 : (Nat.primeFactors 121).sup id = 11 := factor 11 11 11 11 (by norm_num) (by decide) pf11 (by decide)
private lemma e121 : step 121 = 133 := by unfold step; rw [pf121]; decide
private lemma pf133 : (Nat.primeFactors 133).sup id = 19 := factor 19 7 7 19 (by norm_num) (by decide) pf7 (by decide)
private lemma e133 : step 133 = 141 := by unfold step; rw [pf133]; decide
private lemma pf141 : (Nat.primeFactors 141).sup id = 47 := factor 47 3 3 47 (by norm_num) (by decide) pf3 (by decide)
private lemma e141 : step 141 = 145 := by unfold step; rw [pf141]; decide
private lemma pf145 : (Nat.primeFactors 145).sup id = 29 := factor 29 5 5 29 (by norm_num) (by decide) pf5 (by decide)
private lemma e145 : step 145 = 151 := by unfold step; rw [pf145]; decide
private lemma pf151 : (Nat.primeFactors 151).sup id = 151 := factor 151 1 0 151 (by norm_num) (by decide) pf1 (by decide)
private lemma e151 : step 151 = 153 := by unfold step; rw [pf151]; decide
private lemma pf153 : (Nat.primeFactors 153).sup id = 17 := factor 17 9 3 17 (by norm_num) (by decide) pf9 (by decide)
private lemma e153 : step 153 = 163 := by unfold step; rw [pf153]; decide
private lemma pf157 : (Nat.primeFactors 157).sup id = 157 := factor 157 1 0 157 (by norm_num) (by decide) pf1 (by decide)
private lemma e157 : step 157 = 159 := by unfold step; rw [pf157]; decide
private lemma pf159 : (Nat.primeFactors 159).sup id = 53 := factor 53 3 3 53 (by norm_num) (by decide) pf3 (by decide)
private lemma e159 : step 159 = 163 := by unfold step; rw [pf159]; decide
private lemma pf163 : (Nat.primeFactors 163).sup id = 163 := factor 163 1 0 163 (by norm_num) (by decide) pf1 (by decide)
private lemma e163 : step 163 = 165 := by unfold step; rw [pf163]; decide
private lemma pf165 : (Nat.primeFactors 165).sup id = 11 := factor 11 15 5 11 (by norm_num) (by decide) pf15 (by decide)
private lemma e165 : step 165 = 181 := by unfold step; rw [pf165]; decide
private lemma pf167 : (Nat.primeFactors 167).sup id = 167 := factor 167 1 0 167 (by norm_num) (by decide) pf1 (by decide)
private lemma e167 : step 167 = 169 := by unfold step; rw [pf167]; decide
private lemma pf169 : (Nat.primeFactors 169).sup id = 13 := factor 13 13 13 13 (by norm_num) (by decide) pf13 (by decide)
private lemma e169 : step 169 = 183 := by unfold step; rw [pf169]; decide
private lemma pf173 : (Nat.primeFactors 173).sup id = 173 := factor 173 1 0 173 (by norm_num) (by decide) pf1 (by decide)
private lemma e173 : step 173 = 175 := by unfold step; rw [pf173]; decide
private lemma pf175 : (Nat.primeFactors 175).sup id = 7 := factor 7 25 5 7 (by norm_num) (by decide) pf25 (by decide)
private lemma e175 : step 175 = 201 := by unfold step; rw [pf175]; decide
private lemma pf181 : (Nat.primeFactors 181).sup id = 181 := factor 181 1 0 181 (by norm_num) (by decide) pf1 (by decide)
private lemma e181 : step 181 = 183 := by unfold step; rw [pf181]; decide
private lemma pf183 : (Nat.primeFactors 183).sup id = 61 := factor 61 3 3 61 (by norm_num) (by decide) pf3 (by decide)
private lemma e183 : step 183 = 187 := by unfold step; rw [pf183]; decide
private lemma pf187 : (Nat.primeFactors 187).sup id = 17 := factor 17 11 11 17 (by norm_num) (by decide) pf11 (by decide)
private lemma e187 : step 187 = 199 := by unfold step; rw [pf187]; decide
private lemma pf193 : (Nat.primeFactors 193).sup id = 193 := factor 193 1 0 193 (by norm_num) (by decide) pf1 (by decide)
private lemma e193 : step 193 = 195 := by unfold step; rw [pf193]; decide
private lemma pf195 : (Nat.primeFactors 195).sup id = 13 := factor 13 15 5 13 (by norm_num) (by decide) pf15 (by decide)
private lemma e195 : step 195 = 211 := by unfold step; rw [pf195]; decide
private lemma pf199 : (Nat.primeFactors 199).sup id = 199 := factor 199 1 0 199 (by norm_num) (by decide) pf1 (by decide)
private lemma e199 : step 199 = 201 := by unfold step; rw [pf199]; decide
private lemma pf201 : (Nat.primeFactors 201).sup id = 67 := factor 67 3 3 67 (by norm_num) (by decide) pf3 (by decide)
private lemma e201 : step 201 = 205 := by unfold step; rw [pf201]; decide
private lemma pf205 : (Nat.primeFactors 205).sup id = 41 := factor 41 5 5 41 (by norm_num) (by decide) pf5 (by decide)
private lemma e205 : step 205 = 211 := by unfold step; rw [pf205]; decide
private lemma pf211 : (Nat.primeFactors 211).sup id = 211 := factor 211 1 0 211 (by norm_num) (by decide) pf1 (by decide)
private lemma e211 : step 211 = 213 := by unfold step; rw [pf211]; decide
private lemma pf213 : (Nat.primeFactors 213).sup id = 71 := factor 71 3 3 71 (by norm_num) (by decide) pf3 (by decide)
private lemma e213 : step 213 = 217 := by unfold step; rw [pf213]; decide
private lemma pf217 : (Nat.primeFactors 217).sup id = 31 := factor 31 7 7 31 (by norm_num) (by decide) pf7 (by decide)
private lemma e217 : step 217 = 225 := by unfold step; rw [pf217]; decide
private lemma pf223 : (Nat.primeFactors 223).sup id = 223 := factor 223 1 0 223 (by norm_num) (by decide) pf1 (by decide)
private lemma e223 : step 223 = 225 := by unfold step; rw [pf223]; decide
private lemma pf225 : (Nat.primeFactors 225).sup id = 5 := factor 5 45 5 5 (by norm_num) (by decide) pf45 (by decide)
private lemma e225 : step 225 = 271 := by unfold step; rw [pf225]; decide
private lemma pf229 : (Nat.primeFactors 229).sup id = 229 := factor 229 1 0 229 (by norm_num) (by decide) pf1 (by decide)
private lemma e229 : step 229 = 231 := by unfold step; rw [pf229]; decide
private lemma pf231 : (Nat.primeFactors 231).sup id = 11 := factor 11 21 7 11 (by norm_num) (by decide) pf21 (by decide)
private lemma e231 : step 231 = 253 := by unfold step; rw [pf231]; decide
private lemma pf233 : (Nat.primeFactors 233).sup id = 233 := factor 233 1 0 233 (by norm_num) (by decide) pf1 (by decide)
private lemma e233 : step 233 = 235 := by unfold step; rw [pf233]; decide
private lemma pf235 : (Nat.primeFactors 235).sup id = 47 := factor 47 5 5 47 (by norm_num) (by decide) pf5 (by decide)
private lemma e235 : step 235 = 241 := by unfold step; rw [pf235]; decide
private lemma pf241 : (Nat.primeFactors 241).sup id = 241 := factor 241 1 0 241 (by norm_num) (by decide) pf1 (by decide)
private lemma e241 : step 241 = 243 := by unfold step; rw [pf241]; decide
private lemma pf27 : (Nat.primeFactors 27).sup id = 3 := factor 3 9 3 3 (by norm_num) (by decide) pf9 (by decide)
private lemma pf81 : (Nat.primeFactors 81).sup id = 3 := factor 3 27 3 3 (by norm_num) (by decide) pf27 (by decide)
private lemma pf243 : (Nat.primeFactors 243).sup id = 3 := factor 3 81 3 3 (by norm_num) (by decide) pf81 (by decide)
private lemma e243 : step 243 = 325 := by unfold step; rw [pf243]; decide
private lemma pf251 : (Nat.primeFactors 251).sup id = 251 := factor 251 1 0 251 (by norm_num) (by decide) pf1 (by decide)
private lemma e251 : step 251 = 253 := by unfold step; rw [pf251]; decide
private lemma pf253 : (Nat.primeFactors 253).sup id = 23 := factor 23 11 11 23 (by norm_num) (by decide) pf11 (by decide)
private lemma e253 : step 253 = 265 := by unfold step; rw [pf253]; decide
private lemma pf257 : (Nat.primeFactors 257).sup id = 257 := factor 257 1 0 257 (by norm_num) (by decide) pf1 (by decide)
private lemma e257 : step 257 = 259 := by unfold step; rw [pf257]; decide
private lemma pf259 : (Nat.primeFactors 259).sup id = 37 := factor 37 7 7 37 (by norm_num) (by decide) pf7 (by decide)
private lemma e259 : step 259 = 267 := by unfold step; rw [pf259]; decide
private lemma pf263 : (Nat.primeFactors 263).sup id = 263 := factor 263 1 0 263 (by norm_num) (by decide) pf1 (by decide)
private lemma e263 : step 263 = 265 := by unfold step; rw [pf263]; decide
private lemma pf265 : (Nat.primeFactors 265).sup id = 53 := factor 53 5 5 53 (by norm_num) (by decide) pf5 (by decide)
private lemma e265 : step 265 = 271 := by unfold step; rw [pf265]; decide
private lemma pf267 : (Nat.primeFactors 267).sup id = 89 := factor 89 3 3 89 (by norm_num) (by decide) pf3 (by decide)
private lemma e267 : step 267 = 271 := by unfold step; rw [pf267]; decide
private lemma pf271 : (Nat.primeFactors 271).sup id = 271 := factor 271 1 0 271 (by norm_num) (by decide) pf1 (by decide)
private lemma e271 : step 271 = 273 := by unfold step; rw [pf271]; decide
private lemma pf273 : (Nat.primeFactors 273).sup id = 13 := factor 13 21 7 13 (by norm_num) (by decide) pf21 (by decide)
private lemma e273 : step 273 = 295 := by unfold step; rw [pf273]; decide
private lemma pf277 : (Nat.primeFactors 277).sup id = 277 := factor 277 1 0 277 (by norm_num) (by decide) pf1 (by decide)
private lemma e277 : step 277 = 279 := by unfold step; rw [pf277]; decide
private lemma pf279 : (Nat.primeFactors 279).sup id = 31 := factor 31 9 3 31 (by norm_num) (by decide) pf9 (by decide)
private lemma e279 : step 279 = 289 := by unfold step; rw [pf279]; decide
private lemma pf283 : (Nat.primeFactors 283).sup id = 283 := factor 283 1 0 283 (by norm_num) (by decide) pf1 (by decide)
private lemma e283 : step 283 = 285 := by unfold step; rw [pf283]; decide
private lemma pf285 : (Nat.primeFactors 285).sup id = 19 := factor 19 15 5 19 (by norm_num) (by decide) pf15 (by decide)
private lemma e285 : step 285 = 301 := by unfold step; rw [pf285]; decide
private lemma pf17 : (Nat.primeFactors 17).sup id = 17 := factor 17 1 0 17 (by norm_num) (by decide) pf1 (by decide)
private lemma pf289 : (Nat.primeFactors 289).sup id = 17 := factor 17 17 17 17 (by norm_num) (by decide) pf17 (by decide)
private lemma e289 : step 289 = 307 := by unfold step; rw [pf289]; decide
private lemma pf293 : (Nat.primeFactors 293).sup id = 293 := factor 293 1 0 293 (by norm_num) (by decide) pf1 (by decide)
private lemma e293 : step 293 = 295 := by unfold step; rw [pf293]; decide
private lemma pf295 : (Nat.primeFactors 295).sup id = 59 := factor 59 5 5 59 (by norm_num) (by decide) pf5 (by decide)
private lemma e295 : step 295 = 301 := by unfold step; rw [pf295]; decide
private lemma pf301 : (Nat.primeFactors 301).sup id = 43 := factor 43 7 7 43 (by norm_num) (by decide) pf7 (by decide)
private lemma e301 : step 301 = 309 := by unfold step; rw [pf301]; decide
private lemma pf307 : (Nat.primeFactors 307).sup id = 307 := factor 307 1 0 307 (by norm_num) (by decide) pf1 (by decide)
private lemma e307 : step 307 = 309 := by unfold step; rw [pf307]; decide
private lemma pf309 : (Nat.primeFactors 309).sup id = 103 := factor 103 3 3 103 (by norm_num) (by decide) pf3 (by decide)
private lemma e309 : step 309 = 313 := by unfold step; rw [pf309]; decide
private lemma pf313 : (Nat.primeFactors 313).sup id = 313 := factor 313 1 0 313 (by norm_num) (by decide) pf1 (by decide)
private lemma e313 : step 313 = 315 := by unfold step; rw [pf313]; decide
private lemma pf315 : (Nat.primeFactors 315).sup id = 7 := factor 7 45 5 7 (by norm_num) (by decide) pf45 (by decide)
private lemma e315 : step 315 = 361 := by unfold step; rw [pf315]; decide
private lemma pf325 : (Nat.primeFactors 325).sup id = 13 := factor 13 25 5 13 (by norm_num) (by decide) pf25 (by decide)
private lemma e325 : step 325 = 351 := by unfold step; rw [pf325]; decide
private lemma pf351 : (Nat.primeFactors 351).sup id = 13 := factor 13 27 3 13 (by norm_num) (by decide) pf27 (by decide)
private lemma e351 : step 351 = 379 := by unfold step; rw [pf351]; decide
private lemma pf361 : (Nat.primeFactors 361).sup id = 19 := factor 19 19 19 19 (by norm_num) (by decide) pf19 (by decide)
private lemma e361 : step 361 = 381 := by unfold step; rw [pf361]; decide
private lemma pf379 : (Nat.primeFactors 379).sup id = 379 := factor 379 1 0 379 (by norm_num) (by decide) pf1 (by decide)
private lemma e379 : step 379 = 381 := by unfold step; rw [pf379]; decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1.H2 := by
  intro p lo hi hp h
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e157 (advance e159 (stopAt 163)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (stopAt 163)))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (stopAt 163)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (stopAt 163)))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e167 (advance e169 (stopAt 183)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (stopAt 183))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e173 (advance e175 (stopAt 201)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (stopAt 201)))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 181)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (stopAt 181)))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e193 (advance e195 (stopAt 211)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211)))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 199)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (stopAt 199))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (stopAt 211)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211)))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e223 (stopAt 225))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (stopAt 225))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e229 (advance e231 (advance e253 (advance e265 (stopAt 271)))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e233 (advance e235 (advance e241 (advance e243 (advance e325 (advance e351 (advance e379 (stopAt 381))))))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e241 (advance e243 (advance e325 (advance e351 (advance e379 (stopAt 381))))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e251 (advance e253 (advance e265 (stopAt 271))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e257 (advance e259 (advance e267 (stopAt 271))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e263 (advance e265 (stopAt 271)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 271)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e277 (advance e279 (advance e289 (advance e307 (stopAt 309)))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (stopAt 309)))))))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e283 (advance e285 (stopAt 301)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (stopAt 301))))))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e293 (stopAt 295))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (stopAt 295)))))))))))))))))))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
