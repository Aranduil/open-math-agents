import OMAReductions.R_oeis_a047160_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R2.H2.R1.H2.R1 at n = 10451 (cases in [10302, 10451]). -/

namespace OMA.R_oeis_a047160_R2_H2_R1_H2_R1_H2_R1

private theorem exists_10302 : ∃ m : ℕ, m ≤ 10302 ∧ (10302 - m).Prime ∧ (10302 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10303 : ∃ m : ℕ, m ≤ 10303 ∧ (10303 - m).Prime ∧ (10303 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10304 : ∃ m : ℕ, m ≤ 10304 ∧ (10304 - m).Prime ∧ (10304 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10305 : ∃ m : ℕ, m ≤ 10305 ∧ (10305 - m).Prime ∧ (10305 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10306 : ∃ m : ℕ, m ≤ 10306 ∧ (10306 - m).Prime ∧ (10306 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10307 : ∃ m : ℕ, m ≤ 10307 ∧ (10307 - m).Prime ∧ (10307 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10308 : ∃ m : ℕ, m ≤ 10308 ∧ (10308 - m).Prime ∧ (10308 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10309 : ∃ m : ℕ, m ≤ 10309 ∧ (10309 - m).Prime ∧ (10309 + m).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10310 : ∃ m : ℕ, m ≤ 10310 ∧ (10310 - m).Prime ∧ (10310 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10311 : ∃ m : ℕ, m ≤ 10311 ∧ (10311 - m).Prime ∧ (10311 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10312 : ∃ m : ℕ, m ≤ 10312 ∧ (10312 - m).Prime ∧ (10312 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10313 : ∃ m : ℕ, m ≤ 10313 ∧ (10313 - m).Prime ∧ (10313 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10314 : ∃ m : ℕ, m ≤ 10314 ∧ (10314 - m).Prime ∧ (10314 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10315 : ∃ m : ℕ, m ≤ 10315 ∧ (10315 - m).Prime ∧ (10315 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10316 : ∃ m : ℕ, m ≤ 10316 ∧ (10316 - m).Prime ∧ (10316 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10317 : ∃ m : ℕ, m ≤ 10317 ∧ (10317 - m).Prime ∧ (10317 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10318 : ∃ m : ℕ, m ≤ 10318 ∧ (10318 - m).Prime ∧ (10318 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10319 : ∃ m : ℕ, m ≤ 10319 ∧ (10319 - m).Prime ∧ (10319 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10320 : ∃ m : ℕ, m ≤ 10320 ∧ (10320 - m).Prime ∧ (10320 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10321 : ∃ m : ℕ, m ≤ 10321 ∧ (10321 - m).Prime ∧ (10321 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10322 : ∃ m : ℕ, m ≤ 10322 ∧ (10322 - m).Prime ∧ (10322 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10323 : ∃ m : ℕ, m ≤ 10323 ∧ (10323 - m).Prime ∧ (10323 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10324 : ∃ m : ℕ, m ≤ 10324 ∧ (10324 - m).Prime ∧ (10324 + m).Prime :=
  ⟨315, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10325 : ∃ m : ℕ, m ≤ 10325 ∧ (10325 - m).Prime ∧ (10325 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10326 : ∃ m : ℕ, m ≤ 10326 ∧ (10326 - m).Prime ∧ (10326 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10327 : ∃ m : ℕ, m ≤ 10327 ∧ (10327 - m).Prime ∧ (10327 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10328 : ∃ m : ℕ, m ≤ 10328 ∧ (10328 - m).Prime ∧ (10328 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10329 : ∃ m : ℕ, m ≤ 10329 ∧ (10329 - m).Prime ∧ (10329 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10330 : ∃ m : ℕ, m ≤ 10330 ∧ (10330 - m).Prime ∧ (10330 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10331 : ∃ m : ℕ, m ≤ 10331 ∧ (10331 - m).Prime ∧ (10331 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10332 : ∃ m : ℕ, m ≤ 10332 ∧ (10332 - m).Prime ∧ (10332 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10333 : ∃ m : ℕ, m ≤ 10333 ∧ (10333 - m).Prime ∧ (10333 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10334 : ∃ m : ℕ, m ≤ 10334 ∧ (10334 - m).Prime ∧ (10334 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10335 : ∃ m : ℕ, m ≤ 10335 ∧ (10335 - m).Prime ∧ (10335 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10336 : ∃ m : ℕ, m ≤ 10336 ∧ (10336 - m).Prime ∧ (10336 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10337 : ∃ m : ℕ, m ≤ 10337 ∧ (10337 - m).Prime ∧ (10337 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10338 : ∃ m : ℕ, m ≤ 10338 ∧ (10338 - m).Prime ∧ (10338 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10339 : ∃ m : ℕ, m ≤ 10339 ∧ (10339 - m).Prime ∧ (10339 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10340 : ∃ m : ℕ, m ≤ 10340 ∧ (10340 - m).Prime ∧ (10340 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10341 : ∃ m : ℕ, m ≤ 10341 ∧ (10341 - m).Prime ∧ (10341 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10342 : ∃ m : ℕ, m ≤ 10342 ∧ (10342 - m).Prime ∧ (10342 + m).Prime :=
  ⟨369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10343 : ∃ m : ℕ, m ≤ 10343 ∧ (10343 - m).Prime ∧ (10343 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10344 : ∃ m : ℕ, m ≤ 10344 ∧ (10344 - m).Prime ∧ (10344 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10345 : ∃ m : ℕ, m ≤ 10345 ∧ (10345 - m).Prime ∧ (10345 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10346 : ∃ m : ℕ, m ≤ 10346 ∧ (10346 - m).Prime ∧ (10346 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10347 : ∃ m : ℕ, m ≤ 10347 ∧ (10347 - m).Prime ∧ (10347 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10348 : ∃ m : ℕ, m ≤ 10348 ∧ (10348 - m).Prime ∧ (10348 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10349 : ∃ m : ℕ, m ≤ 10349 ∧ (10349 - m).Prime ∧ (10349 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10350 : ∃ m : ℕ, m ≤ 10350 ∧ (10350 - m).Prime ∧ (10350 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10351 : ∃ m : ℕ, m ≤ 10351 ∧ (10351 - m).Prime ∧ (10351 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10352 : ∃ m : ℕ, m ≤ 10352 ∧ (10352 - m).Prime ∧ (10352 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10353 : ∃ m : ℕ, m ≤ 10353 ∧ (10353 - m).Prime ∧ (10353 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10354 : ∃ m : ℕ, m ≤ 10354 ∧ (10354 - m).Prime ∧ (10354 + m).Prime :=
  ⟨177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10355 : ∃ m : ℕ, m ≤ 10355 ∧ (10355 - m).Prime ∧ (10355 + m).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10356 : ∃ m : ℕ, m ≤ 10356 ∧ (10356 - m).Prime ∧ (10356 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10357 : ∃ m : ℕ, m ≤ 10357 ∧ (10357 - m).Prime ∧ (10357 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10358 : ∃ m : ℕ, m ≤ 10358 ∧ (10358 - m).Prime ∧ (10358 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10359 : ∃ m : ℕ, m ≤ 10359 ∧ (10359 - m).Prime ∧ (10359 + m).Prime :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10360 : ∃ m : ℕ, m ≤ 10360 ∧ (10360 - m).Prime ∧ (10360 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10361 : ∃ m : ℕ, m ≤ 10361 ∧ (10361 - m).Prime ∧ (10361 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10362 : ∃ m : ℕ, m ≤ 10362 ∧ (10362 - m).Prime ∧ (10362 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10363 : ∃ m : ℕ, m ≤ 10363 ∧ (10363 - m).Prime ∧ (10363 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10364 : ∃ m : ℕ, m ≤ 10364 ∧ (10364 - m).Prime ∧ (10364 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10365 : ∃ m : ℕ, m ≤ 10365 ∧ (10365 - m).Prime ∧ (10365 + m).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10366 : ∃ m : ℕ, m ≤ 10366 ∧ (10366 - m).Prime ∧ (10366 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10367 : ∃ m : ℕ, m ≤ 10367 ∧ (10367 - m).Prime ∧ (10367 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10368 : ∃ m : ℕ, m ≤ 10368 ∧ (10368 - m).Prime ∧ (10368 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10369 : ∃ m : ℕ, m ≤ 10369 ∧ (10369 - m).Prime ∧ (10369 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10370 : ∃ m : ℕ, m ≤ 10370 ∧ (10370 - m).Prime ∧ (10370 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10371 : ∃ m : ℕ, m ≤ 10371 ∧ (10371 - m).Prime ∧ (10371 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10372 : ∃ m : ℕ, m ≤ 10372 ∧ (10372 - m).Prime ∧ (10372 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10373 : ∃ m : ℕ, m ≤ 10373 ∧ (10373 - m).Prime ∧ (10373 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10374 : ∃ m : ℕ, m ≤ 10374 ∧ (10374 - m).Prime ∧ (10374 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10375 : ∃ m : ℕ, m ≤ 10375 ∧ (10375 - m).Prime ∧ (10375 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10376 : ∃ m : ℕ, m ≤ 10376 ∧ (10376 - m).Prime ∧ (10376 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10377 : ∃ m : ℕ, m ≤ 10377 ∧ (10377 - m).Prime ∧ (10377 + m).Prime :=
  ⟨56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10378 : ∃ m : ℕ, m ≤ 10378 ∧ (10378 - m).Prime ∧ (10378 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10379 : ∃ m : ℕ, m ≤ 10379 ∧ (10379 - m).Prime ∧ (10379 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10380 : ∃ m : ℕ, m ≤ 10380 ∧ (10380 - m).Prime ∧ (10380 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10381 : ∃ m : ℕ, m ≤ 10381 ∧ (10381 - m).Prime ∧ (10381 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10382 : ∃ m : ℕ, m ≤ 10382 ∧ (10382 - m).Prime ∧ (10382 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10383 : ∃ m : ℕ, m ≤ 10383 ∧ (10383 - m).Prime ∧ (10383 + m).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10384 : ∃ m : ℕ, m ≤ 10384 ∧ (10384 - m).Prime ∧ (10384 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10385 : ∃ m : ℕ, m ≤ 10385 ∧ (10385 - m).Prime ∧ (10385 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10386 : ∃ m : ℕ, m ≤ 10386 ∧ (10386 - m).Prime ∧ (10386 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10387 : ∃ m : ℕ, m ≤ 10387 ∧ (10387 - m).Prime ∧ (10387 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10388 : ∃ m : ℕ, m ≤ 10388 ∧ (10388 - m).Prime ∧ (10388 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10389 : ∃ m : ℕ, m ≤ 10389 ∧ (10389 - m).Prime ∧ (10389 + m).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10390 : ∃ m : ℕ, m ≤ 10390 ∧ (10390 - m).Prime ∧ (10390 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10391 : ∃ m : ℕ, m ≤ 10391 ∧ (10391 - m).Prime ∧ (10391 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10392 : ∃ m : ℕ, m ≤ 10392 ∧ (10392 - m).Prime ∧ (10392 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10393 : ∃ m : ℕ, m ≤ 10393 ∧ (10393 - m).Prime ∧ (10393 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10394 : ∃ m : ℕ, m ≤ 10394 ∧ (10394 - m).Prime ∧ (10394 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10395 : ∃ m : ℕ, m ≤ 10395 ∧ (10395 - m).Prime ∧ (10395 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10396 : ∃ m : ℕ, m ≤ 10396 ∧ (10396 - m).Prime ∧ (10396 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10397 : ∃ m : ℕ, m ≤ 10397 ∧ (10397 - m).Prime ∧ (10397 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10398 : ∃ m : ℕ, m ≤ 10398 ∧ (10398 - m).Prime ∧ (10398 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10399 : ∃ m : ℕ, m ≤ 10399 ∧ (10399 - m).Prime ∧ (10399 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10400 : ∃ m : ℕ, m ≤ 10400 ∧ (10400 - m).Prime ∧ (10400 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10401 : ∃ m : ℕ, m ≤ 10401 ∧ (10401 - m).Prime ∧ (10401 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10402 : ∃ m : ℕ, m ≤ 10402 ∧ (10402 - m).Prime ∧ (10402 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10403 : ∃ m : ℕ, m ≤ 10403 ∧ (10403 - m).Prime ∧ (10403 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10404 : ∃ m : ℕ, m ≤ 10404 ∧ (10404 - m).Prime ∧ (10404 + m).Prime :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10405 : ∃ m : ℕ, m ≤ 10405 ∧ (10405 - m).Prime ∧ (10405 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10406 : ∃ m : ℕ, m ≤ 10406 ∧ (10406 - m).Prime ∧ (10406 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10407 : ∃ m : ℕ, m ≤ 10407 ∧ (10407 - m).Prime ∧ (10407 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10408 : ∃ m : ℕ, m ≤ 10408 ∧ (10408 - m).Prime ∧ (10408 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10409 : ∃ m : ℕ, m ≤ 10409 ∧ (10409 - m).Prime ∧ (10409 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10410 : ∃ m : ℕ, m ≤ 10410 ∧ (10410 - m).Prime ∧ (10410 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10411 : ∃ m : ℕ, m ≤ 10411 ∧ (10411 - m).Prime ∧ (10411 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10412 : ∃ m : ℕ, m ≤ 10412 ∧ (10412 - m).Prime ∧ (10412 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10413 : ∃ m : ℕ, m ≤ 10413 ∧ (10413 - m).Prime ∧ (10413 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10414 : ∃ m : ℕ, m ≤ 10414 ∧ (10414 - m).Prime ∧ (10414 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10415 : ∃ m : ℕ, m ≤ 10415 ∧ (10415 - m).Prime ∧ (10415 + m).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10416 : ∃ m : ℕ, m ≤ 10416 ∧ (10416 - m).Prime ∧ (10416 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10417 : ∃ m : ℕ, m ≤ 10417 ∧ (10417 - m).Prime ∧ (10417 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10418 : ∃ m : ℕ, m ≤ 10418 ∧ (10418 - m).Prime ∧ (10418 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10419 : ∃ m : ℕ, m ≤ 10419 ∧ (10419 - m).Prime ∧ (10419 + m).Prime :=
  ⟨82, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10420 : ∃ m : ℕ, m ≤ 10420 ∧ (10420 - m).Prime ∧ (10420 + m).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10421 : ∃ m : ℕ, m ≤ 10421 ∧ (10421 - m).Prime ∧ (10421 + m).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10422 : ∃ m : ℕ, m ≤ 10422 ∧ (10422 - m).Prime ∧ (10422 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10423 : ∃ m : ℕ, m ≤ 10423 ∧ (10423 - m).Prime ∧ (10423 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10424 : ∃ m : ℕ, m ≤ 10424 ∧ (10424 - m).Prime ∧ (10424 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10425 : ∃ m : ℕ, m ≤ 10425 ∧ (10425 - m).Prime ∧ (10425 + m).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10426 : ∃ m : ℕ, m ≤ 10426 ∧ (10426 - m).Prime ∧ (10426 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10427 : ∃ m : ℕ, m ≤ 10427 ∧ (10427 - m).Prime ∧ (10427 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10428 : ∃ m : ℕ, m ≤ 10428 ∧ (10428 - m).Prime ∧ (10428 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10429 : ∃ m : ℕ, m ≤ 10429 ∧ (10429 - m).Prime ∧ (10429 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10430 : ∃ m : ℕ, m ≤ 10430 ∧ (10430 - m).Prime ∧ (10430 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10431 : ∃ m : ℕ, m ≤ 10431 ∧ (10431 - m).Prime ∧ (10431 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10432 : ∃ m : ℕ, m ≤ 10432 ∧ (10432 - m).Prime ∧ (10432 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10433 : ∃ m : ℕ, m ≤ 10433 ∧ (10433 - m).Prime ∧ (10433 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10434 : ∃ m : ℕ, m ≤ 10434 ∧ (10434 - m).Prime ∧ (10434 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10435 : ∃ m : ℕ, m ≤ 10435 ∧ (10435 - m).Prime ∧ (10435 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10436 : ∃ m : ℕ, m ≤ 10436 ∧ (10436 - m).Prime ∧ (10436 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10437 : ∃ m : ℕ, m ≤ 10437 ∧ (10437 - m).Prime ∧ (10437 + m).Prime :=
  ⟨94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10438 : ∃ m : ℕ, m ≤ 10438 ∧ (10438 - m).Prime ∧ (10438 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10439 : ∃ m : ℕ, m ≤ 10439 ∧ (10439 - m).Prime ∧ (10439 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10440 : ∃ m : ℕ, m ≤ 10440 ∧ (10440 - m).Prime ∧ (10440 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10441 : ∃ m : ℕ, m ≤ 10441 ∧ (10441 - m).Prime ∧ (10441 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10442 : ∃ m : ℕ, m ≤ 10442 ∧ (10442 - m).Prime ∧ (10442 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10443 : ∃ m : ℕ, m ≤ 10443 ∧ (10443 - m).Prime ∧ (10443 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10444 : ∃ m : ℕ, m ≤ 10444 ∧ (10444 - m).Prime ∧ (10444 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10445 : ∃ m : ℕ, m ≤ 10445 ∧ (10445 - m).Prime ∧ (10445 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10446 : ∃ m : ℕ, m ≤ 10446 ∧ (10446 - m).Prime ∧ (10446 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10447 : ∃ m : ℕ, m ≤ 10447 ∧ (10447 - m).Prime ∧ (10447 + m).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10448 : ∃ m : ℕ, m ≤ 10448 ∧ (10448 - m).Prime ∧ (10448 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10449 : ∃ m : ℕ, m ≤ 10449 ∧ (10449 - m).Prime ∧ (10449 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10450 : ∃ m : ℕ, m ≤ 10450 ∧ (10450 - m).Prime ∧ (10450 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10451 : ∃ m : ℕ, m ≤ 10451 ∧ (10451 - m).Prime ∧ (10451 + m).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num⟩

private theorem block_10302_10326 (n : ℕ) (hlo : 10302 ≤ n) (hhi : n ≤ 10326) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10302
  · exact exists_10303
  · exact exists_10304
  · exact exists_10305
  · exact exists_10306
  · exact exists_10307
  · exact exists_10308
  · exact exists_10309
  · exact exists_10310
  · exact exists_10311
  · exact exists_10312
  · exact exists_10313
  · exact exists_10314
  · exact exists_10315
  · exact exists_10316
  · exact exists_10317
  · exact exists_10318
  · exact exists_10319
  · exact exists_10320
  · exact exists_10321
  · exact exists_10322
  · exact exists_10323
  · exact exists_10324
  · exact exists_10325
  · exact exists_10326
private theorem block_10327_10351 (n : ℕ) (hlo : 10327 ≤ n) (hhi : n ≤ 10351) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10327
  · exact exists_10328
  · exact exists_10329
  · exact exists_10330
  · exact exists_10331
  · exact exists_10332
  · exact exists_10333
  · exact exists_10334
  · exact exists_10335
  · exact exists_10336
  · exact exists_10337
  · exact exists_10338
  · exact exists_10339
  · exact exists_10340
  · exact exists_10341
  · exact exists_10342
  · exact exists_10343
  · exact exists_10344
  · exact exists_10345
  · exact exists_10346
  · exact exists_10347
  · exact exists_10348
  · exact exists_10349
  · exact exists_10350
  · exact exists_10351
private theorem block_10352_10376 (n : ℕ) (hlo : 10352 ≤ n) (hhi : n ≤ 10376) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10352
  · exact exists_10353
  · exact exists_10354
  · exact exists_10355
  · exact exists_10356
  · exact exists_10357
  · exact exists_10358
  · exact exists_10359
  · exact exists_10360
  · exact exists_10361
  · exact exists_10362
  · exact exists_10363
  · exact exists_10364
  · exact exists_10365
  · exact exists_10366
  · exact exists_10367
  · exact exists_10368
  · exact exists_10369
  · exact exists_10370
  · exact exists_10371
  · exact exists_10372
  · exact exists_10373
  · exact exists_10374
  · exact exists_10375
  · exact exists_10376
private theorem block_10377_10401 (n : ℕ) (hlo : 10377 ≤ n) (hhi : n ≤ 10401) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10377
  · exact exists_10378
  · exact exists_10379
  · exact exists_10380
  · exact exists_10381
  · exact exists_10382
  · exact exists_10383
  · exact exists_10384
  · exact exists_10385
  · exact exists_10386
  · exact exists_10387
  · exact exists_10388
  · exact exists_10389
  · exact exists_10390
  · exact exists_10391
  · exact exists_10392
  · exact exists_10393
  · exact exists_10394
  · exact exists_10395
  · exact exists_10396
  · exact exists_10397
  · exact exists_10398
  · exact exists_10399
  · exact exists_10400
  · exact exists_10401
private theorem block_10402_10426 (n : ℕ) (hlo : 10402 ≤ n) (hhi : n ≤ 10426) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10402
  · exact exists_10403
  · exact exists_10404
  · exact exists_10405
  · exact exists_10406
  · exact exists_10407
  · exact exists_10408
  · exact exists_10409
  · exact exists_10410
  · exact exists_10411
  · exact exists_10412
  · exact exists_10413
  · exact exists_10414
  · exact exists_10415
  · exact exists_10416
  · exact exists_10417
  · exact exists_10418
  · exact exists_10419
  · exact exists_10420
  · exact exists_10421
  · exact exists_10422
  · exact exists_10423
  · exact exists_10424
  · exact exists_10425
  · exact exists_10426
private theorem block_10427_10451 (n : ℕ) (hlo : 10427 ≤ n) (hhi : n ≤ 10451) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10427
  · exact exists_10428
  · exact exists_10429
  · exact exists_10430
  · exact exists_10431
  · exact exists_10432
  · exact exists_10433
  · exact exists_10434
  · exact exists_10435
  · exact exists_10436
  · exact exists_10437
  · exact exists_10438
  · exact exists_10439
  · exact exists_10440
  · exact exists_10441
  · exact exists_10442
  · exact exists_10443
  · exact exists_10444
  · exact exists_10445
  · exact exists_10446
  · exact exists_10447
  · exact exists_10448
  · exact exists_10449
  · exact exists_10450
  · exact exists_10451

private theorem of_range (n : ℕ) (hlo : 10302 ≤ n) (hN : n ≤ 10451) (h0 : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 10327 with h10327 | h10327
  · exact block_10302_10326 n hlo (Nat.lt_succ_iff.mp h10327) h0
  rcases Nat.lt_or_ge n 10352 with h10352 | h10352
  · exact block_10327_10351 n h10327 (Nat.lt_succ_iff.mp h10352) h0
  rcases Nat.lt_or_ge n 10377 with h10377 | h10377
  · exact block_10352_10376 n h10352 (Nat.lt_succ_iff.mp h10377) h0
  rcases Nat.lt_or_ge n 10402 with h10402 | h10402
  · exact block_10377_10401 n h10377 (Nat.lt_succ_iff.mp h10402) h0
  rcases Nat.lt_or_ge n 10427 with h10427 | h10427
  · exact block_10402_10426 n h10402 (Nat.lt_succ_iff.mp h10427) h0
  exact block_10427_10451 n h10427 hN h0

def H1 : Prop := ∀ n : ℕ, 10301 < n → n ≤ 10451 → 2 ≤ n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 10451 < n → 2 ≤ n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 10302 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a047160_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n a0 hlo
  by_cases hle : n ≤ 10451
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a047160_R2_H2_R1_H2_R1_H2_R1
