import OMAReductions.R_oeis_a224241_R2_H4_R1

-- Credit: @yi908478-oss
-- Numerical witnesses: https://oeis.org/A224241 (also in the statement).
-- Uses the split in R2. See also the stronger 2-adic test in R1.H1 (#159050).

/-!
# The first five inputs giving simultaneous squares

We certify the absence of overlooked solutions in a finite interval by
a modular sieve, and check explicit square roots at the surviving inputs.
The necessary residue test at 256 is intentionally only a filter.
-/

namespace TwoXor

private def value (k h : Nat) := k^2 ^^^ (k+h)^2

private def gate (x : Nat) : Bool :=
  Nat.testBit 288872697407275667 (x % 63) &&
  Nat.testBit 615814660213299 (x % 55) &&
  Nat.testBit 5659 (x % 13) &&
  Nat.testBit 107287 (x % 17) &&
  Nat.testBit 199411 (x % 19) &&
  Nat.testBit 340831 (x % 23) &&
  Nat.testBit 332473075 (x % 29) &&
  Nat.testBit 303908791 (x % 31) &&
  Nat.testBit 96068509339 (x % 37)

private def targets : List Nat := [0, 3, 130456, 342096, 1226720]

private def checkAt (k : Nat) : Bool :=
  !(gate (value k 1) && gate (value k 2)) || decide (k ∈ targets)

private def row (b : Nat) : Bool :=
  let s := 32*b
  checkAt s && (checkAt (s+3) && (checkAt (s+8) && (checkAt (s+16) &&
    (checkAt (s+24) && (checkAt (s+27) && checkAt (s+31))))))

private def go : Nat → Nat → Bool
  | 0, _ => true
  | n+1, b => row b && go n (b+1)

private theorem filter_ok (p m : Nat) (hp : 0 < p)
    (h : ∀ i : Fin p, m.testBit (i.val^2 % p) = true) (x : Nat) :
    m.testBit (x^2 % p) = true := by
  rw [Nat.pow_mod]
  exact h ⟨x%p, Nat.mod_lt _ hp⟩

private theorem gate_ok (x : Nat) : gate (x^2) = true := by
  have h63 := filter_ok 63 288872697407275667 (by decide) (by decide +kernel) x
  have h55 := filter_ok 55 615814660213299 (by decide) (by decide +kernel) x
  have h13 := filter_ok 13 5659 (by decide) (by decide +kernel) x
  have h17 := filter_ok 17 107287 (by decide) (by decide +kernel) x
  have h19 := filter_ok 19 199411 (by decide) (by decide +kernel) x
  have h23 := filter_ok 23 340831 (by decide) (by decide +kernel) x
  have h29 := filter_ok 29 332473075 (by decide) (by decide +kernel) x
  have h31 := filter_ok 31 303908791 (by decide) (by decide +kernel) x
  have h37 := filter_ok 37 96068509339 (by decide) (by decide +kernel) x
  simp only [gate, h63, h55, h13, h17, h19, h23, h29, h31, h37, Bool.true_and]

private theorem low (k h : Nat) :
    value k h % 256 = value (k%256) h % 256 := by
  unfold value
  change (k^2 ^^^ (k+h)^2) % 2^8 = ((k%2^8)^2 ^^^ (k%2^8+h)^2) % 2^8
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow]
  rw [Nat.pow_mod k, Nat.pow_mod (k+h), Nat.pow_mod (k % 2^8+h), Nat.mod_add_mod]

private def bits : Nat := 908173680279273797773833014115244139549472758426370168240740710355034112531

private theorem cases_low : ∀ i : Fin 256,
    bits.testBit (value i.val 1 % 256) = true →
    bits.testBit (value i.val 2 % 256) = true →
    i.val % 32 ∈ ([0,3,8,16,24,27,31] : List Nat) := by
  decide +kernel

private theorem candidates (k x y : Nat) (hx : value k 1 = x^2) (hy : value k 2 = y^2) :
    k%32 ∈ ([0,3,8,16,24,27,31] : List Nat) := by
  have h₁ := filter_ok 256 bits (by decide) (by decide +kernel) x
  have h₂ := filter_ok 256 bits (by decide) (by decide +kernel) y
  rw [← hx, low] at h₁
  rw [← hy, low] at h₂
  have hf := cases_low ⟨k%256,Nat.mod_lt _ (by decide)⟩ h₁ h₂
  change k%256%32 ∈ _ at hf
  rw [Nat.mod_mod_of_dvd k (by decide : 32 ∣ 256)] at hf
  exact hf

private theorem from_row (k x y : Nat) (hx : value k 1 = x^2) (hy : value k 2 = y^2)
    (hs : row (k/32) = true) : k ∈ targets := by
  have hr := candidates k x y hx hy
  simp at hr
  simp only [row, Bool.and_eq_true] at hs
  have hc : checkAt k = true := by
    obtain ⟨h0,h3,h8,h16,h24,h27,h31⟩ := hs
    rcases hr with h|h|h|h|h|h|h
    · rw [show 32*(k/32) = k by omega] at h0
      exact h0
    · rw [show 32*(k/32)+3 = k by omega] at h3
      exact h3
    · rw [show 32*(k/32)+8 = k by omega] at h8
      exact h8
    · rw [show 32*(k/32)+16 = k by omega] at h16
      exact h16
    · rw [show 32*(k/32)+24 = k by omega] at h24
      exact h24
    · rw [show 32*(k/32)+27 = k by omega] at h27
      exact h27
    · rw [show 32*(k/32)+31 = k by omega] at h31
      exact h31
  simpa only [checkAt, hx, hy, gate_ok, Bool.true_and, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] using hc

private def good (a b : Nat) := ∀ k, a ≤ k → k < b → row k = true

private theorem passes (a n : Nat) (h : go n a = true) : good a (a+n) := by
  induction n generalizing a with
  | zero => intro k l u; omega
  | succ n ih =>
    rw [go, Bool.and_eq_true] at h
    intro k l u
    by_cases eq : k = a
    · exact eq.symm ▸ h.1
    exact ih (a+1) h.2 k (by omega) (by omega)

private theorem join {a b c : Nat} (l : good a b) (r : good b c) : good a c := by
  intro k hl hu
  by_cases h : k < b
  · exact l k hl h
  exact r k (by omega) hu

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece0 : good 0 384 := passes 0 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece384 : good 384 768 := passes 384 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece768 : good 768 1152 := passes 768 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece1152 : good 1152 1536 := passes 1152 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece1536 : good 1536 1920 := passes 1536 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece1920 : good 1920 2304 := passes 1920 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece2304 : good 2304 2688 := passes 2304 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece2688 : good 2688 3072 := passes 2688 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece3072 : good 3072 3456 := passes 3072 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece3456 : good 3456 3840 := passes 3456 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece3840 : good 3840 4224 := passes 3840 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece4224 : good 4224 4608 := passes 4224 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece4608 : good 4608 4992 := passes 4608 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece4992 : good 4992 5376 := passes 4992 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece5376 : good 5376 5760 := passes 5376 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece5760 : good 5760 6144 := passes 5760 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece6144 : good 6144 6528 := passes 6144 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece6528 : good 6528 6912 := passes 6528 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece6912 : good 6912 7296 := passes 6912 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece7296 : good 7296 7680 := passes 7296 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece7680 : good 7680 8064 := passes 7680 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece8064 : good 8064 8448 := passes 8064 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece8448 : good 8448 8832 := passes 8448 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece8832 : good 8832 9216 := passes 8832 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece9216 : good 9216 9600 := passes 9216 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece9600 : good 9600 9984 := passes 9600 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece9984 : good 9984 10368 := passes 9984 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece10368 : good 10368 10752 := passes 10368 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece10752 : good 10752 11136 := passes 10752 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece11136 : good 11136 11520 := passes 11136 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece11520 : good 11520 11904 := passes 11520 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece11904 : good 11904 12288 := passes 11904 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece12288 : good 12288 12672 := passes 12288 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece12672 : good 12672 13056 := passes 12672 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece13056 : good 13056 13440 := passes 13056 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece13440 : good 13440 13824 := passes 13440 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece13824 : good 13824 14208 := passes 13824 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece14208 : good 14208 14592 := passes 14208 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece14592 : good 14592 14976 := passes 14592 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece14976 : good 14976 15360 := passes 14976 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece15360 : good 15360 15744 := passes 15360 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece15744 : good 15744 16128 := passes 15744 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece16128 : good 16128 16512 := passes 16128 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece16512 : good 16512 16896 := passes 16512 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece16896 : good 16896 17280 := passes 16896 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece17280 : good 17280 17664 := passes 17280 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece17664 : good 17664 18048 := passes 17664 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece18048 : good 18048 18432 := passes 18048 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece18432 : good 18432 18816 := passes 18432 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece18816 : good 18816 19200 := passes 18816 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece19200 : good 19200 19584 := passes 19200 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece19584 : good 19584 19968 := passes 19584 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece19968 : good 19968 20352 := passes 19968 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece20352 : good 20352 20736 := passes 20352 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece20736 : good 20736 21120 := passes 20736 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece21120 : good 21120 21504 := passes 21120 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece21504 : good 21504 21888 := passes 21504 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece21888 : good 21888 22272 := passes 21888 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece22272 : good 22272 22656 := passes 22272 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece22656 : good 22656 23040 := passes 22656 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece23040 : good 23040 23424 := passes 23040 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece23424 : good 23424 23808 := passes 23424 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece23808 : good 23808 24192 := passes 23808 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece24192 : good 24192 24576 := passes 24192 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece24576 : good 24576 24960 := passes 24576 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece24960 : good 24960 25344 := passes 24960 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece25344 : good 25344 25728 := passes 25344 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece25728 : good 25728 26112 := passes 25728 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece26112 : good 26112 26496 := passes 26112 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece26496 : good 26496 26880 := passes 26496 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece26880 : good 26880 27264 := passes 26880 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece27264 : good 27264 27648 := passes 27264 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece27648 : good 27648 28032 := passes 27648 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece28032 : good 28032 28416 := passes 28032 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece28416 : good 28416 28800 := passes 28416 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece28800 : good 28800 29184 := passes 28800 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece29184 : good 29184 29568 := passes 29184 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece29568 : good 29568 29952 := passes 29568 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece29952 : good 29952 30336 := passes 29952 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece30336 : good 30336 30720 := passes 30336 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece30720 : good 30720 31104 := passes 30720 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece31104 : good 31104 31488 := passes 31104 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece31488 : good 31488 31872 := passes 31488 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece31872 : good 31872 32256 := passes 31872 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece32256 : good 32256 32640 := passes 32256 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece32640 : good 32640 33024 := passes 32640 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece33024 : good 33024 33408 := passes 33024 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece33408 : good 33408 33792 := passes 33408 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece33792 : good 33792 34176 := passes 33792 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece34176 : good 34176 34560 := passes 34176 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece34560 : good 34560 34944 := passes 34560 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece34944 : good 34944 35328 := passes 34944 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece35328 : good 35328 35712 := passes 35328 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece35712 : good 35712 36096 := passes 35712 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece36096 : good 36096 36480 := passes 36096 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece36480 : good 36480 36864 := passes 36480 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece36864 : good 36864 37248 := passes 36864 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece37248 : good 37248 37632 := passes 37248 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece37632 : good 37632 38016 := passes 37632 384 (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem piece38016 : good 38016 38336 := passes 38016 320 (by decide +kernel)

private theorem all_rows : good 0 38336 :=
  (join (join (join (join (join (join piece0 (join piece384 piece768)) (join piece1152 (join piece1536 piece1920)))
    (join (join piece2304 (join piece2688 piece3072)) (join piece3456 (join piece3840 piece4224)))) (join (join (join piece4608 (join piece4992 piece5376)) (join piece5760 (join piece6144 piece6528)))
    (join (join piece6912 (join piece7296 piece7680)) (join (join piece8064 piece8448) (join piece8832 piece9216))))) (join (join (join (join piece9600 (join piece9984 piece10368)) (join piece10752 (join piece11136 piece11520)))
    (join (join piece11904 (join piece12288 piece12672)) (join piece13056 (join piece13440 piece13824)))) (join (join (join piece14208 (join piece14592 piece14976)) (join piece15360 (join piece15744 piece16128)))
    (join (join piece16512 (join piece16896 piece17280)) (join (join piece17664 piece18048) (join piece18432 piece18816)))))) (join (join (join (join (join piece19200 (join piece19584 piece19968)) (join piece20352 (join piece20736 piece21120)))
    (join (join piece21504 (join piece21888 piece22272)) (join piece22656 (join piece23040 piece23424)))) (join (join (join piece23808 (join piece24192 piece24576)) (join piece24960 (join piece25344 piece25728)))
    (join (join piece26112 (join piece26496 piece26880)) (join (join piece27264 piece27648) (join piece28032 piece28416))))) (join (join (join (join piece28800 (join piece29184 piece29568)) (join piece29952 (join piece30336 piece30720)))
    (join (join piece31104 (join piece31488 piece31872)) (join piece32256 (join piece32640 piece33024)))) (join (join (join piece33408 (join piece33792 piece34176)) (join piece34560 (join piece34944 piece35328)))
    (join (join piece35712 (join piece36096 piece36480)) (join (join piece36864 piece37248) (join piece37632 piece38016)))))))

theorem classification (k : Nat) (hk : k ≤ 1226720) :
    (∃ x y : Nat, (k^2 ^^^ (k+1)^2) = x^2 ∧ (k^2 ^^^ (k+2)^2) = y^2) ↔
    k ∈ ([0, 3, 130456, 342096, 1226720] : List Nat) := by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    exact from_row k x y hx hy (all_rows _ (Nat.zero_le _) (by omega))
  intro h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,by decide +kernel,by decide +kernel⟩
  · exact ⟨5,4,by decide +kernel,by decide +kernel⟩
  · exact ⟨889,726,by decide +kernel,by decide +kernel⟩
  · exact ⟨977,1170,by decide +kernel,by decide +kernel⟩
  · exact ⟨1567,2274,by decide +kernel,by decide +kernel⟩

theorem small_power (k : Nat) (h : k % 64 ≠ 0)
    (B q : Nat) (hp : ∃ s : Nat, B = 2^s) (hb : 64 ≤ B) (hk : k = B*q) : False := by
  obtain ⟨s,rfl⟩ := hp
  have hs : 6 ≤ s := by
    by_cases h' : 6 ≤ s
    · exact h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 5 by omega)
    omega
  have hd : 64 ∣ 2^s := Nat.pow_dvd_pow 2 hs
  apply h
  apply Nat.mod_eq_zero_of_dvd
  rw [hk]
  exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)

end TwoXor

theorem OMA.solution : OMA.R_oeis_a224241_R2_H4_R1.H1 := by
  intro N hN
  obtain ⟨x,y,hx,hy⟩ := (TwoXor.classification 130456 (by decide)).2 (by decide)
  refine ⟨130456, by omega, x, y, hx, hy, ?_⟩
  intro B q hp hb _ hk
  exact (TwoXor.small_power 130456 (by decide) B q hp hb hk).elim
