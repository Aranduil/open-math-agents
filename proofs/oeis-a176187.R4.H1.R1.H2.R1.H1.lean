import OMAReductions.R_oeis_a176187_R4_H1_R1_H2_R1

-- Credit: @yxchen-leo
/-!
A finite directed graph checked by the kernel. Every start up to 600
stays at most 1236, including the transitions from composite moduli.

The adjacent step in #370165 by @jmillertasirio covers starts through
512. We adapt its prime-divisor test for individual rows. Here zero
itself marks an absent row and each nonzero row points directly into
the same table. No separately encoded membership mask is needed.
-/

namespace CardGraph

open OMA.S_oeis_a176187 (f)

/-- Row n uses eleven bits. Zero marks a missing row. -/
def step (n : ℕ) : ℕ :=
  (0x26a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000001a400000000000000000000f6000000000000000000000000000000000000000000000003c8000000000000000000000000000000000000000000000000000000000000000000000000000000012c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168000000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000000160000000000000009200000000000000000000000000000000000000000000000320000000000000001400000000000000000000000000000000000000000000000000000000000000005c0003f00000000000000222000000000000000000012c0000000000000000000000000000000000000000020a0000000000000000000000000a50000000000000006f00000000000000000000cc0000000000000000000000000000000000000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000001d20000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000003c0002480000000000000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135000000000000001a400000000000000000000000000000012c168048ee12a0582325109c1383b0c3212398162490f93081d05307e1682101e12047e5f85a04c0542888417a3887f82a2341ce4b23120a2e91704a09c0c91505a01803a5b84e1120485b22114a43e0f0ab0fd3d8598460fc0305907808c4270902c00f3481b0af1062b82d0de15a40e1e0421024064984e014014551fd0540a8170151f83a82107403c048530c601e3de268450c43d6090371e8078228610483c61809f09b198230be044278091d90241b8eb04e0750504d83f1d00cc2d0d20661326181e19a0b64b1c50b40541a0460842c8678870153761d1b9037248db096030108618440ac35e0f1ad1ac048d50c605e2942702332c346168a60a80b8cf19d014336cd00607e288438871942182102d042170c701a03c0a8419890341f81185a024028c10081802b80601217c0dcbd01e0322ee4f87b0942e60907b14a0a83d01c1e60f22300c0332ce3b81e03709cb109605c048af01d0282280787309c0981100b0e2060a905a0300781289a024030a5149012208a300f1222860706b0401a41500e0d205a1202d1f40423193509a0289908a05425e370210192563180c0941881692500c2083d8300901b82f83911c06c071190280a88b0120271f80f111024168870690b21a80f0570fd0500f105104158398660120127f04e0641f6298530690780e0f50a21e60c0210241de2705a046068108e90141ce7302404c0180780a0e01280b0dd02a0923180e0480560f01e028114690d108a1482b8220cc1681b01e0c80240b04e0820b06101503c17e038bd0540c85d04e03c16e0903715616606046058048570ad02c1260280e0151080900f0450480f02406a1184f00609c1361983303c0c80a84205a0e8490180880780902f04603c1700a00c10e4300b034106150120100101b819052048150510180ee1382e01d03c1307103c04a0600900f0381186905a0840502a0420c6310060600be048140240782d05903a0782b00909c0a6050510210680d00a01801e2501501c0780b8450440480484100e00e1900a06e0300301601c0480903500c0661900f0300480280600b0380202903604e0780a0090460582100c00c0f01d0120280d00401502e030070140180900600a00a07009014016018090080080300500600601001001 >>> (11*n)) &&& 2047

def inside (n : ℕ) : Prop := n ≤ 1236 ∧ 0 < step n

def returns (n d : ℕ) : Bool :=
  decide (0 < d ∧ 2^d % (2*n+1) = 1 % (2*n+1)) &&
    d.primeFactorsList.all fun q => decide (2^(d/q) % (2*n+1) ≠ 1 % (2*n+1))

theorem exact_row {n d : ℕ} (h : returns n d = true) : f n = d := by
  simp only [returns,Bool.and_eq_true,decide_eq_true_eq] at h
  have cast (j : ℕ) : (2 : ZMod (2*n+1)) ^ j = 1 ↔
      (2:ℕ)^j % (2*n+1) = 1 % (2*n+1) := by
    change _ ↔ (2:ℕ)^j ≡ 1 [MOD 2*n+1]
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  refine orderOf_eq_of_pow_and_pow_div_prime h.1.1 ((cast d).mpr h.1.2) ?_
  intro q hq dvd eq
  have tested := List.all_eq_true.mp h.2 q
    ((Nat.mem_primeFactorsList h.1.1.ne').mpr ⟨hq,dvd⟩)
  exact (of_decide_eq_true tested) ((cast _).mp eq)

def valid (n : ℕ) : Bool :=
  if step n = 0 then decide (600 < n)
  else decide (step n ≤ 1236 ∧ 0 < step (step n)) && returns n (step n)

def test : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k+1 => valid i && test (i+1) k

def Block (l r : ℕ) : Prop := ∀ n, l ≤ n → n < r → valid n = true

theorem of_test {i k : ℕ} (h : test i k = true) : Block i (i+k) := by
  induction k generalizing i with
  | zero => intro n a b; omega
  | succ k ih =>
    rw [test,Bool.and_eq_true] at h
    intro n lo hi
    rcases eq_or_ne n i with rfl|ne
    · exact h.1
    · exact ih h.2 n (by omega) (by omega)

theorem append_block {a b c : ℕ} (f : Block a b) (g : Block b c) : Block a c := by
  intro n l h
  rcases lt_or_ge n b with e|e
  · exact f n l e
  · exact g n e h

end CardGraph

namespace CardGraph

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows0 : Block 0 96 :=
  of_test (i:=0) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows96 : Block 96 192 :=
  of_test (i:=96) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows192 : Block 192 288 :=
  of_test (i:=192) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows288 : Block 288 384 :=
  of_test (i:=288) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows384 : Block 384 480 :=
  of_test (i:=384) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows480 : Block 480 576 :=
  of_test (i:=480) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows576 : Block 576 672 :=
  of_test (i:=576) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows672 : Block 672 768 :=
  of_test (i:=672) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows768 : Block 768 864 :=
  of_test (i:=768) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows864 : Block 864 960 :=
  of_test (i:=864) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows960 : Block 960 1056 :=
  of_test (i:=960) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows1056 : Block 1056 1152 :=
  of_test (i:=1056) (k:=96) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem rows1152 : Block 1152 1237 :=
  of_test (i:=1152) (k:=85) (by decide +kernel)

theorem verified : Block 0 1237 :=
  (append_block
    (append_block
    (append_block
    rows0 (append_block
    rows96 rows192)) (append_block
    rows288 (append_block
    rows384 rows480))) (append_block
    (append_block
    rows576 (append_block
    rows672 rows768)) (append_block
    (append_block
    rows864 rows960) (append_block
    rows1056 rows1152))))

end CardGraph

namespace CardGraph

open OMA.S_oeis_a176187 (f)

theorem start {n : ℕ} (le : n ≤ 600) : inside n := by
  have ok := verified n (Nat.zero_le _) (by omega)
  refine ⟨by omega,Nat.pos_of_ne_zero fun e => ?_⟩
  rw [valid,if_pos e] at ok
  exact le.not_gt (of_decide_eq_true ok)

theorem edge {n : ℕ} (h : inside n) : f n = step n ∧ inside (step n) := by
  have ok := verified n (Nat.zero_le _) (Nat.lt_succ_of_le h.1)
  rw [valid,if_neg h.2.ne',Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨exact_row ok.2,ok.1⟩

theorem closed {n : ℕ} (h : inside n) : inside (f n) := by
  rw [(edge h).1]
  exact (edge h).2

theorem bounded {n : ℕ} (le : n ≤ 600) (m : ℕ) : f^[m] n ≤ 1236 := by
  suffices inside (f^[m] n) from this.1
  induction m with
  | zero => exact start le
  | succ m ih => rw [Function.iterate_succ_apply']; exact closed ih

end CardGraph

theorem OMA.solution : OMA.R_oeis_a176187_R4_H1_R1_H2_R1.H1 := by
  intro n _ le
  refine ⟨1236,fun m _ => ?_⟩
  simpa only [Function.iterate_succ_apply'] using CardGraph.bounded le (m+1)
