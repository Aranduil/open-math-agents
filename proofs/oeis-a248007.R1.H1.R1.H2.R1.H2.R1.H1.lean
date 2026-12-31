import OMAReductions.R_oeis_a248007_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a248007.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @azmiozgen (statement), Zhi-Wei Sun (existence conjecture)
-- Credit: Salvo Tringali (repeated-prime observation cited by R1)
-- Credit: @perturbedmuffin (291–590), @yi908478-oss (591–1180 and the prime-factor recurrence for φ)
-- Source: https://oeis.org/A248007
-- Source: https://mathoverflow.net/questions/303516
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406302
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403864
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/oeis-a248007.R1.lean
-- Source: https://lefttosolve.com/r/177520
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/oeis-a248007.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/proofs/oeis-a248007.R1.H1.R1.H2.R1.H1.lean

-- The new table supplies a positive witness for every n in 1181–2360.
-- The side conditions in the squarefree branch are unnecessary for this interval.

namespace PhiWitness

-- One prime factor is removed at a time. All inputs are below 2^12.
private def phi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, n =>
    if n ≤ 1 then 1
    else
      let p := n.minFac
      let d := n / p
      (if p ∣ d then p else p-1) * phi j d

private theorem phi_ok (j n : ℕ) (hn : 0 < n) (h : n < 2^(j+1)) :
    phi j n = n.totient := by
  induction j generalizing n with
  | zero =>
    rw [show n=1 by omega, Nat.totient_one, phi]
  | succ j ih =>
    rw [phi]
    split
    · rw [show n=1 by omega, Nat.totient_one]
    · let p := n.minFac
      let d := n / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have he : p*d=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at he; omega
      have hh : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq he
      have lt : d < 2^(j+1) := by rw [pow_succ] at h; omega
      change (if p ∣ d then p else p-1) * phi j d = _
      rw [ih d hd lt]
      conv => rhs; rw [← he]
      split
      · exact (Nat.totient_mul_of_prime_of_dvd hp (by assumption)).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd hp (by assumption)).symm

-- 20 blocks of 59 witnesses in base 4096, low digit first.
private def codes : List ℕ :=
  [0x09919a13407c03d0981290300590322650841951960230b80671b20db03c0d307e07f14005125c12e0440a52060e718804911704b08c0ad09418f05006112906307c0a50f609424818911a05b06c25009203f160041182103,
   0x1ba08f0a203104a12a0f40550de0b706209913f2fb19c5013fe09f30010107a24307c0050310710ec0810d61831ac0ad19e08f11013d2741131d404902606f0940910ba0520980dd0be0fb12004c0ad0430f41b5156127028,
   0x0230b40552060f70a90b905a05b13c0bd13e31f0c007103a06304402608e01f5280491aa02f0cc09506e0e70941310d211306a0bd0a30770d829223208f07c0dd1830250e006126210708428c28a0271a80b908a10308c0d5,
   0x1b805901a02b2bc1b21f32932800210b220314402508a1cf0880e80ca0fd11c02d25e0530901310520972b01550ea0571a60391a21cb01c03d03e0510a00e11c20c31340c53261971682aa29204b04c1753f310f2b00f1052,
   0x2650a604314c0450620a916a0d50b511f17803110a10b10c1252d90a305005108216a0c60c70960870e81e109a05b05f11d05807706059d4331db5940a50e81df1e81b91ea04306c0891a600f0700b313205b104015160077,
   0x1520c32f80ed2c60790b61f91a204b16e2f81d915f0100a10520430a405510c1970d812d05a1f31fc05d1710070981e936a13f0640fb12e1ef2280891da1740b60bd08a0b90302e60d20330b404d0d604f0380391ea02303c,
   0x15f0be08904a0db08c0fd0a916f1500e10920e305413d20609121801920a04d1fc13912e1020c40c517a0632e411516b0430e81550f214f0be1310ae0df1f00811720fb0840b53020571f82011fa18b17c19508e08f200061,
   0x05807110e0972101112220da18c0e52060cf1180d305a22314c05d1bd0d71a00c40ce10512421d0660af0a80690760a106c65121e03f13013118c03313410206a0471741a107a05b13c04507e0b31c00a10f212f08408518c,
   0x0910ea1aa0d41194fc05f0d80a91790f315c23522e34f1600610790bb0ab0250b622f0e80cb0ea14b3440ed27e11f17007134405709405510e0a303822914222b1641db06203f18022922208b1340d514e0b710804911616b,
   0x1cf01f11802107c09b0fc07f05612212016124202b1640a50d90da2281a907d04716c12222e06f0b00e111a05603406503e0b70b81550ba6c311c1ad2a60d71400c11ad0231aa07a0c615704806911c0cb0cc0311aa06f250,
   0x10318b0bd01305f0e038e16a25b0641a50661480da0691c304d24c16906e0870f00210d20f715a0755f606b0780790ca18307c2ed0ba09710017120c16711c05d11c1a70670a10a20a318e24d0ee08f1100e13740bb0d90d1,
   0x08e02109502f1a410520303f18d2710ca10b0cb07d11e11f1b006d1b20431ce26d45603727805119607b03c00d1ce2670c00c107605b1041050460d704815108604b16c04d0ae07c0d01510ca09b1140750ce10705816d05a,
   0x0fd07c2670f304918206316c08316e28710805109f1130b41810560d30781d926a04b15809d12a05f0800f106202b2c91790ba6881080691721831623b821e06f0900a12720630140651061252580b840607b07c05903607f,
   0x1ae18b28c0b509e06f1300fb0bd3e51940a50f71f12780a918213b01c29509f0af0400d92ea11324425918e1171480350ea1cf64c26d3062270500313d407314c11f0c621703811909a0b327c09d3ce0cf0601c11223cd09e,
   0x23f0b040680a06307409212608f3f807911e0d721c11d15e0978000410720431040d919614f0087f53f810b27720d10e12b1101d12920e91d47e90b60870b00591da0bb17c11d1f608f1201210420570f729d0660070e80d5,
   0x2940252101171b80290d607b15c05d11e20f1c01a50820c30c40f505104f0fe08915c12b12c83141612f1d01512b211b1581d50460bf0d815d0f507b0ec2b58160cf0e005115807b2a41452060870580c502a1cd08c08d0ee,
   0x04f1b22d313c0f10160c738004121d07315c0ec18604708802623a16310a11d26d02f09006d12e2cb0311f52c62cf21012905a0ad15805d0e30df12a10d2e20ef05603d2c610a2a81a91fa1290ac2c506e0970b01d52c2173,
   0x08615f3401c10f222e0440850f611f1480491b213b4541dd10e06b0d61411ac3290540974521bf2d81b50ba0530f50f915e31f16044e22503f2772dd21f2a71680f108e08f23408d2de06f21007107200b1142d909a077078,
   0x1e310404d4741471080090a617d08c0cd1be12f1100fd0b209316417913617b01803d16a07b04307d0f611f1202f11490fb14406d0b60872681491aa07312c0f11c608f2b01310d202f22e2750960491381292d43dd13c161,
   0x0c81490f207b02c08d0be0171501190e20734902151d601f0d303924712b0dc0b513e09f2b057130227b2440635e60e72e804c14a04b12c04d0c605e4f03010520bf0f40950f62f70f809923a48123c0fd23e0ff3000b51ca]

private def wit (i : ℕ) := (codes.getD (i/59) 0 >>> (12*(i%59))) % 4096

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem check (j : Fin 20) : ∀ k : Fin 59,
    let i := 59*j.val+k.val
    let n := 1181+i
    let m := wit i
    0 < m ∧ (m+n) ∣ phi 11 m * phi 11 n := by
  fin_cases j <;> decide +kernel

theorem cover (n : ℕ) (lo : 1180 < n) (hi : n ≤ 2360) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient := by
  let j : Fin 20 := ⟨(n-1181)/59, by omega⟩
  let k : Fin 59 := ⟨(n-1181)%59, by omega⟩
  have h := check j k
  dsimp only at h
  rw [show 59*j.val+k.val=n-1181 by dsimp [j,k]; omega,
    show 1181+(n-1181)=n by omega] at h
  refine ⟨_, h.1, ?_⟩
  have hl : wit (n-1181) < 4096 := Nat.mod_lt _ (by decide)
  rw [← phi_ok 11 _ h.1 hl, ← phi_ok 11 _ (by omega : 0 < n) (by omega)]
  exact h.2

end PhiWitness

theorem OMA.solution : OMA.R_oeis_a248007_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  exact PhiWitness.cover n lo hi
