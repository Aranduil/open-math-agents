import OMAReductions.R_oeis_a033286_R1
import Mathlib

-- Previous solution by @faddat: https://github.com/lefttosolve2/open-math-agents/pull/213796
-- Credit: @jmillertasirio
-- Extend 3070..3300 to 3070..3800; four primes in nondecreasing order, all ≤ 109.

namespace RankedPrimes

-- Each index is just a hint; we verify primality, size and rank at the indicated value.
private def read (a : ℕ) : ℕ :=
  (0x6dd79f2e1b34e7c98f0debb6abd5a94a7ce97264468b0e14182 >>> (7*(a &&& 31))) &&& 127

private def valid (n a : ℕ) : Bool :=
  let p := read a
  let q := read (a >>> 5)
  let r := read (a >>> 10)
  let s := read (a >>> 15)
  decide (p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 109 ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    n = Nat.primeCounting p * p + Nat.primeCounting q * q +
      Nat.primeCounting r * r + Nat.primeCounting s * s)

-- The next 20 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 1048575) && scan k (i+1) (a >>> 20)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0xa5169a51c3b51428c1ef94a27bc583ad5239ca20b456aa3dceabdadacd49acda3a51a6a51c2b5140949cc9cdaabc582945cea45cbac5aab4967a51c1a4d89acda29ca05a51c0ad521ac9c4ad164a45e99c6279c20a9cde5ac9a7ad14794a26a4da8ad505b512394629c4503a462394a08c4880acd67a4606945ec9ca04949ad8c5ee9c9e8ad4e6a51a5ac969a46229cde4d3507ac1e7a41ad9c9ca8c62be3062a4dc5949eab5120bc5648c60ca46209c1cdbb96b9c608b54a0941eda41ea9ca039420b94a25ad161c4120acd839bdeda51689cde39460a8420ea4dc4a46059ca02ac58aa49e4ac1e69c5ea8c20dbc921b54809cde2841ef94a07b3daa94a249ca009cdc7a51a3949cb9cde19c9e7b4587a42079cde0a46049c9c9a4d69941cea41cb949e9a51a2a49e3949aca498ab4928945cda518594628b494793dee9c60794a239c6249c98ba49e294a069c5cbb41a7bb9c694609945eba46039c1cc9c9e694a22a4206941ec9c5e9acd288c1ee9c5acabd8cacd4794a219cda8a39ceab9ad8c5edac5a89c6238c60b8bdefac9a39c606ad125a4d878c20c9c9aa8c62aad4e19c208ad4a59c622a49c6a5166ac9a294a05a45c99cd6ab45a29cdc59c621946279420a9c9e59c620a4205ad124a49a8a5182bcc809498c8420da4da4945cca458bac9678c5ce9c9c894a04b4567a418c949e89cdc49c605a45e6ad4c09c9e4ac1e19cda7bc507949caa41e8ac5a7a49c594626b4529ad4849c9a98c629941cda41ca946089cd88bc5249c2078c5ec9c604945ad9cd699cdc39c1cb93deda4da294209941eb9c98aa49c4a516494a02a5128bb9a69cda6945ea841ee9c1aca4da09c9e294a01a4202abde6b50848c1ed9c9c79c6038c20b83def949e79c206ab5ad9c9e08420c949c98c60aa49c3a5163ad4819c6029b9cea45e4a4d29ad46393dcea3dcbabdaacb1439c601946079cd87946249498b9cd4aac587945cba3de99c5e79c9c69c989bc8a3941cc949e6a51608c1cead461945e9a5127a45e3945aca458a9c2058c5cd93dec8c628b49238bdeeabdc894623b4ce29c58ba45e2946069cd869cd68b3dc38c6098c5ebac568942089c5e694622ac9638c1ec9c204941ada41aa9c1e8b3dc29c9c594621ac1c3b4183949e5946209cda39c1caad0c5ac549ac5a3941eab3dc0a49a4a51449c5aaabd8ab5040949c89cda2841eda45c69c2038420b946059cd85a4d28949e49cda19c9a78c6278c20a9cda0acd05a39ad9c202a45a8a41e4949a99458c9cd67a51438c5cc9c9889c201942079c5c89460493dcd9c969945e8941cba416b9c1e7949e39c5e49498ab318b9c1c9945ca841cec3905941e98c626a4d62941ac9c5a9949e28c1cdac9448c608ad0c283dee949c7946039cd838c5ada4d6094206ac5838bdeda4d278c2098c1eb7bdefa45c49c1e694602939ce841eca41e08c5eaa5123c3542cb4e09c5e2946019cd819c987ad0a3946009cd80b3da29c9a58c625945e7949c6949899c5e0a4983945c9a4569a45c39b9cc9cd65b3da0a41c693dcca5120942058bdce949a8a4982b3d67a45a68c6078420a8c6249458bb39c3abdc48c5cb9c968bbd079418c9c589abda78c1cc945e69cd28b48e09c1c88c5e99cd47ad0818c5acb316b949c5a51048bdec9c1e493dad9c9499c9a38c623a4d25abd69a41c58c606ab98aa45879c1a9945aa841cd9cd638c20893dea8c622ac56394203949c48c1ad9c9859c56aac18383ded8c62184209841eb945e58c620ac56294202a3dc8ad041acca48c1ea9c967a5102bb9609498894201a3de4945c89cd279420094969949c39c5c48c605941e7a5100945e49c1e09c5a7941c993dcba41c39bde7949a6949c2a4962acca3945a98c58c83dce9b9ac93de99c588949c18c207a3d8a8c6048bdcd9c5698c5e88c1cb7bdeea45a2945e39c1899458a841cc941e68c5ca9c982a50c48c1e98bdebabd688c1ac9bde6945e2a50e283dec94987b41239c5c1945c78c603949a5945e1a50e18c206a50a5945e0a50e0941aaa414aabd49842089c9658c6028b9ceb48609bdaa841ad9cd439cd25b3d619c1c58c601a3d89949a4941e58c6009c54a9cd0794986949688c5e7841ea94589a41a49c9648c5c99c928cb060941c893d8c9c9479cd248bdcc9cd408c205a39aa945a8941e4ac8e294949949a39c5a4a49258c58ba50a39bde49c5869c568941a98c18c9cd069c9639416b8c5e6a4d00842079bda98c20483dcd949858c1e8841cb949a19c946941e3a49248bdad9c5499c5a38c1ca7bded9cd22841e983deb94967841aca41a08c5aab2d6aac1449cd218bdea94984941c78c203945c4941e19c58584206939cb941e0945a7a4923a50808c5e593de79b9c98c202839ceac8a393dc9a3d699c567939ac9c945945888c201949668c5c8949837bdce94569945c39c1a59cd048c1e7941c68c5e493d8ba41838c1c98bdcb94982b3168945a6945c2a456283dcc8c5a984205a4ca4949818bde9a5040945c18bdac9c1a4935ad8c18b7bdecbb9039cd039c168a45278418ca41808c58a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 731 3070 data = true := by decide +kernel

private theorem extended (n : ℕ) (lo : 3070 ≤ n) (hi : n ≤ 3800) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 109 ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = Nat.primeCounting p * p + Nat.primeCounting q * q +
        Nat.primeCounting r * r + Nat.primeCounting s * s := by
  obtain ⟨a, h⟩ := extract checked n lo (by omega)
  exact ⟨read a, read (a >>> 5), read (a >>> 10), read (a >>> 15), of_decide_eq_true h⟩

end RankedPrimes

theorem OMA.solution : OMA.R_oeis_a033286_R1.H1 := by
  intro n hi lo
  obtain ⟨p, q, r, s, _, _, _, _, h⟩ := RankedPrimes.extended n lo (by omega)
  exact ⟨p, q, r, s, h⟩
