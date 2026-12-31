import OMAReductions.R_oeis_a263319_R1_H3_R1_H2_R1
/-!
# The third function of A263319 for 301 ≤ m ≤ 600 and unrestricted n

The cutoff strategy also appears in @ordinarybob's proof of the adjacent
range through 300 in proofs/oeis-a263319.R1.H3.R1.H1.lean.
Here we count primes by a new factorial test on each interval between
squares. A checked inverse recovers n directly from n φ(n) π(n²) through
840. Beyond 840 we only need the fixed prime count 56969. The height
estimate n ≤ 2 φ(n)² eliminates n ≥ 4225 without further tables.

The three packed arrays use base 65536, least significant digit first.
Only the checks in Lean justify their use.
-/
namespace Moss

private def counts : ℕ := 0xde89de04dd83dd09dc91dc1edb9edb24daa1da2bd9b1d932d8b5d83cd7c2d74ad6c3d64ad5d2d556d4dfd45fd3e4d371d2fdd27ed201d18dd10ad095d01bcfa4cf2dceb1ce3ecdc4cd49cccfcc52cbe0cb6acaffca8eca12c999c921c8a7c838c7c9c75bc6e4c66fc5fdc588c51ac497c41bc3a6c330c2c1c245c1cdc15dc0e1c06ebff9bf86bf14bea1be28bdb1bd3ebcd4bc69bbe4bb6ebafdba89ba0fb9a0b92eb8b7b845b7d8b75cb6e5b672b604b597b521b4b1b44eb3cdb362b2edb288b215b1a9b134b0c3b051afe6af79af0dae9bae2cadc3ad5dace0ac7bac0dab9eab2faac3aa5aa9e3a972a90aa895a828a7baa744a6cda66aa5f6a591a523a4b9a451a3e5a370a309a2aba237a1c4a15aa0f2a07ca0129faa9f3e9ece9e5e9df19d9c9d339cc49c5a9bf19b819b239aac9a3d99db996b98fc988d982697c5974e96e5968a962a95c1955c94f8948e942d93cd936092f39295923691db916b90fb909390278fc68f6a8f078e978e2e8dbf8d578ceb8c898c288bcb8b648afa8a9b8a3789ce8966890b88a2883b87e28779871386ae864585ee8591852e84cc8476841583b1834d82f58293822e81c0815e80f58095803e7fe07f7d7f1a7eba7e5d7dff7d9d7d457ce57c787c1e7bbb7b637b097ab97a5c79f57996793978dc7873782577cb7768771276bd765675f97597753a74da7483742373c47368730e72b1725571fa71a8714970e8709270356fd86f826f256ec96e726e106dbc6d5c6cff6cac6c516bf96b976b356adc6a7d6a2969ca6970691a68c4686e681667c5676c670c66b26651660065a4655064ff64af6454640263ac635e630c62b3625e620161ba6165611860b8606c60195fbb5f655f155ec25e735e1b5dc05d755d295cd05c7c5c2a5bd75b775b245acf5a805a2759d8598d593d58ed58975847580157a9575b570a56bc5663561c55cc5574552754d25482542d53de5393533e52ef529e524c520551b75173512050d6508d50444ffc4fa14f4d4f004eb44e6a4e194dce4d7c4d354ce84c9e4c4a4bfb4bad4b684b1f4ad54a8c4a4449fe49b24960491348c34875482b47df47944753470946bc4676463145e9459f4552450e44c7447b443743ec43a5435b431742c94283424441f641ad415f411b40d2408a404140093fbe3f723f253ee83e9e3e513e163dcf3d8e3d473cfd3cbc3c713c2e3bf23bb33b693b2a3aec3aaa3a673a1d39e239a0395b391738d8389a3854381837d537943754371436d236883647360535bc357c353f34fe34bb347b343c340233c7338c3349330632c532863249320d31cf31853145310930ca3091304e30132fd82f9b2f632f202ede2ea02e6a2e2f2df22db52d792d3a2d022cc42c872c472c0a2bce2b972b5a2b212aeb2aa92a732a3b2a0429c2298f2954291b28e228af2871283a27fe27cf278f275d272626ec26b3267f264d261125d5259f256c253524fa24c82491245d242c23f523bb23812351231922e022a622752241220921d12198216b213a210420d520a2206f203b20061fd81fa71f751f3f1f0e1ed31ea21e6d1e3f1e0e1de21daa1d781d4b1d1a1ce71cb71c841c541c261bf91bc41b911b5f1b301afe1ad51aa71a7f1a4f1a1c19ec19c3198e195f1936190e18dd18b018831858182a180317d517ab17821750172616fa16cb16a0166f1642161415eb15c21592156b1542151514ec14c6149a146d1447142013f213c9139e1372134e132312f912d512ad12871263123d121311ed11c711a311801154112c110010d910af108c106b1044101f0ff90fd40fb20f920f690f440f1c0efa0ed30eb50e930e6f0e480e290e010ddf0db80d940d6c0d4f0d310d0a0ce60cca0ca90c8b0c6a0c490c230c040be30bc20ba40b870b630b430b230b020ae40ac50aa90a8e0a700a4d0a2f0a1409f309d309b90998097a0958093e091e090608e908c808af088e0873085d08460828080907f007d407b8079c0784076c07550738071d070406e606cf06b306960683066e0651063a0624060b05f305da05bf05a7058f05780565054d05380523050e04fa04e404cd04b804a1048b04760461044c04350422040e03fa03e803d603c003ab039b038a03760363034f0342032b0319030b02f502e302d202c102b202a3028e02810270026102520242023402250214020701f701e701da01c901bd01b201a501990189017a016f016501560149013f01320127011b0112010700fb00f000e400db00d200c800bf00b500ac00a2009a009200890081007a007200690063005c0055004e00480042003d00360030002c00270022001e001900160012000f000b000900060004000200000000

private def row (k : ℕ) : ℕ := (counts >>> (16*k)) % 65536

private def tally (D a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally D a i + (if Nat.gcd (a+i) D = 1 then 1 else 0)

private def valid (k : ℕ) : Bool :=
  row (k+1) == row k + tally (k+1).factorial (k^2+1) (2*k+1)

private theorem test_iff {m x : ℕ} (hm : 2 ≤ m) (hx : m < x) (hb : x ≤ m^2) :
    Nat.gcd x m.factorial = 1 ↔ x.Prime := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := (Nat.minFac_sq_le_self (by omega) hn).trans hb
    have hr : x.minFac ≤ m := by nlinarith
    exact hp.ne_one ((hc.coprime_dvd_left (Nat.minFac_dvd x)).eq_one_of_dvd
      (hp.dvd_factorial.mpr hr))
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => hx.not_ge (hp.dvd_factorial.mp h))

private theorem tally_spec {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hi : i ≤ 2*k+1) :
    Nat.count Nat.Prime (k^2 + 1 + i) =
      Nat.count Nat.Prime (k^2 + 1) + tally (k+1).factorial (k^2 + 1) i := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    have he : Nat.gcd (k^2+1+i) (k+1).factorial = 1 ↔ (k^2+1+i).Prime :=
      test_iff (by omega) (by nlinarith) (by nlinarith)
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), tally, if_congr he rfl rfl,
      Nat.add_assoc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment2 : ∀ i : Fin 32, valid (2 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment34 : ∀ i : Fin 32, valid (34 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment66 : ∀ i : Fin 32, valid (66 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment98 : ∀ i : Fin 32, valid (98 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment130 : ∀ i : Fin 32, valid (130 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment162 : ∀ i : Fin 32, valid (162 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment194 : ∀ i : Fin 32, valid (194 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment226 : ∀ i : Fin 32, valid (226 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment258 : ∀ i : Fin 32, valid (258 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment290 : ∀ i : Fin 32, valid (290 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment322 : ∀ i : Fin 32, valid (322 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment354 : ∀ i : Fin 32, valid (354 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment386 : ∀ i : Fin 32, valid (386 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment418 : ∀ i : Fin 32, valid (418 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment450 : ∀ i : Fin 32, valid (450 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment482 : ∀ i : Fin 32, valid (482 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment514 : ∀ i : Fin 32, valid (514 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment546 : ∀ i : Fin 32, valid (546 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment578 : ∀ i : Fin 32, valid (578 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment610 : ∀ i : Fin 32, valid (610 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment642 : ∀ i : Fin 32, valid (642 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment674 : ∀ i : Fin 32, valid (674 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment706 : ∀ i : Fin 32, valid (706 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment738 : ∀ i : Fin 32, valid (738 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment770 : ∀ i : Fin 32, valid (770 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment802 : ∀ i : Fin 32, valid (802 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem segment834 : ∀ i : Fin 6, valid (834 + i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem segmentRange (x : ℕ) (hl : 2 ≤ x) (hr : x < 840) : valid x = true := by
  by_cases h2 : x < 34
  · have hh := segment2 ⟨x - 2, by omega⟩
    change valid (2 + (x - 2)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2 ≤ x)] at hh
  by_cases h34 : x < 66
  · have hh := segment34 ⟨x - 34, by omega⟩
    change valid (34 + (x - 34)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 34 ≤ x)] at hh
  by_cases h66 : x < 98
  · have hh := segment66 ⟨x - 66, by omega⟩
    change valid (66 + (x - 66)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 66 ≤ x)] at hh
  by_cases h98 : x < 130
  · have hh := segment98 ⟨x - 98, by omega⟩
    change valid (98 + (x - 98)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 98 ≤ x)] at hh
  by_cases h130 : x < 162
  · have hh := segment130 ⟨x - 130, by omega⟩
    change valid (130 + (x - 130)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 130 ≤ x)] at hh
  by_cases h162 : x < 194
  · have hh := segment162 ⟨x - 162, by omega⟩
    change valid (162 + (x - 162)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 162 ≤ x)] at hh
  by_cases h194 : x < 226
  · have hh := segment194 ⟨x - 194, by omega⟩
    change valid (194 + (x - 194)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 194 ≤ x)] at hh
  by_cases h226 : x < 258
  · have hh := segment226 ⟨x - 226, by omega⟩
    change valid (226 + (x - 226)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 226 ≤ x)] at hh
  by_cases h258 : x < 290
  · have hh := segment258 ⟨x - 258, by omega⟩
    change valid (258 + (x - 258)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 258 ≤ x)] at hh
  by_cases h290 : x < 322
  · have hh := segment290 ⟨x - 290, by omega⟩
    change valid (290 + (x - 290)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 290 ≤ x)] at hh
  by_cases h322 : x < 354
  · have hh := segment322 ⟨x - 322, by omega⟩
    change valid (322 + (x - 322)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 322 ≤ x)] at hh
  by_cases h354 : x < 386
  · have hh := segment354 ⟨x - 354, by omega⟩
    change valid (354 + (x - 354)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 354 ≤ x)] at hh
  by_cases h386 : x < 418
  · have hh := segment386 ⟨x - 386, by omega⟩
    change valid (386 + (x - 386)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 386 ≤ x)] at hh
  by_cases h418 : x < 450
  · have hh := segment418 ⟨x - 418, by omega⟩
    change valid (418 + (x - 418)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 418 ≤ x)] at hh
  by_cases h450 : x < 482
  · have hh := segment450 ⟨x - 450, by omega⟩
    change valid (450 + (x - 450)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 450 ≤ x)] at hh
  by_cases h482 : x < 514
  · have hh := segment482 ⟨x - 482, by omega⟩
    change valid (482 + (x - 482)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 482 ≤ x)] at hh
  by_cases h514 : x < 546
  · have hh := segment514 ⟨x - 514, by omega⟩
    change valid (514 + (x - 514)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 514 ≤ x)] at hh
  by_cases h546 : x < 578
  · have hh := segment546 ⟨x - 546, by omega⟩
    change valid (546 + (x - 546)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 546 ≤ x)] at hh
  by_cases h578 : x < 610
  · have hh := segment578 ⟨x - 578, by omega⟩
    change valid (578 + (x - 578)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 578 ≤ x)] at hh
  by_cases h610 : x < 642
  · have hh := segment610 ⟨x - 610, by omega⟩
    change valid (610 + (x - 610)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 610 ≤ x)] at hh
  by_cases h642 : x < 674
  · have hh := segment642 ⟨x - 642, by omega⟩
    change valid (642 + (x - 642)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 642 ≤ x)] at hh
  by_cases h674 : x < 706
  · have hh := segment674 ⟨x - 674, by omega⟩
    change valid (674 + (x - 674)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 674 ≤ x)] at hh
  by_cases h706 : x < 738
  · have hh := segment706 ⟨x - 706, by omega⟩
    change valid (706 + (x - 706)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 706 ≤ x)] at hh
  by_cases h738 : x < 770
  · have hh := segment738 ⟨x - 738, by omega⟩
    change valid (738 + (x - 738)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 738 ≤ x)] at hh
  by_cases h770 : x < 802
  · have hh := segment770 ⟨x - 770, by omega⟩
    change valid (770 + (x - 770)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 770 ≤ x)] at hh
  by_cases h802 : x < 834
  · have hh := segment802 ⟨x - 802, by omega⟩
    change valid (802 + (x - 802)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 802 ≤ x)] at hh
  have hh := segment834 ⟨x - 834, by omega⟩
  change valid (834 + (x - 834)) = true at hh
  rwa [Nat.add_sub_of_le (by omega : 834 ≤ x)] at hh

private theorem row_spec (k : ℕ) (hk : k ≤ 840) : row k = Nat.primeCounting (k^2) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    by_cases hs : 2 ≤ k
    · have h := segmentRange k hs (by omega)
      rw [valid, beq_iff_eq, ih (by omega)] at h
      rw [h]
      change _ = Nat.count Nat.Prime ((k+1)^2+1)
      rw [show (k+1)^2+1 = k^2+1+(2*k+1) by ring, tally_spec hs _ le_rfl]
      rfl
    · interval_cases k <;> decide +kernel

end Moss


namespace Moss

private def phiPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def phiDivisor (n : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (fun p v => if n % p = 0 then p else v) n

private theorem phiDivisor_eq (n : ℕ) (hn : 0 < n) (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hd : ∀ d ∈ ps, 2 ≤ d) (hm : n.minFac ∈ ps ∨ n.minFac = n) :
    phiDivisor n ps = n.minFac := by
  induction ps with
  | nil =>
    simp only [List.not_mem_nil, false_or] at hm
    exact hm.symm
  | cons d ps ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hm
    change (if n % d = 0 then d else phiDivisor n ps) = _
    split
    · rename_i h
      have hdvd := Nat.dvd_of_mod_eq_zero h
      refine le_antisymm ?_ (Nat.minFac_le_of_dvd (hd d List.mem_cons_self) hdvd)
      rcases hm with (e | hmem) | e
      · exact e.ge
      · exact (hs.1 _ hmem).le
      · rw [e]
        exact Nat.le_of_dvd hn hdvd
    · rename_i h
      have hne : n.minFac ≠ d := fun e => h (e ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
      exact ih hs.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp)) (by tauto)

private theorem phiSmall : ∀ d : ℕ, d ≤ 80 → d.Prime → d ∈ phiPrimes := by
  decide +kernel

private def phiLoop : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    if n = 1 then 1 else
      let p := phiDivisor n phiPrimes
      let m := n / p
      (if m % p = 0 then p else p - 1) * phiLoop k m

private theorem phiLoop_eq (k n : ℕ) (hn : 0 < n) (hb : n ≤ 6400)
    (hk : n < 2 ^ k) : phiLoop k n = n.totient := by
  induction k generalizing n with
  | zero => simp at hk; omega
  | succ k ih =>
    rw [phiLoop]
    split
    · rename_i h
      rw [h, Nat.totient_one]
    · rename_i h
      have hp := Nat.minFac_prime h
      have hf : phiDivisor n phiPrimes = n.minFac := by
        apply phiDivisor_eq n hn phiPrimes (by decide +kernel) (by decide +kernel)
        by_cases hprime : n.Prime
        · exact Or.inr hprime.minFac_eq
        · left
          have hs := Nat.minFac_sq_le_self hn hprime
          exact phiSmall _ (by nlinarith) hp
      have hd := Nat.minFac_dvd n
      have hm : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hlt : n / n.minFac < 2 ^ k := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [pow_succ] at hk
        exact hk.trans_le (Nat.mul_le_mul_left _ hp.two_le)
      rw [hf]
      dsimp only
      rw [ih _ hm ((Nat.div_le_self _ _).trans hb) hlt]
      refine Eq.trans ?_ (congrArg Nat.totient (Nat.mul_div_cancel' hd))
      split
      · rename_i hdvd
        exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hdvd)).symm
      · rename_i hndvd
        exact (Nat.totient_mul_of_prime_of_not_dvd hp
          (fun e => hndvd (Nat.mod_eq_zero_of_dvd e))).symm

def phi (n : ℕ) : ℕ := phiLoop 13 n

theorem phi_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 6400) : phi n = n.totient :=
  phiLoop_eq 13 n hn hb (lt_of_le_of_lt hb (by decide))

end Moss

namespace Moss

-- The same estimate is used by @ordinarybob in oeis-a263319.R1.H3.R1.H1.
-- Track the exceptional factor 2 by marking which coprime component is even.
theorem height (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  have aux : n ≤ n.totient ^ 2 ∨ (2 ∣ n ∧ n ≤ 2 * n.totient ^ 2) := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => exact Or.inl (Nat.zero_le _)
    | prime_pow p k hp =>
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
        have hpow : p ^ k ≤ (p ^ k) ^ 2 := by
          have hpos : 0 < p ^ k := pow_pos hp.pos _
          nlinarith
        by_cases h : p = 2
        · subst p
          exact Or.inr ⟨dvd_mul_left _ _, by simpa [mul_comm] using hpow⟩
        · have h3 : 2 ≤ p - 1 := by
            have := hp.two_le
            omega
          have hpred : p ≤ (p - 1) ^ 2 := by
            have : p = (p - 1) + 1 := by omega
            nlinarith
          exact Or.inl (Nat.mul_le_mul hpow hpred)
    | coprime a b _ _ hab ha hb =>
      rw [Nat.totient_mul hab, mul_pow]
      rcases ha with ha | ⟨ea, ha⟩ <;> rcases hb with hb | ⟨eb, hb⟩
      · exact Or.inl (Nat.mul_le_mul ha hb)
      · exact Or.inr ⟨dvd_mul_of_dvd_right eb _, by
          rw [mul_left_comm]
          exact Nat.mul_le_mul ha hb⟩
      · exact Or.inr ⟨dvd_mul_of_dvd_left ea _, by
          rw [← mul_assoc]
          exact Nat.mul_le_mul ha hb⟩
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ea eb hab)
  rcases aux with h | ⟨_, h⟩ <;> omega

end Moss

namespace Moss

/- Displacements and slots describe a candidate left inverse. The kernel
   must recover the index from the product alone at every input. -/
private def displacement : ℕ := 0x5001a001300250000000200080027001100040001002b000700010000000400040002000700100008000000010004000900030006000300110008002d001700070001000900020014001f00070008003700030018000500150000000000000005002700080007000400070022000b0046000500160000000000020000000a001300040000001200090000000100010042001500010005000f000100110000000a001a001500010029000c0009000200010003002500120019000200260001000e00020015000c00040000003300020005000a0009001000260000001400020005000000070001000000020000001c000200000001000300040000000100000007000000180003000c001500000020001e0006001200000002000b00010000000000070015000e00000000000000030002001a0008001c00030015000a0005000b0001000400070000000100030001000000010006000000010010000500000007000b000000130000000d000000030014000b000e00040001000000000000001f00030009000600040002001b000a000300010000000f000000140004000500070009000200110000000400000001000800000000001100020000000b00320002000700120000000900020000000000000010000f000700000003001000090002000300080008000600000002000900030001000200090000000000010004000b0000000800030012000a0003000000000000000000130002000000010000000c0000001600000007002200030001000100070001

private def slots : ℕ := 0x19f000001730000008a022a000001460000006801e302c000e0013400cc0330033900c202070178029801c202450049015b005101ff0113023d02570000028a0052003502ff027e01f2026e016f0000000000b600c100cd010a024b0319034502dd02900326016c031601ac016b00000227010d000000bb0079021900e802c2023c024800da02aa021c00c501f4033e0061024401e2000000000000003001eb0126019000b2015c02d5016a0000030f002c0138027c0000009301fa0209019502a602170000003b0179013c009801f800000167017001b5023f024e01cb020101d801b900560000029b01d202f100f0015300a802bf0000000001a801d001a300ec020c0288000000000255006b033f027400a9009c007b018501e6005f0231033d017f00dc02e9010600fb032500830114004602ec00960000029401a6013a00b100af02cd024000e101e703440000000000aa00000000008f00000000029e030602de0115004501f6029d022d0000005b033b0295014702540000000000000000000000000000026800000000029c007c000000db000002380000015e00d000000000002b00ef02fa002700d6014902b3026201770000028d017b0000012702c5024701b100ed0218011c031702ca030d00d7022f033c01ba01b7004b01a000f3027501ae0044031d00a5032e019d033200000285004201f70047007501e1013e0249031202e200ad0266018c01e001d7004a010000b702db012900e40104031301b000b5029600890197007a00ae007d0335011b02670034033a013001be01760073007700f80086011a005a0348021e0193014d00c6012801cf033101610253018d003a0141003c025c02cb00cf02a3007801ef0260029f01fe015a026f0000031802df00be031a01a7000002a801d601420171018b019202f2003d034000eb0188006d0000030201ea014c025a0094005e02e00263027d012402590283000000000102025d020f00ea01ad02a0000001a903200163021f02ce02eb000001c5030a014500c4027301c0013d0000029a0148019100000328006701940333032702d202f40243026501aa00b00198023b0308011d004d00d1026d0280028601590300010c00bf022b010e01120181032a00c901a103220069032d00a4002300c702f0023900550105023700000000003101500000030e0000010700000120000000d8008201dc02e5006600a300280091000002b0008801d100d5000000b801c6011f023e026b01ed021b01cc00e6000000260315025000ab02b702ba0103028100e3000001dd01f30000010100ee0269033401660000001f00c802cf021400e200de002a0278017c008002000119022400f7032b028200290109019a00d4004f02d10158007102c7029702cc02a500900310002f01ee02720122034300a6026a020600f6003e01c30230005002bb02e1031401620000000001a401e50000000002c1024c000001b40236014000ac019b000000f10000031b01bc015401f1009f0174000002bc000002f5007600000342000001df00f20123000000000000025201c800a7021101fd00fc004300000059018a0036027b032300000000012f011700ce025e00ff01b8001d00c3002102f602c4025f00ba01fc00000000031f0000023a00000258034100000000020a0000011e008e000002d900b30054012d00d900000233000000fa02b40000021a012e00000057000002700000000000000229020e02b5003f01ab00e9017d0261002200f502b200fe01c9010b024202e603210205021002c80180009a020d013601e4007e000000a200000307000002b8030b02200000003700000000022800410189021d00e502d700000000019c02c601c701db0337000002d40000030c008c0203012a01d902d0012c021201520024006e02e40169028e0234032f028b026c01310020015703290256031c0324014e0000015d01da02c901990225000002ac0000003200e7018200bd010f02e30060003900650000000001ca0116000001d400000000011801b2025b028c02be0000000003090000013f0204024600dd02f70074031e02c3028702af004c01e801d5000002990000030302fb0000000001c40139024d02ef00fd007202e700df020b00f902b90095000002a9027702ae03470168015101ce01af0172022302a10070001b01f00000029300000085006401bf02130226028f00000000000002d802ab02bd01ec015501bb02890164001902f9004e02a7006f006a00a10264027f0208031102350000007f013302f3000000c0000001b301cd02ad0048014a001700b4001c0346015601650241000000000000002d000000330000000001210000017e00000000022c0000000002a2000002ee00000338000002020144000002d602fc0292012b000000000000000001fb00ca001a001e02d3014f002e00000063008d008b00000000024a00cb027a01a5013202ed0187005300000000000002dc000000000000018f00000038025100580000016e00160062032c0099021502ea01e90000008700b90186015f000002fe0108001301c100f401960279022101f90284022e018301de001502fd013b00bc009d0018011001d302f80232030500400092017a0011006c00a002da027602b60084000001f5018401350222000502a4009b02910111005d0014024f00000000014b002502160125030102710304018e0097000d01430137016d0010001202e80175009e00d3000902b1000f00810160019e01a200040008000e000b00d20336000c000301bd000a01b6005c0002000700010006

private def recover (v : ℕ) : ℕ :=
  let d := (displacement >>> (16 * (v % 283))) % 65536
  (slots >>> (16 * ((v / 283 + d) % 1009))) % 65536

private def val (n : ℕ) : ℕ := n * phi n * row n

private def good (n : ℕ) : Bool :=
  (recover (val n) == n) && (decide (600 < n) || decide (val n ≤ 11000000000))

private def above (n : ℕ) : Bool :=
  decide (11000000000 < n * phi n * 56969)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem inverse1 : ∀ i : Fin 210, good (1 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem inverse211 : ∀ i : Fin 210, good (211 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem inverse421 : ∀ i : Fin 210, good (421 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem inverse631 : ∀ i : Fin 210, good (631 + i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem inverseRange (x : ℕ) (hl : 1 ≤ x) (hr : x < 841) : good x = true := by
  by_cases h1 : x < 211
  · have hh := inverse1 ⟨x - 1, by omega⟩
    change good (1 + (x - 1)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1 ≤ x)] at hh
  by_cases h211 : x < 421
  · have hh := inverse211 ⟨x - 211, by omega⟩
    change good (211 + (x - 211)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 211 ≤ x)] at hh
  by_cases h421 : x < 631
  · have hh := inverse421 ⟨x - 421, by omega⟩
    change good (421 + (x - 421)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 421 ≤ x)] at hh
  have hh := inverse631 ⟨x - 631, by omega⟩
  change good (631 + (x - 631)) = true at hh
  rwa [Nat.add_sub_of_le (by omega : 631 ≤ x)] at hh

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail841 : ∀ i : Fin 212, above (841 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail1053 : ∀ i : Fin 212, above (1053 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail1265 : ∀ i : Fin 212, above (1265 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail1477 : ∀ i : Fin 212, above (1477 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail1689 : ∀ i : Fin 212, above (1689 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail1901 : ∀ i : Fin 212, above (1901 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail2113 : ∀ i : Fin 212, above (2113 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail2325 : ∀ i : Fin 212, above (2325 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail2537 : ∀ i : Fin 212, above (2537 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail2749 : ∀ i : Fin 212, above (2749 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail2961 : ∀ i : Fin 212, above (2961 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail3173 : ∀ i : Fin 212, above (3173 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail3385 : ∀ i : Fin 212, above (3385 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail3597 : ∀ i : Fin 212, above (3597 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail3809 : ∀ i : Fin 212, above (3809 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem tail4021 : ∀ i : Fin 204, above (4021 + i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem tailRange (x : ℕ) (hl : 841 ≤ x) (hr : x < 4225) : above x = true := by
  by_cases h841 : x < 1053
  · have hh := tail841 ⟨x - 841, by omega⟩
    change above (841 + (x - 841)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 841 ≤ x)] at hh
  by_cases h1053 : x < 1265
  · have hh := tail1053 ⟨x - 1053, by omega⟩
    change above (1053 + (x - 1053)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1053 ≤ x)] at hh
  by_cases h1265 : x < 1477
  · have hh := tail1265 ⟨x - 1265, by omega⟩
    change above (1265 + (x - 1265)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1265 ≤ x)] at hh
  by_cases h1477 : x < 1689
  · have hh := tail1477 ⟨x - 1477, by omega⟩
    change above (1477 + (x - 1477)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1477 ≤ x)] at hh
  by_cases h1689 : x < 1901
  · have hh := tail1689 ⟨x - 1689, by omega⟩
    change above (1689 + (x - 1689)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1689 ≤ x)] at hh
  by_cases h1901 : x < 2113
  · have hh := tail1901 ⟨x - 1901, by omega⟩
    change above (1901 + (x - 1901)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 1901 ≤ x)] at hh
  by_cases h2113 : x < 2325
  · have hh := tail2113 ⟨x - 2113, by omega⟩
    change above (2113 + (x - 2113)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2113 ≤ x)] at hh
  by_cases h2325 : x < 2537
  · have hh := tail2325 ⟨x - 2325, by omega⟩
    change above (2325 + (x - 2325)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2325 ≤ x)] at hh
  by_cases h2537 : x < 2749
  · have hh := tail2537 ⟨x - 2537, by omega⟩
    change above (2537 + (x - 2537)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2537 ≤ x)] at hh
  by_cases h2749 : x < 2961
  · have hh := tail2749 ⟨x - 2749, by omega⟩
    change above (2749 + (x - 2749)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2749 ≤ x)] at hh
  by_cases h2961 : x < 3173
  · have hh := tail2961 ⟨x - 2961, by omega⟩
    change above (2961 + (x - 2961)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 2961 ≤ x)] at hh
  by_cases h3173 : x < 3385
  · have hh := tail3173 ⟨x - 3173, by omega⟩
    change above (3173 + (x - 3173)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 3173 ≤ x)] at hh
  by_cases h3385 : x < 3597
  · have hh := tail3385 ⟨x - 3385, by omega⟩
    change above (3385 + (x - 3385)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 3385 ≤ x)] at hh
  by_cases h3597 : x < 3809
  · have hh := tail3597 ⟨x - 3597, by omega⟩
    change above (3597 + (x - 3597)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 3597 ≤ x)] at hh
  by_cases h3809 : x < 4021
  · have hh := tail3809 ⟨x - 3809, by omega⟩
    change above (3809 + (x - 3809)) = true at hh
    rwa [Nat.add_sub_of_le (by omega : 3809 ≤ x)] at hh
  have hh := tail4021 ⟨x - 4021, by omega⟩
  change above (4021 + (x - 4021)) = true at hh
  rwa [Nat.add_sub_of_le (by omega : 4021 ≤ x)] at hh


private def F (n : ℕ) := (n^2).totient * Nat.primeCounting (n^2)

private theorem F_eq (n : ℕ) (hn : 0 < n) :
    F n = n * n.totient * Nat.primeCounting (n^2) := by
  have h := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self] at h
  have hsq : (n^2).totient = n * n.totient := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    rw [sq, h]
    ring
  rw [F, hsq]

private theorem val_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 840) : val n = F n := by
  rw [F_eq n hn, val, phi_eq n hn (by omega), row_spec n hb]

private theorem large (n : ℕ) (hn : 840 < n) : 11000000000 < F n := by
  have hp : 56969 ≤ Nat.primeCounting (n^2) := by
    have he : Nat.primeCounting (840^2) = 56969 := by
      rw [← row_spec _ le_rfl]
      decide +kernel
    rw [← he]
    exact Nat.monotone_primeCounting (Nat.pow_le_pow_left hn.le 2)
  rw [F_eq n (by omega)]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ hp)
  by_cases h : n < 4225
  · have hh := tailRange n hn h
    rw [above, decide_eq_true_eq, phi_eq n (by omega) (by omega)] at hh
    exact hh
  · have ht : 46 ≤ n.totient := by
      have hlt := height n
      by_contra! hm
      nlinarith
    have : 4225 * 46 ≤ n * n.totient := Nat.mul_le_mul (by omega) ht
    omega

theorem separate (m n : ℕ) (hm : 0 < m) (hm' : m ≤ 600) (hn : 0 < n)
    (h : F m = F n) : m = n := by
  have ha := inverseRange m hm (by omega)
  simp only [good, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    val_eq m hm (by omega)] at ha
  have hn' : n ≤ 840 := by
    by_contra! ht
    have hh := large n ht
    omega
  have hb := inverseRange n hn (by omega)
  simp only [good, Bool.and_eq_true, beq_iff_eq, val_eq n hn hn'] at hb
  exact ha.1.symm.trans ((congrArg recover h).trans hb.1)

end Moss

theorem OMA.solution : OMA.R_oeis_a263319_R1_H3_R1_H2_R1.H1 := by
  intro m n _ hm hm' hn he
  exact Moss.separate m n hm' hm hn he
