import OMAReductions.R_oeis_a228431_R2_H2_R1_H2_R1

/-!
On n = 2302 + 3i shift y units from the triangular index into the hexagonal index.
Each byte is one displacement. The single primorial below contains
all possible least prime divisors of composite candidates.
-/

private def wheel : ℕ := 0x2be10433463e810caf772a7f9abbb959744d12a09cc9576abf29ca197d0735f9aa2f47289a62443e8fdd1464f8bcaeb2c0dc22e3562e99b4eb5554edef9be5041f892d8a8ddc8632063a35b47954897e4ed0efb31591a819b0ede195ba4c79f7c2a978a9e03b2580e19f353423acc0eb49057a4c35b7ba7de34d65f771b4af5f7ef4da07e0c34db34f6d73b93c5b2e16527be7ca01bd2c708aa6e6c8fb64e815e442ee054e0c6ba559085968cc620fb676d7126e5c8d0055193491fa1a5058af1376cdce01ac3b9d60391445cdc2facf4c8e20e0c3a86d710913e972dacadf76894cca407b21ddbb4c38d9ff1d984612956bde0bdc3f4a3b662eaf2cd29a00c1dbcaba50ff708353ddaf9ec0e1085f2e3885352aa2cec249766c3e8432b96c38a8ca8dc92952d0515cabac13f8eb0519b4bc6064e31e9aa1de364de89cf30fffbef253517ff58fa5825cf16509ab50829fa52e59dfeb8d276db52a45059222cad89145c34def124a32c4c2a654c8d386685ccd10a55e21d9407bba4c54687569099888a50c32a6427b165a2b19b5b9651afac224992efc29b109d77d9d821ac5ba997c2e6a2bbb0627469c4c4d1c20f4e52eb7febae8a53386e8da7421c6987d7f5b455f9acd6a7633ef2bbd3cd54284957a0326290ed3e28a2a6f2fa0882bede7f2774cb05ef492de10715522049fce539c716ba96115f19660c9477747e1142c61d58e86665f78587bab2e8df1e124ee68498fa84b7da824518e7bf05be80f586940433a0d3c46bec04bf1681146c9ce7b29fd0f360618b6afcc2e0531c9e01f691faf1f4270e5734bc9700fcd57c2b0da1e88061ef0dff2db5f9e8dfb9f893e21cec7cfa66f1cda99fafbc1f8daa8aeeb2399b29e7de42731183ff75c9ebae6d05391e7dd9733693b6396fcd323ec8852

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem wheel_hits : ∀ i : Fin 29, ∀ j : Fin 128,
    Nat.gcd (2+i.val*128+j.val) wheel ≠ 1 := by
  decide +kernel

private theorem certify {p : ℕ}
    (lo : 1 < p) (hi : p < 3601^2) (h : Nat.gcd p wheel = 1) : p.Prime := by
  by_contra ne
  have a := Nat.minFac_sq_le_self (by omega : 0 < p) ne
  have b := Nat.minFac_prime (show p ≠ 1 by omega)
  have c : p.minFac ≤ 3600 := by
    by_contra! big
    have z := Nat.mul_le_mul (show 3601 ≤ p.minFac by omega) (show 3601 ≤ p.minFac by omega)
    rw [sq] at a hi
    omega
  have dlo := b.two_le
  have bad := wheel_hits ⟨(p.minFac-2)/128,by omega⟩ ⟨(p.minFac-2)%128,by omega⟩
  change Nat.gcd (2+(p.minFac-2)/128*128+(p.minFac-2)%128) wheel ≠ 1 at bad
  rw [show 2+(p.minFac-2)/128*128+(p.minFac-2)%128=p.minFac by omega] at bad
  exact bad (Nat.Coprime.of_dvd_left (Nat.minFac_dvd p) h)

private def isMarked (p : ℕ) : Bool :=
  decide (1 < p) && decide (p < 3601^2) && (Nat.gcd p wheel == 1)

private theorem marked_prime {p : ℕ} (h : isMarked p = true) : p.Prime := by
  simp only [isMarked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact certify h.1.1 h.1.2 h.2

private def pos (i : ℕ) := 2302 + 3 * i

private def claim (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x+1) / 2 + y * (2*y-1)).Prime

private def test (n y : ℕ) : Bool :=
  let x := n-y
  decide (0 < y ∧ y < n) && isMarked (x*(x+1)/2 + y*(2*y-1))

private theorem useMark {n y : ℕ} (h : test n y = true) : claim n := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n-y,y,by omega,h.1.1,by omega,marked_prime h.2⟩


private def sweep (z i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (pos i) (z%256) && sweep (z/256) (i+1) k

private def span (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → claim (pos i)

private theorem fill (z a k : ℕ) (h : sweep z a k = true) : span a (a+k) := by
  induction k generalizing a z with
  | zero => intro i le lt; omega
  | succ k ih =>
    intro i le lt
    rw [sweep,Bool.and_eq_true] at h
    by_cases e : i = a
    · subst i
      exact useMark h.1
    exact ih (z/256) (a+1) h.2 i (by omega) (by omega)

private theorem link {a b c : ℕ} (l : span a b) (r : span b c) : span a c := by
  intro i le lt
  by_cases u : i < b
  · exact l i le u
  exact r i (by omega) lt

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows0 : span 0 95 := by
  apply fill 0x10407120601100716280c0f19090f03010c0c0a0d09071209150f0a0101031b0a01070306251b0712090f031e210c064504030709151b071204070616185b0309010f0a01150c0706010f120601030f3d1c0c070901030f01241c0309011b 0 95
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows95 : span 95 191 := by
  apply fill 0x6041b06360c030719150c1b0101181306043712160424070d281f030a040c0606010c0a09010c070a041006010103060601042a0128030701091b120910031e120104030109040615010c0f2a010f07421c030a250403030609071606011f06 95 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows191 : span 191 287 := by
  apply fill 0x15010303061004063d0c040a09041b120a0d0c073618030a011804120d28034f0d040f031618040a01090c1f09010f030901130a21150406060c1b062531041b061007030110030a06210407220d040a0d0103061501070309091b0f010c0f06 191 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows287 : span 287 383 := by
  apply fill 0x9040703010c0c0a010104130139030601040406010c1b031510180609090412010d031b3101100622041f07150c1307010924030101031606011b0a060c1b031524100f1504072b2e01280a122807031504180321010c22090c04070118031b 287 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows383 : span 383 479 := by
  apply fill 0xa010c06420d1f1b0904030a09040c0a0101181b06011306010d0c06250404060110030301040f030610100a0d0c1b0301100f063101030315010c1606180c0a0d0407131e0c0f070124570725100f130601030f06090f06060c0c0f12240706 383 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows479 : span 479 575 := by
  apply fill 0x9010403060d042e0d0134070a0124030a09070601090c120a091c0f011803030a041b06010c030a01041b030a0d0327010403030a101f06092d1306160c0f0606041f0f2228130f060c1806060c2b13090104033631181b0901031e01180703 479 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows575 : span 575 671 := by
  apply fill 0x10c0316122418032221040712150306150104062d0c1c0f09010c0f0115071f0104071b22011b0601010f0706040313014910120610100616090c032509030f250118032e010403060c032e0d190703010c10130109040a01010f0336180307 575 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows671 : span 671 767 := by
  apply fill 0x1224071b060c0c2a0609100706150703010c030a21040c0619010f031218041615180c0701010c1b210c040f0a0124121509071b01010f0306150f1e01011b0a0904370342281b0625010c1309090307060c030a0a180712010c070a01150f16 671 96
  decide +kernel

private theorem allRows : span 0 767 := (link (link (link rows0 rows95) (link rows191 rows287)) (link (link rows383 rows479) (link rows575 rows671)))

theorem OMA.solution : OMA.R_oeis_a228431_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi cls
  have hit := allRows ((n-2302)/3) (Nat.zero_le _) (by omega)
  rw [show pos ((n-2302)/3) = n by unfold pos; omega] at hit
  exact hit
