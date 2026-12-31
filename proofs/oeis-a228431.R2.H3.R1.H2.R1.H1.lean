import OMAReductions.R_oeis_a228431_R2_H3_R1_H2_R1

/-!
On n = 2303 + 3i shift y units from the triangular index into the hexagonal index.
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

private def pos (i : ℕ) := 2303 + 3 * i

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
  apply fill 0x2504130128071f2e015b13220128072228045e010d042e4619072249282816161007071604072e5e014f0701611f0a2228102b01401f162e284013011c07131619070a0d040422190d404631281c130a0d284f16044316010d07130a0d2822 0 95
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows95 : span 95 191 := by
  apply fill 0x1044f2204ac160101072e220104075e0d104f22012b0a0d2504132e0113220128042e16011f07011943132e1c103a01011c0a25044c0a010d28220d190413014c1f070125100701100413161007220a01100a01011f4f2e10432e01014f220a 95 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows191 : span 191 287 := by
  apply fill 0x6104070a25070a31251007011c041f01040416010107132204100a2e25701f010d37523a1907072231043a3d1007e20d040713161028070110040a01251f670a4c10071601040a19010713497c1c13010137130a34434316011c0a0a0407133a 191 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows287 : span 287 383 := by
  apply fill 0xd37223d40101355010407162504073128132b25011c160155040a2501072b3128074f011004760110040716011f1f0a1013131628344f0101044f3104071601104337190d07070a012b0a220143133d3428070d4c072b0a011013011010070d 287 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows383 : span 383 478 := by
  apply fill 0x1f133d10042b2e28130701314c131658341631342b160a10103a315507163a013413011c04226a01074f0a01071301041007013110070125132e52012b0a6a0d1f070a341c1316011f160a010437016404130a251f522210074f0d0d8b3a0a 383 95
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows478 : span 478 574 := by
  apply fill 0x284f16252b1f2210102b2e0d1c133a01072b2e4904223101101601012843190104460d25040a16017c2b0d0104072e28374f0101071652281f1f0125282b0a2834072504072b3131040a2e310413190443220101100a1601041f161c28163d01 478 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows574 : span 574 670 := by
  apply fill 0x4c1f010d341f2e0413370d044f0a013104160a101013014c1f43250413071655403a01581f160a341016250d40075225130701011c16254904070d01042201100422010110070119402b0a10132b0d01071f3a04100701311f1f01040716467c 574 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows670 : span 670 766 := by
  apply fill 0x4013551004133a911c0a250413160131040a221943136a3d07462504040701491f1f0104130a8e011f0722317f072e01072b0a40371f161910af011013130a04070a0d1007136a0d13070a01046a0128132b2e014f1f5231041f0a4c7f130a01 670 96
  decide +kernel

private theorem allRows : span 0 766 := (link (link (link rows0 rows95) (link rows191 rows287)) (link (link rows383 rows478) (link rows574 rows670)))

theorem OMA.solution : OMA.R_oeis_a228431_R2_H3_R1_H2_R1.H1 := by
  intro n lo hi cls
  have hit := allRows ((n-2303)/3) (Nat.zero_le _) (by omega)
  rw [show pos ((n-2303)/3) = n by unfold pos; omega] at hit
  exact hit
