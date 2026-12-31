import OMAReductions.R_oeis_a228431_R2_H1_R1_H2_R1

/-!
On n = 2301 + 3i shift y units from the triangular index into the hexagonal index.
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

private def pos (i : ℕ) := 2301 + 3 * i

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
  apply fill 0xa0e0107171d082007020507021a081002011c0b0a1d1404020a011f0b020408021a051f070a25041a6204130b02012013190513021d01280b11010b0b61282b2601110717010507130108040711101c0a0e04130a05081002011d04020d05 0 95
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows95 : span 95 191 := by
  apply fill 0x205200407050504020e05131a0a08070b02050b1f010d0b160a05070a0201282b0a100716012c07260a010b0e1914080202040b170a011f022e111707013423020519070a02041002051d200e01042f0232112c0e01140b0a0105043e0a0813 95 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows191 : span 191 287 := by
  apply fill 0xe3a2804070105071a0a08102e0e05040e0a0d1f0202141c0b0e010402023404231601071301043702021104070d0d10070120232e3a05080a02011f0226041f3e1601100e050417070d250702011d071f25011002010d3713011d0713160513 191 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows287 : span 287 383 := by
  apply fill 0xa161c200b0125081a0d05041a011d141a021907022601140e220d203e0d41080a0204071a02010707011c37130101040211141f07010d1307190504020108072f0501040b02014c131a08201301011c07011c040e05100b131a011f470e0407 287 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows383 : span 383 479 := by
  apply fill 0x7190807021150070a011d0b161a1107070108130b0a010702020504170211043e0105070202051007290d0b020114130b0a0d040716011f02011407470a0414130204080e0134074f0205080a0d01140b1d080407011d071701082f02010104 383 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows479 : span 479 575 := by
  apply fill 0xa0d1d0813020d07160214040a0104070b010110071d0508070111100e010107130204103b0208130201041c0b0520130b0205041f0111100b0a01081a1114070225011f0702040702110d14020a0d047a0d11071a0501071f020108072e1104 479 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows575 : span 575 671 := by
  apply fill 0x3a0a04100702050407160d043a0510140b021d07021601040e012010221d081002010808071a14043e010407220504070b020504020508170211010707052910070a100707020d1413020104020111080a192020020120130a0204102205101f 575 96
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem rows671 : span 671 767 := by
  apply fill 0x1f0d01080e1d141407050804220d291f0e0510041311051f0e0e1923160501040a011104131a040402050513130e14141f1d0d04230e28130a0a012f0e05052b0e0e0404160104170a0e010807193d10020a01070a26050402021d28221a4004 671 96
  decide +kernel

private theorem allRows : span 0 767 := (link (link (link rows0 rows95) (link rows191 rows287)) (link (link rows383 rows479) (link rows575 rows671)))

theorem OMA.solution : OMA.R_oeis_a228431_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi cls
  have hit := allRows ((n-2301)/3) (Nat.zero_le _) (by omega)
  rw [show pos ((n-2301)/3) = n by unfold pos; omega] at hit
  exact hit
