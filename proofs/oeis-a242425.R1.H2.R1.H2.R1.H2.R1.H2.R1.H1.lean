import OMAReductions.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER with OpenAI Codex
-- Source: https://oeis.org/A242425
-- We use @gblacher2's first reduction and @William7743's weighted reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/032acbccb828e364814f08e282064da2d28b323d/reductions/oeis-a242425.R1.H2.R1.lean
-- The root estimate and the use of products build on the preceding interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/032acbccb828e364814f08e282064da2d28b323d/proofs/oeis-a242425.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
# Weighted prime inverse squares for 4746 < p ≤ 18984

We prove the estimate with an extra log 4 on the left. Keep the two
prime-power budgets separate until taking logs. A uniform budget at the
right endpoint would already fail for the four prime hits at p = 6301.

The witness table lists four pairs per prime, with no entries for composite
moduli. A scan of every integer certifies both coverage and the product
bound. The last 982 rows in increasing prime order extend the estimate
beyond the requested upper endpoint 9492.
-/

open Finset ArithmeticFunction Chebyshev

namespace PrimeInverseProducts

noncomputable def hits (p : ℕ) : Finset ℕ := by
  classical
  exact (Ioo 1 (p - 1)).filter fun n => ∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]

def budget (p : ℕ) : ℕ :=
  if p ≤ 6859 then 735134400
  else if p ≤ 10648 then 13967553600
  else if p ≤ 16807 then 1606268664000
  else 11243880648000

private lemma budget_pos (p : ℕ) : 0 < budget p := by
  unfold budget
  split_ifs <;> decide

private lemma root_le (n d m : ℕ) (hd : 0 < d) (h : n < (m + 1) ^ d) :
    ψ ((n : ℝ) ^ (d : ℝ)⁻¹) ≤ Real.log (Nat.lcmUpto m) := by
  rw [← psi_eq_log_lcmUpto, psi_eq_psi_coe_floor]
  apply psi_mono
  rw [Nat.cast_le]
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by positivity)).mpr
  rw [Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast h

private lemma upper (p : ℕ) (hp : p ≤ 18984) :
    ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) ≤
      Real.log (budget p) := by
  suffices ∃ u v : ℕ, p - 1 < (u+1)^3 ∧ p - 1 < (v+1)^5 ∧
      Nat.lcmUpto u * Nat.lcmUpto v = budget p by
    obtain ⟨u,v,hu,hv,e⟩ := this
    have pos : 0 < Nat.lcmUpto u * Nat.lcmUpto v := by rw [e]; exact budget_pos p
    have pu : 0 < Nat.lcmUpto u := Nat.pos_of_ne_zero fun h => by simp [h] at pos
    have pv : 0 < Nat.lcmUpto v := Nat.pos_of_ne_zero fun h => by simp [h] at pos
    rw [← e, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact add_le_add (root_le _ 3 u (by decide) hu) (root_le _ 5 v (by decide) hv)
  unfold budget
  split_ifs
  · exact ⟨18,5,by norm_num; omega,by norm_num; omega,by decide +kernel⟩
  · exact ⟨21,6,by norm_num; omega,by norm_num; omega,by decide +kernel⟩
  · exact ⟨25,6,by norm_num; omega,by norm_num; omega,by decide +kernel⟩
  · exact ⟨26,7,by norm_num; omega,by norm_num; omega,by decide +kernel⟩

/-- Product criterion, independent of the encoding, the number of terms and the prime bound. -/
theorem mass_of_product {p B : ℕ} (hB : 0 < B) {s : Finset ℕ}
    (sub : s ⊆ hits p) (pr : ∀ q ∈ s, Nat.Prime q) (large : B < ∏ q ∈ s, q) :
    Real.log (B : ℝ) < ∑ n ∈ hits p, Λ n := by
  have hreal : (B : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) := Nat.cast_lt.mpr large
  rw [Nat.cast_prod] at hreal
  calc
    _ < Real.log (∏ q ∈ s, (q : ℝ)) := Real.log_lt_log (by positivity) hreal
    _ = ∑ q ∈ s, Λ q := by
      rw [Real.log_prod (fun q hq => Nat.cast_ne_zero.mpr (pr q hq).ne_zero)]
      exact sum_congr rfl fun q hq => (vonMangoldt_apply_prime (pr q hq)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)

private def smallPrimes : ℕ := Nat.factorial 137

private lemma clear_of_prime {p : ℕ} (hp : p.Prime) (lo : 137 < p) :
    p.gcd smallPrimes = 1 := by
  exact (hp.coprime_factorial_of_lt lo).gcd_eq_one

private def good (q : ℕ) : Prop := 1 < q ∧ (q = 5 ∨ q = 13 ∨ q.gcd smallPrimes = 1)

private instance (q : ℕ) : Decidable (good q) := by unfold good; infer_instance

private lemma prime_of_good {q : ℕ} (h : good q) (hq : q < 18984) : q.Prime := by
  obtain ⟨hl,rfl | rfl | hg⟩ := h
  · decide
  · decide
  by_contra hc
  have hq' := Nat.minFac_prime (show q ≠ 1 by omega)
  have hlt : q.minFac ≤ 137 := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hc
    nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hq'.pos hlt)
  change q.minFac ∣ q.gcd smallPrimes at hd
  rw [hg] at hd
  exact hq'.ne_one (Nat.eq_one_of_dvd_one hd)

/- Read one 23-bit word at a time. Low 15 bits hold q and the next 8 hold k.
The strict upper bound for the next q precludes duplicate contributions. -/
private def check (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, acc, _ => decide (4 * budget p < acc)
  | j+1, top, acc, z =>
    let q := z % 32768
    let k := z / 32768 % 256
    decide (good q ∧ q < top ∧ 0 < k ∧ k^2 < p ∧ k^2*q % p = 1) &&
      check p j q (acc*q) (z / 8388608)

private theorem check_sound {p : ℕ} (lo : 1 < p) (hi : p ≤ 18984)
    (j top acc z : ℕ) (ht : top ≤ p-1) (h : check p j top acc z = true) :
    ∃ s : Finset ℕ, s ⊆ hits p ∧ s.card = j ∧ (∀ q ∈ s, q.Prime ∧ q < top) ∧
      4 * budget p < acc * ∏ q ∈ s, q := by
  induction j generalizing top acc z with
  | zero =>
    simp only [check, decide_eq_true_eq] at h
    exact ⟨∅, empty_subset _, rfl, by simp, by simpa using h⟩
  | succ j ih =>
    let q := z % 32768
    let k := z / 32768 % 256
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hq, hk, hkp, he⟩, tail⟩ := h
    have hqt : q < top := hq
    obtain ⟨s, hs, hcard, hall, hprod⟩ := ih q (acc*q) (z / 8388608) (by omega) tail
    have hn : q ∉ s := fun hmem => lt_irrefl q (hall q hmem).2
    have hm : q ∈ hits p := by
      classical
      rw [hits, mem_filter, mem_Ioo]
      exact ⟨⟨hg.1, lt_of_lt_of_le hqt ht⟩, k, hk, hkp, he.trans (Nat.mod_eq_of_lt lo).symm⟩
    refine ⟨insert q s, insert_subset hm hs, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hcard]
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact ⟨prime_of_good hg (by omega), hqt⟩
      exact ⟨(hall r hr).1, (hall r hr).2.trans hqt⟩
    · rw [prod_insert hn, ← mul_assoc]
      exact hprod

/- Each block is read downwards. Only integers coprime to 137! consume
a row. A prime in this range always consumes one. -/
private def scan (a : ℕ) : ℕ → List ℕ → Bool
  | 0, xs => xs.isEmpty
  | j+1, xs =>
    let p := a+j+1
    if p.gcd smallPrimes = 1 then
      match xs with
      | [] => false
      | z :: zs => check p 4 (p-1) 1 z && scan a j zs
    else scan a j xs

private def Covered (a b : ℕ) : Prop :=
  ∀ p : ℕ, a < p → p ≤ b → p.Prime → ∃ z, check p 4 (p-1) 1 z = true

private theorem join {a b c : ℕ} (ab : Covered a b) (bc : Covered b c) : Covered a c := by
  intro p h hp pr
  rcases le_or_gt p b with pb | pb
  · exact ab p h pb pr
  · exact bc p pb hp pr

private theorem checked (a j : ℕ) (xs : List ℕ) (ha : 137 ≤ a)
    (h : scan a j xs = true) : Covered a (a+j) := by
  induction j generalizing xs with
  | zero => intro p hl hh; omega
  | succ j ih =>
    simp only [scan] at h
    split at h
    · cases xs with
      | nil => contradiction
      | cons z zs =>
        change (check (a+j+1) 4 (a+j+1-1) 1 z && scan a j zs) = true at h
        rw [Bool.and_eq_true] at h
        obtain ⟨row, tail⟩ := h
        intro p hl hh pr
        by_cases he : p = a+j+1
        · subst p
          exact ⟨z, row⟩
        exact ih zs tail p hl (by omega) pr
    · rename_i hbad
      intro p hl hh pr
      have he : p ≠ a+j+1 := by
        rintro rfl
        exact hbad (clear_of_prime pr (by omega))
      exact ih xs h p hl (by omega) pr

set_option maxHeartbeats 2000000 in
private theorem block4746 : Covered 4746 4970 := by
  apply checked 4746 224 [
    0x2613de043a3c1896f929307, 0x3712e25639ac3c76a9e10b1, 0x3f123a0c317ccc6489192af, 0x300b2a8024bccc6968c91c3,
    0xb179e0a379c588b78511f5, 0x2807e288353c6c84e85927d, 0xd1e1a103d6c6891b9392cd, 0x4311de822a041c5e59f0c31,
    0x210e8a76220c10567990dff, 0xe1106742b64e46c0979319, 0xd130a7e26249059f8e8d87, 0x1505065025c43c70b9a0f6b,
    0x2714fe3032247c67b851093, 0x390f3a5c226c28690860ffd, 0x270fee543adcbc7e88492c1, 0x5060a640cf4b03ab9e0b29,
    0x4017122431040870e92112d, 0x3b19c63a368cc074a838f59, 0x1919727c33942c6f98a12b5, 0x430f9a16266c64663a090c1,
    0xd07fa48110cc45339a0d1f, 0x2d1b167c36f48c6fe9d0e3b, 0x1b19720e36f4b07aca21085, 0x1019d65a368c187868c101f,
    0x131b9a5240ac8c83d941223, 0x44066e5027646458d8291d1] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block4970 : Covered 4970 5194 := by
  apply checked 4970 224 [
    0x2e0c3e88343cf47d9a11073, 0x3c0d466626b4d08f78a1345, 0x35207268494d1c966a1137b, 0x3a15da8c3b44c48528291c3,
    0x1a17866436349c8348212df, 0x713b27a2a04507f78911ef, 0x3004763a1b64d037e8d8b3f, 0x4117a182764c8947981357,
    0x350d5a461c24606bc9e8dd5, 0x3111ba262a641865d8d0d2d, 0x160f3a8c340c186eaa08ef9, 0x3520421e475c809a28f135d,
    0x271baa0e3a54e8783849127, 0x331f6a4a43cd108c18191a1, 0x111a4246392cb4878991115, 0x380aa268165504620900c95,
    0x44135a702fd4908c1a0932d, 0x2a07963e11a4f42cf9706df, 0x340fb6282af4685e7939025, 0x816a27a3a54e48d39d91ab,
    0x22001a58028c704c78f8b9b, 0x1a19f68437947c7bf9a11e7, 0x61f7612475c6c9ab9b137b, 0x10135a82271c345319e0dc7,
    0x230b323c20a5106de8e9229, 0x101786423485046de8a11a1] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block5194 : Covered 5194 5418 := by
  apply checked 5194 224 [
    0x471052103394487ac9a90f3, 0x1218ee8a428c749e1a313f3, 0x470b32921b143084989927d, 0x100eaa36227c5054c820bdd,
    0x1e1e1a9240845c848a190fd, 0x121f4e64494ce09f9a19505, 0x2a179e7832e50c90f9094b1, 0x42197628340cb87f79393c3,
    0x391652463604887d08494a1, 0x4415828e395c3c83d8610a3, 0x2b0a36321fac1c65d8f1079, 0x4117ea1e3224a46969a1163,
    0x824e6264c34589dd9a13ed, 0xf1a1e6e4c64f89c89a946f, 0x2f0b9e1e2624d451c821357, 0x3e0be68a23d42469e93118d,
    0x120b925c32e4506c58f8ed5, 0x3b10a6083885047dda193d5, 0x470be62620a4f85678e0ddb, 0x4008c606122cbc33f8808dd,
    0x3b15824a2bb4e87d097909d, 0x220de2241c7ca041087141b, 0x2e185e503884087a1849115, 0x25176e28363424704958e8f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block5418 : Covered 5418 5642 := by
  apply checked 5418 224 [
    0x2210e6849c4b093c8f9337, 0xf03223a082c1c2b2930dfd, 0x3319c63a3794d09a79493bb, 0x1c07a27e2f3c78725a21499,
    0x29157a5c40942889ca2135d, 0x3220721045641895fa41307, 0x220a28e475c5890e86930d, 0x4810be1e25dcc465aa2910b,
    0x3813fa18320d1871a9d8ed1, 0x81e621a50ccd8a3a8d1541, 0xf0be65c26141061285900f, 0x320aae9216042c6f39094b7,
    0xd1a06403754c487ea4932d, 0x3715ca922ee46c5fd929159, 0x1e19767e344c7475c909229, 0x1d13ee38421ce48498294a1,
    0x3c114a062614d88609390c9, 0x2f16a2203884b87f48e1307, 0xd1e62723ff504801999387, 0x716ae82347cfc6aa979381,
    0x1310464e2d74b4671921025, 0x461d72723bbc147a796939d, 0x1419663e36ac4c6f28213ed, 0xf1cb2824d748c9fc9d9499,
    0x491462602a2c387a186142f, 0x1e18824034ac0c9689c9367] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block5642 : Covered 5642 5866 := by
  apply checked 5642 224 [
    0x1114ea8a46043c95c95963d, 0x3d1a3e8e3b545c7868d9163, 0x3412e290284cbc6d1a190bb, 0x4111963a2414c048e8d0ef9,
    0x201e2e763d1c4c8589c1181, 0x45168e583adcbca85959693, 0x111a261634acac6de8a939d, 0x351b8e0c3a1cf878b840f47,
    0xb0902381fdc1c6f39c91ef, 0xd09aa6e27f4986f3a39393, 0x4524a66a50bc14ae085166f, 0x1e138e803c1c7485d9e1369,
    0xb225a7448c5289b697148d, 0x2721e6684da4bca358f1619, 0x61cb25c407cf481c911163, 0x4014de302f8420896a511fb,
    0x3c1fa28046ad0490f971279, 0x221b1a903b54f8914999279, 0x381a7a5237cc7c7109412cd, 0xc1e0e4c4604a49a28e952b,
    0x4085a801334f4567a212d1, 0x520064040e4f48939794bd, 0x826320c566c80b03941619, 0x1925827250bc8ca38a51505,
    0x2f1ed68448dc5c9aba095bb, 0x1406be261a748c717968fad, 0x13210e04424c409479213c3, 0x131ba6583b44248739f925f,
    0x2a1b0e8a3d9d00834a211ab, 0x171e860c4714a4983859583] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block5866 : Covered 5866 6090 := by
  apply checked 5866 224 [
    0x223ae9c4c1c549a792969f, 0x1f1c1220479cc8968a214a1, 0x3e22b2684b7c889a29b16bd, 0x1222165a52f40ca88921609,
    0x2e224e344f5424a37a416db, 0x1c21ce984cb484a109d966f, 0x3f1b6e823964a4882929147, 0x462006604c1c589868896d9,
    0x181efe224905049c58e9565, 0x2b1ad25237fd2493e9c941b, 0x2118221240e4f4b078d96a9, 0x39213a0e488c38b098e170f,
    0x609167412a4e07e89c92c1, 0x1a25a2404b7c10ae69a1625, 0x4516ba483634c49ae8394d5, 0x81daa643ca4e498c9394cb,
    0x4b17c2323975308579013ff, 0x28238a224d3c84a65a216d3, 0x3147a303e8c088a39a9367, 0x191a069440e4f4ada8716db,
    0x371312662ca4106758b92c1, 0x3c0c5e6c340d087f49f9273, 0x3a21ce1845646c97e9a93f9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block6090 : Covered 6090 6314 := by
  apply checked 6090 224 [
    0x2c23ae1852dc64b84921837, 0x47000a8404dcc41e59e892b, 0x3f1cea944095089c38f958f, 0x2920428a40f4f8ae08697d5,
    0x4e15da8e42bccca468a17b9, 0xa21ce1e547c90bf49e1849, 0xa22c67451bd10abf8f17b3, 0x4b162a9a31848c678859369,
    0x1f129e202a64447dd8391f5, 0x40269e684e4c88a9ba2179b, 0x421e8e7041a5289149b96f9, 0x4d117a6226b480a92921835,
    0x2246e464d1414aafa61607, 0x181cba7246ad1c957819591, 0x450e26842924f49159a936d, 0x411fd28a49e4c0a0d841591,
    0x81a7a3234fc3c7a3a3939f, 0xa1e626e475c5c906869567, 0x3d1ff69045a42ca8b989633, 0x2310a2823724548e18f13ff,
    0x3321820a451ce8bea9d97e1, 0x4118228a4e4c68ac1a1166f, 0xe0dee3621a4a07b38c157f, 0x361f467842ec088f7819541,
    0x1d22de624605389e1a614d5, 0x17188256368cb47ca8296e1, 0xc19723c48dcd09c5a6970f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block6314 : Covered 6314 6538 := by
  apply checked 6314 224 [
    0x4c27b23c52dc10bf484191b, 0x4c0b5a0e18f4708f3919297, 0x442b222e5e54a4beaa81885, 0x151dda044bf514a4f83189d,
    0x470b566c1b4c4856ca00b1b, 0x6204a66547c60c598398c1, 0x1d0f1a4032e4c874d8e1229, 0x4e196634361c7496f8a161b,
    0x481bb610469d34b37961733, 0xc1cea264f7d34b098c166d, 0x1021627048c4b4abfa39693, 0x22243a8c4d3cf4a5e8b18b3,
    0x4319067841ec28a179e98df, 0x18285e6e538d14c1d8f9867, 0x200aee741f24c081f9f907b, 0x2606b62221050c689891517,
    0xd2056784c348cb848898c1, 0x1d1fa214526500c429e18b3, 0x4220d20a475c809668594e3, 0x3125724250ed14ae099983b,
    0x2c085a4419951c675968e1d, 0x6224e324d2504b1298966d, 0x1d14c6142e64887aca09813] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block6538 : Covered 6538 6762 := by
  apply checked 6538 224 [
    0x4516367e32e4287ca9191fb, 0xb27266854ad24c6b8d9945, 0x4c29c65a5494e0afb869669, 0x4f210e54550c5cb369b17e1,
    0x481f6a1c483474a5897157d, 0x4906e620140c645679a9025, 0x1123de1c4c64509c884969f, 0xf261a84563cc8aeb921945,
    0x2c17ba40376cb874782187f, 0xe03768a07ad20492840a31, 0x60fee222414f86d18c0f29, 0x200f9a3c298544555878f7f,
    0x4320d282449c7091b8b151f, 0x51293e7e5ded3cc249798fd, 0x2423025c487d14b3aa216d9, 0x1a273e6651ac24bcf9f97b3,
    0xb18be96506d0cb1e8a9697, 0x1e113e0c253cf0abe919597, 0x4517c21c3a3cb8a26a39763, 0x2268a9e586494b12879835,
    0x20265a64591420c3ba698fd, 0x3c1d86103e8cc092099143b, 0x316ca6e362c5c849a59115, 0x47222a0e470c789b6a517e9,
    0x4f13fa0e4b3510996a81763, 0x1d1bfa684f7cf4ab3a217d5] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block6762 : Covered 6762 6986 := by
  apply checked 6762 224 [
    0x1c255e664fb4e8c3f8b9b05, 0x228e26a5b0c78bea9099c7, 0x1626d22a586ce8bd29e9aa7, 0x41e9e4843f5249478297f3,
    0x12261a664cdc34a9ea19565, 0x4b19f6463874c8b34a79ab1, 0x2628de7c5a5c2ccc99599cf, 0x361ad2943b554cb76a79a2d,
    0x3f22c64449f508966991849, 0x351b9a38400d348c18c92bf, 0x1f244620566c80cd18f19b1, 0x151e8e2052f468b57a79999,
    0x511b8e7a3f4c6c839999885, 0x312a868e5b94a0b7b9d99a9, 0x1b1d72144c3498a65891a6b, 0x490f6a7e47ed2cbca91189b,
    0x511a3e22379cec7868711e7, 0x82dee6c604d18c60a21a4d, 0x715ca062f750c6f99e964f, 0x1d19e20c442cd8a508a1613,
    0x2222be8245bd30bd98e9a21, 0x4c248e70586c3cb22a696ed, 0x281efe324564fc97e9a17cb, 0x7207e224685149ab941997,
    0x282abe8455ad30b729a99ab, 0x2406564a2615486818d9459, 0x1919ee7433ec78713a697f5, 0xa2692204e0500b5791170f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block6986 : Covered 6986 7210 := by
  apply checked 6986 224 [
    0xe11869c456548b7b9319fd, 0x4d27860a50ecf8c3ba01bd1, 0x2f1cfa7e547c24c218698eb, 0xe20e6964605509f69e1999,
    0x2f1e62083eed4c8c0a31609, 0x1d165262316c309689997f3, 0x43270204538d30be58198c1, 0x3e243a1a584cfccc9a61a6b,
    0x80d0a5a1de4249f5911b37, 0x461c761e432458a4c9a1709, 0x211462864094fc8d2a319ab, 0x3f2c9e3c5ffc5cc639e9b59,
    0x3e2e4ea667b4e0d02a39b23, 0x3a306e2664cd24ca4a3195b, 0x2324be825284f8b1c93188f, 0x2c2306845c3c0cc38a69a7b,
    0x311da2483d6cbc9ea9b1613, 0xd1dda664d1478afb859b31, 0x1531b262673cf0d67a59b05, 0x41198e52451cb89d79b1723,
    0x1716521e2cb43872e9793df, 0x142776125bb490bcf8399a3] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block7210 : Covered 7210 7434 := by
  apply checked 7210 224 [
    0x61ea67e656d28db5891b83, 0x562c26a05b6528d26831c2b, 0x232e825a66050cce79f9b31, 0x4126861a4dec14a65a31c8b,
    0x22b2e305af4f8d7da59b9d, 0x83326646bec14dc8911bbf, 0x81f66185bb534c38991aff, 0x3a2e4e6e5ddcf8bbda197b3,
    0x1b0c927226a484a268e9ad5, 0x431ba64c487cb8a589e9ba7, 0x2e2c72725b64d0d67a89b37, 0xc2b366668bcb4d438c1acf,
    0x44273e6e50bcbcc1a821ab9, 0x3c336aa668445cd119c9b25, 0x331ece2a3eb4d4bdc9b1a6b, 0x3a26ba264facc8adaa09867,
    0x3c20e6764275148ebaa946f, 0x3e2dc2165d746cd119c1c27, 0x110e122a214ccc6aa839271, 0x3f24f2a44c1d209ef9d17f3,
    0x3a19729a36dc789c0a49ba7, 0x402f7ea4637cd8d1aa21ac9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block7434 : Covered 7434 7658 := by
  apply checked 7434 224 [
    0x24270e0459a4b4ba08d1aa7, 0x292c1e2c5b0cd0c59969a11, 0x526326c55ac44d028c9d69, 0x82f721e66ad40d118c9c4b,
    0x1326da785e548cd1f9b1d7b, 0x20256a9250ed04a65991a87, 0x33214a32451520b19919c2d, 0x201b0a24400d549298a1591,
    0x22210e3e429434ccb8f1c13, 0x22c664a6134dcd44a69c09, 0x2a1e8e3441a520b54949bd7, 0x1a23ea505594e4d0b831cb7,
    0x1118ee823d1cc07d99f9ab9, 0x402cda5466a4c4d56971cf9, 0x532abe6e5b4c50bae839ce1, 0x2010be942294d855ea113d9,
    0x451f6a04585500b70ab1b25, 0x4425be04583c70c6f949c2b, 0x5415e61c30949c923a81ab1, 0x3a328a0c652450cbc909a51,
    0x4f204a564d240cd089a1af3, 0x2722d26a4fad00aa188957d, 0x20123a5436dc1495c91134f, 0x1419e29034050ca0d979b83,
    0x3312b28439d430a73a01b55, 0x192b2e12621448e048f1cc9, 0x243406226c14b4d91a81c81, 0x17311e086d3cd0db29b9cb7,
    0x3a1556aa4275589869117cb] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block7658 : Covered 7658 7882 := by
  apply checked 7658 224 [
    0x3a332e866c8c90d98ac1c45, 0x49355a2074d450ee29b1df5, 0x2f0fa6623e9cdc812921357, 0x31251e3a685c30d569b9ba7,
    0x4a2abea25d8cc8c2aaa1a7b, 0x4396e1675741cf008c9e17, 0x1623429a582518bf48c9da7, 0x472f369267f544d16ab9df5,
    0x1e251ea25d7540cfea41b2f, 0x43193a5441ecf090f94930d, 0x31222aa845bd38b198d969f, 0x1c27aa1a58f424b999c9999,
    0x222fc2106fbd0ceba9d1d89, 0x532a227459b41cc5ca81979, 0x3926ae40583cb4c6c891ac9, 0x2c1ff68a4b444898c889c33,
    0x2a11d29e32e52c8f39b138b, 0x4d19ee4451ac9cae6829a87, 0x2835e60e6c143cde8a79c2d, 0x4a2acea45954f8c4d9d9981,
    0x2d210e5262cd24d35a91cb5, 0x2c1e8e184a3cbcd28819ab1, 0x4d2b9a8a645500d1f841d89, 0xf1772a83fbca49ce9294e3,
    0x332a7aa05954f0b879918d1] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block7882 : Covered 7882 8106 := by
  apply checked 7882 224 [
    0x162cda5e5ee498cc99419b1, 0x47264e5e52354cb0a8296c3, 0x471fde045eccbce518a1ee3, 0x320c0ea63f64108e29d18fd,
    0x1f2a921e566cf4bbb861bd7, 0x442c8a2a6134f8d71951db7, 0xb1e2e9265e468e8d9a1ee3, 0x5621221a4eed60c6ba19e4d,
    0x1333267c676c64cf69d9dc5, 0x3c15b2463044489cfac13bb, 0x3c1db6ac466d20d6a819bd1, 0x4e2f968065e474cd5921d23,
    0x3730e24a688c20d6a9f9bd1, 0xa2d6a76664c2ccda991ec5, 0x531cd684407ca083da692d1, 0x1129428a5bac58ccc861df9,
    0xa10be9e232c98ada811741, 0xf2342504db530a8ba81c19, 0x58300e80665c90e40911ec7, 0x4232a26c6664b4e19869da7,
    0x3524f28c4d15249ff8a1b91, 0x20273e345bdc58e40a39d5d, 0x232216724e2d1c9dda61877] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block8106 : Covered 8106 8330 := by
  apply checked 8106 224 [
    0x2d2d2e04619c30d718d1ca3, 0x2531d67a65240ce70a11d87, 0x202c324260d47cdc8861ee3, 0x231cae86457cec8c0ab978d,
    0x4c3c56387a255cff394a01b, 0x5938321a748500ee2aaa01d, 0x3d228eaa4c34b499b8c1ea1, 0x401d86a454f4a8b2aa31a23,
    0x541c3a2e42ecc8acba61979, 0x2c2da66c6b8c54f71849fe1, 0x432da6925efcccd35919d63, 0x2624523649cd10d10861f0f,
    0x4c355aaa6b54acdf7871fff, 0x82932925b8548d6b899fb5, 0x38224e4848748c9c0a9148d, 0x1c2eee2a5f8468cc0ab9a21,
    0x20310a5863940ce40a11ce1, 0x382b1eae702540eb8999dc5, 0x4d2f666a668d14d55a71bd1, 0x24138e7a2d5d14915a19f49,
    0x1925fa444e4414e09919fd3, 0x47225a7c5b6408bf4881bc5, 0x2131ae7474e518fa4a99f4b, 0x2d02c21c05d418b04919ae3,
    0x5927269e66d478eeba09e2f, 0x3a1ed60e52c4f8cd89b9ebb] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block8330 : Covered 8330 8554 := by
  apply checked 8330 224 [
    0x5530aa3a635c64c7ea11979, 0x492b6aa4615444c59981e4d, 0xf0f6a52318534b698b9f85, 0x635aa6a7694cd00883a0a1,
    0x332abe8e5bdc80c98989e07, 0x282a868e73e474fa89d20c5, 0x17307658664c78ebd829fe1, 0x1217126839643c8f7829d1b,
    0x5320562a488c3c9d786188f, 0x4621e68663ad54d91a11f01, 0x433a123277e4f0f15ad1fbb, 0xb30fea66ab440f80909fff,
    0x281e1662432470c53a49d69, 0xd38124674e55cf0ba19ee3, 0x402e123a664d64eb19d1f0f, 0x333b2a6879244cf6e881f1b,
    0x1c3dee3e818cf9055aca0b1, 0x272d8682748c2ce9aa21e2b, 0x17231a52538c08c428d1ad7, 0xf2afa7a62e558ca29a9c13,
    0x5706be401444f072ca910c9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block8554 : Covered 8554 8778 := by
  apply checked 8554 224 [
    0x492c0e0466ac20eb48b9e89, 0x351be67047d4dcd53891b55, 0x3f2876745b0ce4cd48b1c4f, 0x480a5e7c257cc0a199999cf,
    0x2732b604666518eb8821fff, 0x1240363083ecb109aa421fb, 0x1e10ba6a3874a07ac8a1b55, 0x3733b68c781c690ca85a1c1,
    0xf37066870f480e2a8f2063, 0x3b3a427a74e4ccf098c9f51, 0x1c391666742524f63aa215b, 0x30f169a5af4f8cd5851ee3,
    0x362c8a2667b514d53a21e71, 0x4633021c6dfc28ebe8a9f0d, 0x28291a8467f4e8e16a81e89, 0x552c7a8e613564e40a51feb,
    0x1114925233ed686ea8a1253, 0x1b396a06780410fd2862185, 0x2f2c9e30621498eeda81e2f, 0x55345a4e6ab47ce8d929d4b,
    0x3127e6325e6d6cc75a720fb, 0xc24e620538d70ae6951da5, 0x5027e64e52dcb0aa09f9669, 0x58291a2c6a4cb4d9d93a113,
    0xa34f68c6a2544d9d959e3d, 0x60d0694287d38857969f39, 0x363b4e127a3c89055a22141] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block8778 : Covered 8778 9002 := by
  apply checked 8778 224 [
    0x3d418a2686cc150e0a722bd, 0x101cd68e4f5448db99c22e5, 0x1019763263948ccc99d2303, 0x5338e6b0789444fc2aaa2e5,
    0x3229425066ad60d119d9b6b, 0x5d2722b4634470d0ba49e17, 0x3233625475c4fd03ea2a0c3, 0x253292a46bed60fc286a173,
    0x33e02a67e74190f48622a3, 0x5526f64a5b0c2cbcf8f1b9d, 0x470f9aa22a7d2c815999cb7, 0x533a6a3a7fcc61125922287,
    0x43300e9870f4b0e5b991fd3, 0x42302632634568e79aba0ab, 0x313b2a8e8284590d79ca27f, 0x5033520467b498debad1e17,
    0x52c327e601d34c09a41a7d, 0x24275e76563cd4c2a919da5, 0x1f097a36263d08bbd9c9945, 0x2b3526067a853d00883a1c1,
    0x22150a74376c7cc42a31b91, 0x202dc23a6f44cce459c9cf3, 0x6207a26424cac9c3971c19, 0x172ace905f54b0c338e988f,
    0x111b0e9a41e4c8b879f9a4d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block9002 : Covered 9002 9226 := by
  apply checked 9002 224 [
    0x112d5e9e668c1cdf795a285, 0x5b39c2707aec84f86a59f91, 0x5a391a4278f5710268fa0c5, 0x837068c784cc0fdaaba1b5,
    0x4b264ea259b534c2a979a7b, 0xa38aa707e640cff08a21fb, 0xa2d269c631c94f5683a02d, 0x235ae1a7694f502f9b20ed,
    0x4039e624742510ebd8ca14f, 0x5a30fa206bccecfb3a6222b, 0x402faa2c82ac250bea9a333, 0x13303a246944a507d902263,
    0xc2c1268591470b7b85a197, 0x1133b6ba722d2d0e091a273, 0x1f28420c729524ea5a82185, 0x3c37067a7a3c0cfc88ba1b3,
    0x5514ce0e456510b728a2327, 0x5a27dabe681570e64952047, 0x1a1b168c40f494fdaa69fd3, 0x492a7ab86d5480de2aa1d95,
    0x5e393248767c3d0cba8a231, 0x31f5a1841a46cafba91b25, 0x221daa48479d309cfab9b23, 0xf3992ba738464f09a49ec1,
    0x3226321c4e4524b5ea01acf] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block9226 : Covered 9226 9450 := by
  apply checked 9226 224 [
    0x523442987e44a109aaa21b3, 0x28388aba83ed4115ba9a479, 0x4a3ffe4c8224c91b5a623c5, 0x4537de28793544fcb9d9fb5,
    0x3039169275743cfdd892353, 0x2039463e7a85310a7b023e3, 0x5c2356bc8614591489ca38f, 0x383ac6868d64c91df9ca3c5,
    0x3414270857d4913f84a441, 0x3104ea23d3ca4bd9a69ad7, 0x472b8a4474fd6505099a159, 0xb21e24058cc7cea0a39f75,
    0x2122beb652357cae0981b2f, 0x333ad28277d448f268521f1, 0x1525660a51bc30b87959bbf, 0xa13b25a40fcb0a509d1c4f,
    0x1035c6186e44811049a2239, 0x113a720c754cecf878f2135, 0x26207e104b0520a71989fe7, 0x726860863d414d11949b83,
    0x4133faac69ecf4fce89a38f, 0x5f36aaaa7a844cf5d98a0e3, 0x24339e1e88956d17ba523ad, 0x322006a449e420b048820a1,
    0x342182464e44b8d43989d23, 0x4289a3e5854e8d289c222b, 0x213aa66075f514fd294205f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block9450 : Covered 9450 9674 := by
  apply checked 9450 224 [
    0x3c338eaa7295490238aa20f, 0x1442267c893d4913a9aa351, 0x242b8a6882e43d23fa5a59f, 0x243326b873cc58fbd9ba1a1,
    0x2528e27e7a8480f7b8b9f49, 0x563442306ac438fd284a345, 0x372a22c278f5150769fa4c5, 0x1231d62a7114ccebd9fa485,
    0x16436a088ca5751d3a6240b, 0x5437ee9479b4351818d24d7, 0x38342e4272045d014a6a3b1, 0x43c9a9e8315510f28fa2ed,
    0x5632a2b2656d48e52849d71, 0x152e46686d04190089ca353, 0x55179e12547cd0e84af1da5, 0x5b366e9e754d2cfcc8b2051,
    0x1844ea448c0c9d20ca724d9, 0x5a39924281a42907f99a195, 0x4e21763649f450d01ab1e2f, 0x5826861851353cc47a51aff,
    0x4f2cde1e71141d09a92a363, 0x5e2f2a487234a0eb4a31f7b, 0x4027e64275d418fe988a287] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block9674 : Covered 9674 9898 := by
  apply checked 9674 224 [
    0x11180e8262cd74c7eb19999, 0x8364a1672dd34e79999cf9, 0x102bae9e660448d26a6229d, 0x473fe642822425197b1a5d9,
    0x239c2a8818c1120c91a527, 0x1d2e4e8a694418d5caf2197, 0x5331bec66524c8eebaca0b9, 0x292d3e6a666554d7f92a32f,
    0x3a201e9c5e7c0d11087a327, 0x60268a1e532cd0c4da31d53, 0x73e9264877479139aca485, 0xb25faba595520b378a1fe1,
    0x583f3a6485f45d0fdaaa303, 0x52313a0e6a1cb8e51ae23d5, 0x2a234eac559d60e9c851e2f, 0x1a2aca3e575c20ba0afa4fb,
    0x364066988f8ca920c8c24a1, 0x4a426a4c853d7113faca605, 0xc33469a711538e9a9b9f0d, 0x4c2ef6306d1d28fc2aa220f,
    0x1830fa226a4cc11519d2329, 0x10364a068704c126284a581, 0x4935c6bc7e94610a492a1c7, 0x1041fe088e0cad27a942519,
    0x193262a87bbcb50f8ad24df, 0x45385a4275c44cf4aa02303, 0xa41c6928504b51d886247d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block9898 : Covered 9898 10122 := by
  apply checked 9898 224 [
    0x532e82c88e558926295a5cf, 0x94436428c9ced2838aa67b, 0x513c0e867e44f5071aba3b1, 0x283d422a7b049d1c1ada519,
    0x1631ae9c7c6c70f9c9da669, 0x433b4a5c82c515233a42531, 0x4736763c754cc4f44932653, 0x212c0e0c6d3c9114f9ea46b,
    0x2d2fe6086c14f8d92a2a6dd, 0x21438e3488ac2117686254f, 0xf46664c9634b5361a626cb, 0x452c7a8069f560e46811d53,
    0x92c665278bd4926ea6a5bd, 0x41336a6e68fd28f388d220f, 0x162dda9c626ca91018da3ad, 0x2635c63a6dcd011a985a3f9,
    0x1c349aa4844c6d31f96a69f, 0x43f0a8a82e41d2358b24a1, 0x432c9e0e5efd38c60a625f9, 0x4f28de905e6c74e90aba5b1,
    0x3a38e6be7a542503e95a501, 0x4b3ac62e871d6d13387a681] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block10122 : Covered 10122 10346 := by
  apply checked 10122 224 [
    0x354282968d4c292c986a735, 0x613d5a4697e42d305ab260f, 0x4c07168c3eb4f07dd96977b, 0x2d3bf26080b4a914eb1274d,
    0x4341624085658d11896a7b3, 0x62a866a6cc4a0f65ad2669, 0x472c124e685cd4e15a724b5, 0x11345a6a78ac591ea99a6ad,
    0x3f38965e752c3ced3811e25, 0x3643ae5e8b857d28982259f, 0x252dd68a723570e4c962627, 0x283c023888e4fd1fca5a75f,
    0x2e43ea668e9c7d26ea12717, 0x3d3f4a9a81dce91a98ba3e3, 0x652b821671cd4cf80a49f75, 0x452eba66666534da3a4a3c5,
    0x222ec6a46d0568ed2a426d5, 0x56332e3e69ec3126bac24dd, 0x5c3eeaa88d8c393cea627b3, 0x4a365e3c7804c9220a5a635,
    0x5334d6346fbc1ce9a91a755, 0x2e18be226cdd14dc8b127a7, 0x3234a7280a52514894a49b, 0x2531be4e722c491f1a8a77f,
    0x10482e36931481361a8a755, 0x4a21e6c847ec48a358b9591, 0x45234e9c69a420decafa527, 0x3b2db6c06ab4f51a88ca49b] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block10346 : Covered 10346 10570 := by
  apply checked 10346 224 [
    0x5b340a84775cc0efc951f91, 0x111f6642732568f6ea3258d, 0x22390226776d8cfce971fe7, 0x1147ba4890155134182268f,
    0x2930aac46364950faa4a7ef, 0x2d21628a681418d1a9e2597, 0x1b3a82508564312f0afa76d, 0x251c5ea27894d127d83a821,
    0x3e3b6e9e8774f10faada597, 0x73562ac77d4450f8a6a8c1, 0x612dd65080cd910779ca3dd, 0x652182a654ac18ac7a71e95,
    0x4c44961a893d1119a8fa669, 0x30340a386d9508fce822635, 0x3d24beba550d7cc3389a7b9, 0x43355a9e6d554905584a333,
    0x2330263063941905c9a2263, 0x1935c6c26e9d1cea587a69b, 0x634a4e5094f4112fc892861, 0x143e1a727c6ca8ff3a120fb] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block10570 : Covered 10570 10794 := by
  apply checked 10570 224 [
    0x2f345a2e8ec57931391a665, 0x3539929a89cc453619027ef, 0x2a46a6b494f5953f79028f7, 0x62332e9866d474de28829d7,
    0x1231fa707b8d090e0942867, 0x512d868c77e4e90be8da527, 0x2c34421c6935612fb85a8df, 0x2c3bc29679c598f7e8ba6f5,
    0x3041fea286bc0d2989a283f, 0x55285e26545c3cca4a4a831, 0x193e020e818c393b5a329ab, 0x4f43667e87a475139a8a921,
    0x2e1ad2b637f48cc47b218fd, 0x483832b87bf4551a9a3a737, 0x2342be069404a931aa5275f, 0x662f2a10750451226b1a735,
    0x2b2dda66871d71185b3279d, 0xc45ca2e8c0c691d893a6ef, 0x18157a0a4fb488ca8aa99a3, 0x62314e3e62b4dcd019f2543,
    0x35340aa26dfc94f12a1a4f5, 0x23e1e7c7d9c6118182a7c1, 0x1230ce5a9ab50d46a88a8f7, 0x553e96128efcc127b91a75f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block10794 : Covered 10794 11018 := by
  apply checked 10794 224 [
    0x622c1e587f9d2921e93a9a7, 0x4a345eae72d574ee287a99b, 0x3640ca0e8c250534fa2aacd, 0x2019e2cc758d54f278522bd,
    0x4c435e5892eca526f8ba807, 0x3914728c2a2c7cd5c87a29f, 0x4c2c1e32593c34daa88a597, 0x613bb64e83b4d915bb2247f,
    0x1a34f6187a3c51176a7a89f, 0x7342e3074e47122081a5e1, 0x112c36085fd4acd4483224f, 0x44522c091e5392f099a6b3,
    0x23fce4c8bdd11235b327d1, 0xe3b6e768b852d23eb02597, 0x201af24e3e84f083c911c3d, 0x5a2fc232684544f0099a1b3,
    0x63aea207d44713659c2983, 0x51377e6872958d265b426f5, 0x203266268194b120bb3a47f, 0x5a37ae1e72653d15b95a467,
    0x171f5a184c648931f892965, 0x5c38266c76cd38fda872383] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block11018 : Covered 11018 11242 := by
  apply checked 11018 224 [
    0x3e43ba5a8c24e12a788aa89, 0x5224e22a4b7cc0e8d842861, 0x3d40524c8a7d15377a9a96f, 0x2b4462728ec5952cfb0a983,
    0x2c2e4e146dfcbd0898823f9, 0x39264e7850ec58c4e8829c3, 0x1f355a12857ca51a9902467, 0x1d3fa680811c6d07194aa5f,
    0x3b2ffe827ed4e513988a4c5, 0x503c2eac8144390f89c2573, 0x84282288b6d0d20baca4af, 0x43bb66c82848d13aaca38f,
    0x2f2a2294575cc8b7ca6247d, 0x50340a6e81f4750629aa717, 0x4d4b625e989c753d39d2a65, 0x273c92668d8ce926fb0aa8b,
    0x514ea6c89e9d3d53989aae3, 0x120eae8a35554c7b3969433, 0x58499a969ab50d4df8aa9ed, 0x5237069872d409032afa8d5,
    0x47378a1677d551197a524cb, 0x362e1e1660d4ed0da89a9c3] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block11242 : Covered 11242 11466 := by
  apply checked 11242 224 [
    0x1f338e3876dd613619c28f7, 0x5d50068ca04d8d42887ab4f, 0x423a121a853d212de9bab99, 0x2d1e52064f5424b048c2543,
    0x4d18ee9050854cb759c2a5f, 0x203e023881442533dae28df, 0x2520e67a4e2d08d568ea2ed, 0x3b4436748b6d611fc8d2a6d,
    0x163e3604853cd10be872c2f, 0x426ce925915a90ad8928ed, 0x343d2a5c7d2548ff999a581, 0x1723ce544e2d70d01961aad,
    0x5e426a6088e57527a8dab31, 0x383abaa478bd7913f95a773, 0x3835aeb6818cb51d3b0a98f, 0x5a45c258a0f4e143086aa4f,
    0x22438224926ccd3bfb32af1, 0x374616488fbd0d3e294ab3f, 0x3a2ace1271158d30a912683, 0x28453a1e8fe4192f0a4a627,
    0x4d364a5c75f40907db4a79d, 0x5d32928076558d0af8d2479, 0x5226ae445c8d38c21981e71] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block11466 : Covered 11466 11690 := by
  apply checked 11466 224 [
    0x6b404e848144fd03bb2a597, 0x2a404e0488e51d26b9aabfd, 0x204b1a7e9784293d7a02b99, 0x35342240953d453e0b02c9f,
    0x6343ea1e8fcc752358daa83, 0x273a4296944c1938bab285b, 0x54fdec4a9b4115458b2d49, 0x3950c244a19c4949f8429c3,
    0x6145b6bc92845136aac2a55, 0x216a26643cd5cc9990ac39, 0x133fa68e892cad5de992ce3, 0x54500660a304394d5a6aac5,
    0x3a3d8e907d259146a9e2b3f, 0x2049f6129735212f087aa6d, 0x3e453aa290f4c5365af2bbd, 0x5b252e305f2c21133a5a79b,
    0x294f8242a995515758baba3, 0x2d1492904afc74e09872135, 0x22314e9874d47913a822a13, 0x4b2b823a75c4a907daa29e3,
    0xc3c5e6e87ecd91108bab33, 0x303cdace8284153b581a7d1] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block11690 : Covered 11690 11914 := by
  apply checked 11690 224 [
    0x2738668c76242d39bb42795, 0x273b4e8887d55d31f8ca983, 0x245b6baa0c4ad509af2ab9, 0x4547e636a414bd4dfaf2d43,
    0x233e360e8fcd19545a42d9d, 0x62474e8ea16cb55b7ad2d9d, 0x623bc28a7d45a8fcca121f1, 0x373dfa109ee54959fa02e1f,
    0x2643eab08adda946d8ca8f7, 0x4d507a06a445514ea84ada1, 0x304b7a269e9c65418a42a6d, 0x443f4a28950d894289ea93f,
    0x5245c23c9b2cd156eac2ccb, 0x5549ae6a95cc4d53282ac41, 0x183c9a4094c465302982a1d, 0x193f0ace8d4c691df8626ad,
    0x1b2f368a66d574d71a7a1b5, 0x61432ea48e9c216a4882dd3, 0x3d391a2a852475104882851, 0x103b1288902d753d7a5aa65,
    0x2143424a8e0c9d2cfa72bbd, 0x632d261091e479589adabeb, 0x273f3a409acc71424a72a2f, 0x4551bebca68459532aaaa8b] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block11914 : Covered 11914 12138 := by
  apply checked 11914 224 [
    0x524a4ec6a9ad2d5a78bae5b, 0x333b4ed07b74d5235af2af1, 0x3833fa5a6a24c526bb627c1, 0x1913fab64c640ca82a0283d,
    0x84b56b2b32c156b09baf41, 0x354029aa874d556ea02d07, 0x5734f6827805354ba8c2d1d, 0xa4112c2ad3ced5cb9eac81,
    0x4a53aa9caf9c796409eaecd, 0x1146529299654d70fa92e93, 0x563b0e4e7dec7934f91a6ef, 0x183c92d291e4913ca90a7b9,
    0x4441da3490a4f5265a7ae85, 0x72df2b06f14a126caa24f7, 0x6a3d5a687fcc650ee9cac81, 0x4405ac48a759d341a8aea3,
    0x62c2a56a1747544b85a8f7, 0x6436e62e7bbd95032a2acff, 0x1644ea649a0c214cda42b31, 0x3548ce7aaa74bd59f832d65,
    0x2354d61cae358168f8e2ddf, 0x2b48be109a7db13d7862b13, 0x5b4b62769dcc9541fa9ab7b, 0x54405a72898cad39a92a79d,
    0x2a2462c2581d30d3e90a717] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block12138 : Covered 12138 12362 := by
  apply checked 12138 224 [
    0x452dcaaa9d551142d97acef, 0xc5bbe1ebadc2d7e8943001, 0x2939c2688efc9d265ab2947, 0x41e16065594493af88abf9,
    0x271c2e2c48ad64938b5269f, 0x315c4a10bd04417e8902ff5, 0x104496ca97648555da5accf, 0x353e02327e7501170b02a25,
    0x5a3c02589605992cf942911, 0xb3902ba766448f27a522e5, 0x2054ca80b9fcf574ba8aec3, 0x1b559adabac4e977391afd1,
    0x2a405a8682e4091ee8ca753, 0x1741122a98a46d5939b2ea5, 0x2d531e42ad54456ceb1af45, 0x2c3512446f145126ca1264b,
    0x6121e29c9dfc4d3ce8a27af, 0x623baeaa8f8db15e68b2f27, 0x74d92d0afccd963ba9ada1, 0x5a496a0e935d0d3d7842ec3,
    0x574342588ccc6d337a22d4d, 0x663af6687ce5b12c99928d5, 0x3a49ea7c964c65773992f4d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block12362 : Covered 12362 12586 := by
  apply checked 12362 224 [
    0x534112ce898db56b8922f11, 0x249b230a36c9565b83ae1f, 0x2140beca9d543d56298ae0d, 0x3e49f6dca0356943a88aa6b,
    0x22538680af9d516b0adb0d1, 0x574a9636a0346561a9b2ec1, 0xd4a32a2983cd534d8f2dc5, 0x224b9a1cacc555793b130d1,
    0x1b1a061a353d8cea0ab2605, 0x123b6e788dac8d2a1a0aa9d, 0x12450ad48d8d214eb9e2e93, 0x5b38e6be7c3ca54c3872a97,
    0x3b513e14adb42d5c6ac2c23, 0x6927d68e68bd49044a5aaf1, 0xb36caa67155bd0328ca777, 0x3e47decea40d955b6a8abeb,
    0x5e4cde0e9ee55159892ab4b, 0xd48860abac4c97d29a2fdd, 0x49246ebca93d81671b52ec3, 0x743669a9e74795aa972c81,
    0x31436a3c9b0dbd3a69d3055, 0x535c6e5aba95397a6b6b037, 0x21261a406b5dad0629aaee7, 0x28489ab0a4843155c852ff5,
    0x324546868e545d31f9aa7c5, 0x32318e4c6814b0d26a5254f, 0x27585e3ab534c577595af11, 0x673ddeb68b84491d3b12ba3] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block12586 : Covered 12586 12810 := by
  apply checked 12586 224 [
    0x483406dc950ccd44bac30d7, 0x4e374ec07a3d6d6e984b161, 0x1814fe544ae484fc8a5296f, 0x361b1624582494b57862519,
    0x2e51da80aa7581751b6b0e5, 0x2c3dee2898fca552aa92ff5, 0x2a3afa6496c5b536eb12e0d, 0x484186428a8cd5578a52c23,
    0x533dc6caa0fc9546f89aecd, 0x7288aa655fd78c8db79c81, 0x1e3ac67a7bdcc503ea625cf, 0x2340229085251d0cba92203,
    0x3d289a486b8c38f8d8ba36b, 0x15530ea2b38c516d4952f81, 0x533ac68480a4dd03b9b23d5, 0x2e2baed87924110fdaaa813,
    0x3738e662905c314c1ad2f11, 0x2858d248bb9c597d2a83023, 0x395d3a98bf452d85c92b0e5, 0x5f214686713c11406902c87,
    0x1b4bb2989d55c16d9a1af05, 0x5c4f661ea124f15459130cb, 0x1656da0abd05b17d9832fdb, 0x6f3826b47934d943aa8ad4d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block12810 : Covered 12810 13034 := by
  apply checked 12810 224 [
    0x3d404e808795614f483317f, 0x2c30aa48784c894a3b4b0cb, 0x5e51aad8b804c97f3b23215, 0x405342aea97c857d5963109,
    0x4a468a4ca27db54e1b0af4b, 0x324b2e1ea07d656c4b22f6f, 0x5d49be7693dcb537a852911, 0x71480a5eb0bc4588c9931ed,
    0x313f4ada7fcc156498f2cdb, 0x424c2a8eba4d458b0a93235, 0x3c53daaeab74c567195ad89, 0x3c474eb899eda53bf912c09,
    0x543512b06b24496839cb119, 0x5e534e36b3fcdd7529b3119, 0x6f24be6855040cb36a2a9a1, 0x1147e63a9ecd9d41fb1ab27,
    0x451eee2b0d4d577594afcf, 0x6d45ca7a9015592c0912719, 0x2835120a910d7554597ac81, 0x47394a64781ca52de922f83,
    0x4f2c1ebe73e5c11df85ae79, 0x24b3e22aef4b5677882d43, 0x5c4d3ee2a3b50d4b2912c59, 0x4a4a96cea755a16499fb1ed,
    0x30566292b15d21782b830d1] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block13034 : Covered 13034 13258 := by
  apply checked 13034 224 [
    0x304d9638acf40d700823085, 0x43501a4ea97cc9620b231db, 0x6e464e7ca8944161ab62db3, 0x1f4eaa7eb585196c49db277,
    0x365ac298b67411833ad3161, 0x1a48161eb8fcd17d284b055, 0x2a545e72c52d698f692b27b, 0x1d4d1e049a6d6d410afb167,
    0x3754d624b27d8d70faaafab, 0x2046662498fc59406872e6f, 0x2817322c31b460a65902f09, 0x653b3e2e828445110872b3f,
    0x56471e589f44c94b78aa975, 0x1546b21a98ed1137aa1a8df, 0x2459c68cb8e411806a930bf, 0x213e72b08194c56499a30d7,
    0x2f3c56de93ec3d7a88bb1ed, 0x703d963880b4350f48a2681, 0x4156624ab8b55d7859cb217, 0x3f345a746c8d6507f9ab0cb,
    0x13472a0498ed153ce95aea5, 0x104e6ab09e74893f1a0a803, 0x6852d29ab9bd5d884b831ff] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block13258 : Covered 13258 13482 := by
  apply checked 13258 224 [
    0xd4706bea01c6d62b8ab1a9, 0x11418aaca125954df8d307d, 0x43b2a7a8774d9329a32659, 0x24eda7caf35918b98eb481,
    0x503a460c91f4b531fb72ba3, 0x3a4d026c9c5cf5703823139, 0x164c0a98bc9d39854b93215, 0x55c3e74bc250982db33143,
    0x64421aae9ab51185198b1f7, 0x6f3bea30abedc5877b6314b, 0x55510272a365a95cb8e2bfd, 0x102ef6a66d0504e408429a7,
    0x44436a84ad3c2d6709ab3ad, 0x1864c64aca7cc19d691b3b9, 0x750ce28aa5c89752b2b2a7, 0x154936c6a7a5995628fad4d,
    0x531fa6272d4b0f80b02fd1, 0x1d49760e98d44d70ca4316d, 0x15582ea8b3fd1172dacb191, 0x1746b2049bd46d9149b337f,
    0x123b4ad49f4411517b3ae3f, 0x1b4dea649d4c615d19831c7, 0x582a56347fcdc1071af2441] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block13482 : Covered 13482 13706 := by
  apply checked 13482 224 [
    0x1e4f4e04a085658ae823229, 0x19366e0a9a0d6964387b3d3, 0x934d24e6ae5cd35692b571, 0x5e5bbeb8c4b4ed8ed8fb3a1,
    0x35f0226beada99bfa0b52d, 0x5f37227e79b44d7fab3327b, 0x2c3a6ac08bddc944fa23307, 0x691966de6c153cd97851b31,
    0x30619692c644118f68732cf, 0x63574a9aaf9c0d7a8abb16d, 0x5948525e9cd499517ab2e37, 0x5d4daaaea355818a2b63367,
    0x59365e6c7a54d526fa4a83f, 0x473c5eae983d4553999afed, 0x2c43e244964ce570cb1aea5, 0x1250265aa9cc15751afb419,
    0x135f9e20c5b4799f885b481, 0x1251ee60b8fc5d87d96b2f9, 0x40537e16a7a51973fb92f83, 0x66507a8ea51cc574295b0fd,
    0x5a4652248d459d33da8ac0f, 0x3f55f638ac4c4d884a2b12d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block13706 : Covered 13706 13930 := by
  apply checked 13706 224 [
    0x1e32a2b07785b0fffa2aa83, 0x955e2c2b3fd0970689337f, 0xa3dee1880447115b99aaf1, 0x184b9e40b41d79854a033fd,
    0x564d6628a25d6d4ae8732b3, 0x1649baae9bbd6546a95b0fb, 0x6b350e5092859d946abb299, 0x74581214bca5b19798734d3,
    0x1c3086e668b5a8daa9729ab, 0x2a5cdee6c5150d8ed9732c9, 0x3f4f3ae4aa75c590a9ab29f, 0x2f45dab8989cb5365b02a73,
    0x403e1ee2844d6961cb23491, 0x413f5e64865ce10eea8b0e5, 0x32fea6e6934b0f7e9e2cef, 0x73574a42bac4797aba62fb3,
    0x1956d20cb96cb57faafb0a3, 0x534edad6c8d4ad935bab509, 0x494b9a46a445895f3b93173, 0x74426a1c9cd53d4408eafab,
    0x4c4666e0aae4d18e18cb5a1, 0x22624260cd7ccd9d0a23481, 0x3c53c6dca8953161cab314b, 0x484a96689ddd397a883b481,
    0x4a49f6b2b1a4c16839b32c9, 0x3351b22ec32cd58c891b1a9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block13930 : Covered 13930 14154 := by
  apply checked 13930 224 [
    0x27396e267a84352a5a42b13, 0x175ede06c4849194f9eb611, 0x6a52060cb205198338f36d1, 0x69574a1eb24d797f3973707,
    0xf62cee2cc9469a409e36ad, 0x524522a6badc397b7a4327b, 0x68500ecaaa2d6167fa1b2f9, 0x1933b6466a9c34f9cada905,
    0x116452bed0dd59adbacb66b, 0x42340aa08e559d3af952c17, 0x334c0ab4ad558d8edb432ad, 0x525e223ac37c9594c9bb58d,
    0x674cdea4b8b465761b3341b, 0x6d51ee58c08ce1a2aba366d, 0x2064ee68cc9501ad0b03637, 0x3960762acf4c49aea8db64d,
    0x735727c8c2dc157885b367, 0xa4fa286a5d5ad7f6bab191, 0x273d1e84937d313598eb217, 0x2f478a4a98a49146da43307] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block14154 : Covered 14154 14378 := by
  apply checked 14154 224 [
    0x7550ba26ba943d872ad31b1, 0x6f46a6e4905c855f9822d89, 0x2e601aa8d06c1da4bae3607, 0x4e596ecac16dc58968cb6cd,
    0x584a0e4e949dc96c4a8b56f, 0x6546a266905c5d26689a9d7, 0x7550427cb71509904b9359b, 0x7520a46a75d2955d94b19f,
    0x6145465c8b84094eba836bb, 0x38588208b4ed098cc82b571, 0x213b4ac286bc094df8b34c9, 0x1a507e28a30491566a5af29,
    0x362c2b0c9dd55959b13419, 0x344e322abd457d814b8b25d, 0x74cf6ee9a0d6d3cd932b97, 0x2b530638a6fd757ed8233eb,
    0x3a582e6eb62595842a3b0e5, 0x1e513e90ba74f19d1b0b445] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block14378 : Covered 14378 14602 := by
  apply checked 14378 224 [
    0x2e268644852411ab8b635b7, 0x3864127ecdfd21a64aa35e7, 0x7457fa24d63495b02a3b8c9, 0x5e53c67eb41cb57a6b52f51,
    0x36453a4c99952162cbc2fcf, 0x613e1aa29dad51634bbb49d, 0x2c4882c6b1644d83e8e3469, 0x67429236a5d5cd7fcb130b9,
    0x2552e26b8fc697a593b491, 0x192056a64ae5950fd84a30b, 0x642122ac6cdc88fd2821fe7, 0x1d355aaa6ae4ed031a1b87d,
    0x254e6e8c0ddc59d08fb7d5, 0x444d8642a3b5357619eb653, 0x5b4efeeeb5852970fa0358d, 0x763aea1ca01c0952a9b2ccf,
    0x6841f6769f44493f1a936f7, 0x483c4a0e8a1d892a5b029a1, 0x3347deaab204bd8e1b534af, 0x1a4382cc93ed8d488a6aa97,
    0x1655e2bace84d9a96b83631, 0x525cb644c16d35a78a2364f, 0x655b3a7ebfb59d9b398b841, 0x171ba6d866c5510a4992abb,
    0x4459269ab714d99e5b434bb, 0x49567a94ba94dd8a2b5348b] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block14602 : Covered 14602 14826 := by
  apply checked 14602 224 [
    0x73635246d84565b3098b7f1, 0x524deada9d55c942885b0c7, 0x6766b650d3fd09abe86b6b9, 0x754dab0d20479b5db4380b,
    0x625fce7ac3bc3190e9db8c9, 0x545ae27aca35a1ad09936ad, 0x1166fe82e11ccdc7fb33983, 0x3d3fa6ba950da185490b121,
    0x445c1aa8b87ddd9bf823607, 0x405246eaa69c7db279e3847, 0x5b59debeb81c2d751aeaf0b, 0x5f3a12807b2d6d104aeb701,
    0x714456a898d411760a3b12d, 0x634ae612b5c5dd89c9533ad, 0x3d5cf2e6cf4c65a4eb2392f, 0x773c2ee67a8580f5693ac0f,
    0x11590264ca34a5bf9a3b833, 0x564eeeb2a3b5296409f340f, 0x365cb616cc9421a6991b59b, 0x4f61fa50c9646196593b8d7,
    0x4841f6d69a6d1d98388348b, 0x334b1ac0bfd47d8a2a4357d, 0x5d35aa2a752c18f15b4b379, 0x50260e126b3c39283a33857,
    0x505d8210bd452d9b59333a3, 0x68617250ca9d6d96891b7ab] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block14826 : Covered 14826 15050 := by
  apply checked 14826 224 [
    0x732d52b2a685a590a85b659, 0x8477ed69e6dd5785b8b437, 0x595e16ecbc45d5ac69bba1f, 0xd46a660967d95a0093b7f3,
    0x13543a84d45d55b18bc3923, 0x6726ba9a55253d0a7a92395, 0x484d5ab4b71d9d716a63551, 0x6349ba3ca01d3d979a4b325,
    0x2752427ccc94fd9e0bab871, 0x2e51be48ac9c095dea9317f, 0x5d44c6268b85a5257b1a629, 0x4568d2f4d6dc1dc808739e5,
    0x383ffed0883dd95c6b5afcf, 0x33289aca566d50fcb9db2c9, 0x203ddee684d5c14d5b2b373, 0x4847c6329334499b981b3a1,
    0x474f66d6a9b56da31b6b577, 0x2149badea1857167fb2b469, 0x664d960aa6fd9d9f8933841, 0x72509230ae35a9649b13401,
    0x282e1eaa8a45291f1bbae01] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block15050 : Covered 15050 15274 := by
  apply checked 15050 224 [
    0x61567ad8aea5118849a3143, 0x196836f2db35c9c1ab838ff, 0x36510274b81d39c67aebb81, 0x853d2babc9dc5a709338d7,
    0x6263521ccfc491d31aa3b53, 0x1d4c6acaadbd499d18237c9, 0x5391ab09db455a2aa739bb, 0x636dc668e10459c2fb43aa5,
    0x48414218ba5ccd90490b3cb, 0x165cf25cc4e4b1c108339b3, 0x205d462ec9dcb19538eb40f, 0x4c373a307e5cf923f93332f,
    0x635e9acac8a489ab7aab58f, 0x1e62c2b6c9dc7d9adbcb35f, 0x6b5fce06d24475d88abbb21, 0x1f5e8258c16561c37b2baf3,
    0x1749be10a63de9a5284b775, 0x34596ea2cb2d6999781b481, 0x775576eaaff5998fba0b4d3, 0x6b56de96bbacad7939cb9b3,
    0x42510260b15c4d87ea7b25d, 0x291c2e748f8dd55d4b7ae19, 0x6656ecacdadb5a8b8e39eb, 0x6549b24a9765353dca4afdd,
    0x724cb27ab0d5299bc9a38cf, 0xe729a20e69c71d36bb3aa5] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block15274 : Covered 15274 15498 := by
  apply checked 15274 224 [
    0x54729a4ee9b579e0bb6bc6b, 0x1d5c6638d06de1b68aebbb7, 0xe41fe80acc56993b8cb8dd, 0x46601a16c3bd2d9e5adbb89,
    0x725ede34cd7dc5c19a7b857, 0x4641422a87c46131fadabf3, 0x166dee5ae48ceddafa6bbe3, 0x7b60e20cc2545993b8d398b,
    0x3e659ea6cdacc99c1b23a13, 0x7c61a2b0e3fc35d368d3bc3, 0x1662322ec4850dc62a03bcb, 0x5f54caa6accc0dab89eb57b,
    0x5757cebaca3489abeac39cd, 0x2c5356c2ebcc7de009f3c0d, 0xc593e7ed1a495ba28f3995, 0x516aee82df7c11c20843b11,
    0x1f69e270e6444dd159cbbcb, 0x1349be88965d254409a3217, 0xc540280d4b5ddd33acbba7, 0x403aeab8a36c09674bdb299,
    0x4a5f664ebf0cf58d4a1b3fd, 0x22524650d4ccb1b2c8fb805, 0x1a633ea2c755c5ade94b8c5, 0x186152c2c59ca5c4c8d3a15,
    0x1f593e04b32d9190e853659, 0x665aca70d114f5ba2883a15, 0x62653214cfad01d91b3bb89] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block15498 : Covered 15498 15722 := by
  apply checked 15498 224 [
    0x6551632cf04b1c6e96bbd7, 0x286212cac9d4fd956963631, 0x564d06c0badde1c6aa6ba4b, 0x404ca67cc0a4bd959b8b703,
    0x8339e56a78c0db3086bc17, 0x486eea3ce73571dc0b33c6b, 0x255f0238d6dd75cee9c3b45, 0x672d2ebe92bda527a9ba7c1,
    0x24643a58cadd719e5bcbab7, 0x326332bacb3c91c25a339b3, 0x15503e34a4fd29700a63a31, 0x4a6aa206d8c549b2699bcf1,
    0x795b8ae4c155a5a52a436b9, 0x2152ba74a7b419884a5b215, 0x668d2aad2bc95b5793bb39, 0x2f5cf220c4b49db30a4393d,
    0x265c02b0c32d35a4895b857, 0x6461ca96d4b551aa882ba51, 0x454edaeca0fce15668a3373, 0x1d4d06baa3b49170c933145,
    0x26585e22b525e9b27a6387d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block15722 : Covered 15722 15946 := by
  apply checked 15722 224 [
    0x25d62a0bfb545ae194b78d, 0x2e5cb69ae12cede32b0be1d, 0x5a564ededeada9d25a3bdf3, 0x425f86dcd004d1b7ba63b7b,
    0x6c6656b0d75555b718a3775, 0x6b6a8224ee7d31e99b93db5, 0x54f7244afe51dac7a2398b, 0x6f40c664a6849559fa5395b,
    0x305d6e54c67cd19979b3ca7, 0x3351ee3ec19dddd138a3c01, 0x5061fa1ad32449d288ebd6f, 0x28468a9aa70c6d5b494b9cd,
    0x74573204b95db59d09bbaa9, 0x13612a96d22d8dcbe8239e5, 0x56624ea2d5c5a9b359d3cf1, 0x7d56d27ac855e9d66a93b9b,
    0x5954aabcc24559968b03b71, 0x7c5b3ac2d06c0db68ac3b9b, 0x3a4dea5cbfd48db5cba37f3, 0x1b4dbad4d4b49dd5ba73cdf,
    0x25c5a42c85c3d92c8aba5b, 0x736e068ae474a9c948d3a27, 0x244b9e7c9b24fd71c85afc3, 0x3054e636c19d65a0da53533,
    0x4c58ee90c0dc398ed8eb2b7, 0x3a5f0646c9751dabb85bcf1, 0x214d6610bc25d17ab99bc6b] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block15946 : Covered 15946 16170 := by
  apply checked 15946 224 [
    0x2639e6429ab54557597368f, 0x39332694b8fcd5ee7b9bec3, 0x53c7aa49365817a09a39cd, 0x715f6606dfc595d13bd3dc1,
    0x74d06c89cd53167095b4bb, 0x1b5fea62cd1cc99fe823af3, 0x2957f28ecbe429bf8bf394d, 0x4358b23cbd141994fb2bbd7,
    0x29465e9e9b547dc6b873e77, 0x1731d6587ce43d45d8eaa8b, 0x6d581264d295bdb269e3b39, 0x20566632c7fd91ef992be0f,
    0x2755f6fcb87cc5a5db3b8ff, 0x705fead4c76c21af3bb37df, 0x4756e50eb54f1e78a43d75, 0x7b646aa6d6359dcc19b3d85,
    0x4b776e0af004d1e21943e77, 0x94d1e32cd7d59a7089387d, 0x11619680c42559d15a0bae5, 0x3e6cd64ceb35f1e32b0bc97,
    0x3d3d965aa485cd4f1a0b139] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block16170 : Covered 16170 16394 := by
  apply checked 16170 224 [
    0xa651af0e3240dc709c3e41, 0x25fea46cff439a969abcc7, 0x63c5eb8b9fca9d018fbd75, 0x654d365ebc2c81d2dbc3a67,
    0x72478a28a04d494d0953463, 0x1052462ccf4ca5bfb903a27, 0x12256abe4d24d184ab43bff, 0x1c4b9e369ecdc9a2a9d3edb,
    0x56572e46e9b575e8f82bd21, 0x4661a2dcd15c3da8e88bcb5, 0x2269a6f4d4747dac7a23cdd, 0x7d716ec2e8c53de0fb13f67,
    0x6e43ae3eb5c52d8b0a7b93d, 0x6142b62291ac914f6acb25d, 0x3376a6d6ee25e5de1953f37, 0x4174a23eedec8deba98be65,
    0x1a5a8604be0c81877a9b48b, 0x6d69e290d45ccdc80ae39bf, 0x650ce74be04d993b9ebba7, 0x734e6eaec19d4da7891b64d,
    0x4471e74ccd4d5acd8b3a1f] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block16394 : Covered 16394 16618 := by
  apply checked 16394 224 [
    0x6b68aa8cd18d9db2c89c0b1, 0x716e0ea2e5052dd728ebe77, 0x415ea2aec485a5d2db63c01, 0x5c66e6b2e14c4dd0a9ebbcb,
    0x105872fab36c99814813085, 0x726cdad2e99d75d8d90c05d, 0x514b260cb38c1d7be8c3f67, 0x4e5e22d0dae4d5ee4a03ec9,
    0x1b6fe232e17e01da29a3f37, 0x7b5dce4ac24539b1ab13b59, 0x5d339e849fbc6142e9abbd7, 0x40638eccdea411e2dbd3f5f,
    0x1f4a7a7e965d6d6569f3995, 0x4e6a762ee94521dac993d43, 0x515f66cac576019e5b93bd1, 0x515c660ccf049db08b53703,
    0x804e9af0cd1db5ef99d3e09, 0x9786a60f2152df70bac025, 0x745b8e4ab74da5766a9b7f1, 0x37202c6ecb411e0fa23e57,
    0x1b78a63efcf509fbcb1bfd3] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block16618 : Covered 16618 16842 := by
  apply checked 16618 224 [
    0x276a828aed15b1e14ab3e33, 0x2460e212cfc5e1c259cb9bf, 0x49624210ea1d75f32883feb, 0x4645ee12952d2dc37acbbd7,
    0x71724658f14d45ec8ac4043, 0x4d5f061acc945d9feaa3605, 0x4a6c6206e8c41e010a1c13f, 0x7d584690c8255dbd4b7c0df,
    0x513992ee79c4412c6c038c9, 0x7a5fea04c40dc1abbbcbc1f, 0x65674264deac75c2997b94d, 0x4b6feec2f46d11f2085c0b1,
    0x7064d63cd7541de9bb7c10b, 0x7950361ceb84a5e688f4067, 0x75718aa0e68601f1990bf65, 0x735fce3ed4ec19c05b4be2f,
    0x754a0e98b715e9a2a8cbc97, 0xd737660f1c535e6e8d3f37, 0x2618eccdc1c71cd3953dc1, 0x6b66e6e6cee4c9ca0b23f0b,
    0x146adec2e40479deba03dcf, 0x3c501ad2b8cc3995696bffd] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block16842 : Covered 16842 17066 := by
  apply checked 16842 224 [
    0x6656f6a4df242dd2d89bebd, 0x153e3636a0c48d83e93b2c9, 0x766bcefee08561fb297c25b, 0x2261f64ac58535931b5b94d,
    0x315e1658d3840dd908cbb2d, 0x2c69e236d5dcedb5cbcba1f, 0x6728258e84cd9eb9bd40b7, 0xd50363ab3848dd6681bb11,
    0x4c60b212cb3d01dcf9c3c43, 0x1b65f292cc1df5b80a7bdbb, 0x432e669e5ee43957d98c06d, 0x1f6362b4e7edfde00aa3e29,
    0x754a32c4bd0521ab89e3a67, 0x2f5a3ea2ccbdb1cdfa3bd21, 0x2633e38dfcd79f0291c0eb, 0x6160aabccb2591ddbbfc165,
    0x7936e63c806c911938fa875, 0x1953569cc6a529ad0834043, 0x4d6c9a9ee23c65d798c3bb9, 0x264a867e952ced45e9c303b,
    0x105e523cca9d95b089f373f, 0x41746284eb845de0bb9c1b7, 0x6168aa0cd474f9ade99b98b, 0x3143f6c6ac4c8d964aab5c3,
    0x24694ab4e9b43dfdfaac05d] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block17066 : Covered 17066 17290 := by
  apply checked 17066 224 [
    0x5d450ef4ba944dc02abbb03, 0x38614696d5dd91dc486c2f1, 0x546fbedae38425d15a63bad, 0x264d65ae6845a0fcac4325,
    0x636c4680e26555cc191c0db, 0x31dde2c932d9d604a3b64f, 0x4c36e64889d5f92899a3f67, 0x676cc24edd15e1d96a3c255,
    0x526b6e72f8bd55f4085c291, 0x556deecceaa415d81bebb89, 0x28614666dabd1de6fb33ff1, 0x2646a06ee04ba030834115,
    0x82566216b0e5b98a29c33a3, 0x40581ed0f8bdf5f64924021, 0x41617e5ce17d69ec2bdc193, 0x3c643a4ce12cddc70a6402b,
    0x755426b4a994e5758bdb29f, 0x2f4c76249d4c85851b938c9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block17290 : Covered 17290 17514 := by
  apply checked 17290 224 [
    0x485d62a0d63591d729f3b7b, 0x4f6d9a0d09cc4a2119b4453, 0x376acac2ea9535e5ab940b1, 0x6d6e8ab2e32559eddb1427d,
    0xf6c0ec0e84dedd15ad3c4f, 0x376196d6c98c6593ba8b84b, 0x697096c2e80d71d18953dc9, 0x2d633266ebad9a0f385422f,
    0x954261ed54509ca09942d3, 0x485c3ed0f0046df7f8ec1f3, 0x605c1acec9bd29c94873ee1, 0x4879bab6f4ddde0f7a6c261,
    0x2660e2ed2ecb5e9b8d4253, 0x39310a52ae5cd1703bab73f, 0x7e625a9ad68425d5b8ebc97, 0x692dca88626e0187796c045,
    0x4e6bba50d8d54de8dbebf41, 0x4d7b5eff0955521398d4333, 0x1076423efae519fc59f4297, 0x5e5c4ad8cee4adc91a63d3f,
    0x75660e32cd9d55cf582c111, 0x835b12eecc9531a0d9b3cbf, 0x735752b6b165a5793b7b2b3, 0x540fafee6bdd9d2d893ee1,
    0x616c62d8ed65a20f3c14289, 0x2138e65a748448eed8d2987, 0x7a69ff04e6540de088dc025, 0x774b9ed8a70c158518b30fd,
    0x515966eeb714598a19cb3b9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block17514 : Covered 17514 17738 := by
  apply checked 17514 224 [
    0x186d76a8e32581ddbb83e41, 0x5d691656e66d1dd90acc219, 0x2e432a38e1952dc47b4bebf, 0x526ca61edfcc11c19b4b99b,
    0x36728260f25c9df61a9c333, 0x1669e25ed6dd11c6e964109, 0x187796f8f845e5f77afc21f, 0x177b9eb6ff4ca607598c417,
    0x4a653e76d34d15e0fb7bcd1, 0x31725e74f50c8df40abc17b, 0x727b5edaf6ed060e5bc4283, 0x805b6a1ad06451abdaa3f3d,
    0x2273bacef50dc9f7fabbff1, 0x3a6adecaf9dd45f6ba3c10b, 0xe482eeab6746d7d5ac4459, 0x6a7252f4fa1c9dfc897c1b7,
    0x65633e32d6656de96b94297, 0x145cfe34c424099bcab385f, 0x6b638638c9d435ccd81bcf1, 0x26743eb4f4fdc20bdbfc285,
    0x3d60ab02c19d4193db7b6ad] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block17738 : Covered 17738 17962 := by
  apply checked 17738 224 [
    0x5e6532c4ccac2dd91b9be41, 0x3d774a7ef725c1f02bac13b, 0x537ef23d05ec4e1c6aa457d, 0x3e826b05081482111834417,
    0x345b66fcd6848dda9a34357, 0x2274a23eedc4e5f438845bb, 0x385b123ec03535b5da1bfbf, 0x6365e670d66ca9c3785c561,
    0x1f47e61ca6fd71eceb2bec5, 0xa7c6664fff512222b3452b, 0x268c66cf03615ebda94219, 0x2653363ea875c17858bc01b,
    0x3a73ca72f13c91fc582c2f1, 0x516cc2a0db8c360fc8b44ad, 0x107736c4eedc5de29b7bfad, 0x7351bec4a804b5adba24219,
    0x625a765cb6a521e99b7c4c9, 0x285e9a98c155c9e0b973d1f, 0x5c65dad6eee5d9de1c0be87, 0x3f6d5adee325c1cdd8fbdbb,
    0x7f4162c8aaed5d59f82410b, 0x6661df02e0841dc4c93bf8b, 0x7b42921a89d5c596883b5c3] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block17962 : Covered 17962 18186 := by
  apply checked 17962 224 [
    0x77618ec8dcfcfde06a9bc89, 0x26a76bcd63531b2ca8c6d5, 0x7148fa68c9ae11c10b839fb, 0x6160ce0acc1de5ba7a0bb03,
    0x4077a2ad064dce1f3acc3ed, 0x2174cf04fd9e022a983c561, 0x5649ee4297e4c1ad093c369, 0x3d690204d45d51a998eb78d,
    0x7e4b3aeab385716d997b929, 0x4864c6c0c9bc9dfb2ae4067, 0x64a9644b6a409a7f9742e3, 0x1a6412ccd34d81bbf853d6f,
    0x7181ee7b0d3d9e25094c4bf, 0x314f72c6a7541987e88bc89, 0x81804abb037c1210c9ec4db, 0x3665965cd6f5fdee49e3eff,
    0x2c82426b06f5061839cc43f, 0x1176068aee9d05ef987c307, 0x31665626fb0d91f64b9c307, 0x4a6532bb00adda1399fc3cf,
    0x6619690e99d35daf9dbfdd, 0x5362e708cdcd75e14c2c1ab, 0x726c4684daec45d28af3e65, 0x416d76f4f10e0a12a95c409] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block18186 : Covered 18186 18410 := by
  apply checked 18186 224 [
    0x2286aed712fc6e282854729, 0x6f7ddefeffa4c60909dc3e1, 0xa744f08f1c5e9edaa63fcd, 0x4881eebf07cdfa14ea043a5,
    0x6a71929cea94e1ec291bec9, 0x75822281072e0e1f38a44a5, 0x626aee60d94da1e299f422f, 0x5c6f1a5905652a289ac4609,
    0x2c43ea2a953ccdf6190c451, 0x6773666ce80d29e63bd3d9d, 0x796fee90f14c0dfc88a3fd3, 0x166c6ad8f3dc6a01882c4a1,
    0x96d5ed8e1c595fb2b94445, 0x506f1a12e1c435d9683c025, 0x325f6678eb94b2058bc443f, 0x6f664a04d5f555cc8abbad5,
    0x2942830cb6757571ba8afd1, 0x517f5ab106ad82148a7c5ef, 0x3a765a4cf214ade9fbf405d, 0x2577025eefd52dfafaf4465,
    0x3071c2e0ef5cade42b146e5, 0x71590e80c1f5cd8cf81bf41, 0x8045ee3abac5a5e6f903d7b, 0x795ff2e0c75519965b7bfeb,
    0x5945c2d6a7551971fbe3ab7] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block18410 : Covered 18410 18634 := by
  apply checked 18410 224 [
    0x414c7e04da2c92084b741cb, 0x80531edcb2b4d9dd3824417, 0x16678268e5f4ddcd38cc5ef, 0x1f76be52ffa4ca0b59f4549,
    0x3f654edad1a56ddb89d47c3, 0x676c460701844e1b48b467b, 0x2f716e8ceee545e5aa3c021, 0x4a6acaa6e5e5a9e8d8ac831,
    0x5d5092b6acfc65c97b4c291, 0x174832b502dc96099a6c445, 0x413c2656c8248e2298ec831, 0xc3b325290654d881af4133,
    0x4469e21aebcd69e359a3e57, 0x3477364f079cfa2959c46e5, 0x3759b648e56dc9d5283c3af, 0x85356a4d66d120d582c531,
    0x406f5626e11cf1cf294c68b, 0x75615306e62cae130c2c417, 0x1d6e9ef4f5bc1a3008c47e1, 0x246332bee14d8e0219143cf,
    0x3e71ba24f0a58df9bbe4429] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block18634 : Covered 18634 18858 := by
  apply checked 18634 224 [
    0x59587222c9ae15d15b540a3, 0x616bba80e14cade63c0452b, 0x19739a4108bcea12abec8cd, 0x4a89925f1cbc7e45c9f493d,
    0x657b827d045502405c0490d, 0x4978b66efaf5f621d9a4513, 0x52852e470ed53a31ca347e1, 0x3573dea6fc2dae15abdc429,
    0x3f82161104d42a20b9448e5, 0x62792eccf67539f7785c625, 0x686ae2ace3fcc5d1592c681, 0x1c78a65704ee022be9246c9,
    0x13796af703e61a21f9345f7, 0x36756e60ededd1fb3aac255, 0x3f78865905dd66193ac4717, 0x433f0a2687c4318909f48cd,
    0x2a74f22719161236a93483d, 0x6040a2dc89d5fd1c79724d9] (by decide)
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem block18858 : Covered 18858 18984 := by
  apply checked 18858 126 [
    0xa781a3b10ecae2a4c44787, 0x1f6dd2aadd1621cbea53ec9, 0x287dff090ef5423a5bf477d, 0x5d82125f141626322b44717,
    0x7d6c4658e4955dfacb9bf67, 0x68391ae8acfc3dc3ebd4445, 0x3b71c22ae68559dd28e40bd, 0x1f63ee94d81d51ce6abc6a9,
    0x1f4a0ea4982e05406c1b9fb, 0xa68aa1cef2d82021974513, 0x85869e83128586309b04799] (by decide)
  decide +kernel

private theorem covered : Covered 4746 18984 :=
  (join
    (join (join (join (join (join block4746 block4970) (join block5194 block5418)) (join (join block5642 block5866) (join block6090 block6314)))
    (join (join (join block6538 block6762) (join block6986 block7210)) (join (join block7434 block7658) (join block7882 block8106))))
    (join (join (join (join block8330 block8554) (join block8778 block9002)) (join (join block9226 block9450) (join block9674 block9898)))
    (join (join (join block10122 block10346) (join block10570 block10794)) (join (join block11018 block11242) (join block11466 block11690)))))
    (join (join (join (join (join block11914 block12138) (join block12362 block12586)) (join (join block12810 block13034) (join block13258 block13482)))
    (join (join (join block13706 block13930) (join block14154 block14378)) (join (join block14602 block14826) (join block15050 block15274))))
    (join (join (join (join block15498 block15722) (join block15946 block16170)) (join (join block16394 block16618) (join block16842 block17066)))
    (join (join (join block17290 block17514) (join block17738 block17962)) (join (join block18186 block18410) (join block18634 block18858))))))

/-- Four prime hits with a factor of four to spare in the product. -/
theorem four_primes (p : ℕ) (lo : 4746 < p) (hi : p ≤ 18984) (hp : p.Prime) :
    ∃ s : Finset ℕ, s ⊆ hits p ∧ s.card = 4 ∧ (∀ q ∈ s, q.Prime) ∧
      4 * budget p < ∏ q ∈ s, q := by
  obtain ⟨z,hz⟩ := covered p lo hi hp
  obtain ⟨s,hs,hc,hq,hw⟩ := check_sound (by omega : 1 < p) hi 4 (p-1) 1 z le_rfl hz
  exact ⟨s, hs, hc, fun q h => (hq q h).1, by simpa using hw⟩

theorem with_margin (p : ℕ) (lo : 4746 < p) (hi : p ≤ 18984) (hp : p.Prime) :
    Real.log 4 + (ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) +
      ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹)) < ∑ n ∈ hits p, Λ n := by
  obtain ⟨s, hs, _, hq, hw⟩ := four_primes p lo hi hp
  have hpos := budget_pos p
  have h := mass_of_product (by positivity) hs hq hw
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity)] at h
  exact lt_of_le_of_lt (add_le_add le_rfl (upper p hi)) h

end PrimeInverseProducts

theorem OMA.solution : OMA.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp
  have h := PrimeInverseProducts.with_margin p lo (by omega) hp
  exact lt_trans (lt_add_of_pos_left _ (Real.log_pos (by norm_num : (1 : ℝ) < 4))) h
