import OMAReductions.R_oeis_a367750_R1_H3_R2_H1_R1

-- Step oeis-a367750.R1.H3.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a367750.R1.H3.R2.H1.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386795 (sibling certificate by the same author)
-- Candidate terms from Michael De Vlieger, https://oeis.org/A367750/b367750.txt
-- Uses the recurrence and minimum lemmas in the parent reduction.

open OMA.S_oeis_a367750 OMA.R_oeis_a367750_R1_H3_R2

namespace OlderProduct

/-!
For each consecutive pair let q be the least prime absent from its product.
We certify that all primes below q are already terms. We also classify
exactly when q itself is still absent from the prefix. The test applies
even when one member of the pair is prime.

The set of previous values is a bit mask. To certify a least unused
multiple we check inclusion of a mask containing all smaller multiples.
-/

private def multiples (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => multiples p i ||| 2^(p*(i+1))

private lemma bit {p i j : ℕ} (hj : 0 < j) (hi : j ≤ i) :
    (multiples p i).testBit (p*j) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true]
    rcases hi.eq_or_lt with rfl | h
    · right
      simp
    · exact .inl (ih (by omega))

private abbrev Choice (M p z : ℕ) : Prop :=
  let D := multiples p (z/p-1)
  0 < p ∧ 0 < z ∧ p ∣ z ∧ M.testBit z = false ∧ D &&& M = D

private lemma choice_sound {M p z : ℕ} {l : List ℕ}
    (mask : ∀ x, M.testBit x = true ↔ x ∈ l) (h : Choice M p z) :
    lnm l p = z := by
  obtain ⟨hp, hz, hd, hfree, hsub⟩ := h
  apply le_antisymm
  · apply Nat.sInf_le (s := {x : ℕ | 0 < x ∧ p ∣ x ∧ x ∉ l})
    exact ⟨hz, hd, fun h => Bool.noConfusion (hfree.symm.trans ((mask _).mpr h))⟩
  by_contra! hlt
  obtain ⟨hx, ht, hn⟩ := least_novel_spec l hp
  obtain ⟨t, he⟩ := ht
  rw [he] at hx hlt hn
  have ht0 := Nat.pos_of_mul_pos_left hx
  have ht1 : t < z / p := by
    obtain ⟨u, hu⟩ := hd
    rw [hu, Nat.mul_div_cancel_left _ hp]
    rw [hu] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hit := bit (p := p) ht0 (show t ≤ z/p-1 by omega)
  have eq := congrArg (fun w : ℕ => w.testBit (p*t)) hsub
  simp only [Nat.testBit_and, hit, Bool.true_and] at eq
  exact hn ((mask _).mp eq)

private def seen (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 6
  | k+1 => seen v k ||| 2^(v (k+3))

def exceptional (k : ℕ) : Prop :=
  k ≤ 6 ∨ k = 9 ∨ k = 24 ∨ k = 73 ∨ k = 574

private abbrev quick (n : ℕ) : Prop := 2 ≤ n ∧ n.gcd n.sqrt.factorial = 1

private lemma quick_iff (n : ℕ) : quick n ↔ n.Prime := by
  constructor
  · rintro ⟨hn, hc⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
    intro d hd hl h
    have eq := Nat.dvd_gcd h (Nat.dvd_factorial (by omega : 0 < d) hl)
    rw [hc, Nat.dvd_one] at eq
    omega
  · intro hp
    have h : n.sqrt < n := Nat.sqrt_lt_self hp.one_lt
    exact ⟨hp.two_le, (hp.coprime_iff_not_dvd.mpr
      (fun hd => h.not_ge (hp.dvd_factorial.mp hd))).gcd_eq_one⟩

private abbrev Row (M k x y z q : ℕ) : Prop :=
  q.Prime ∧ ¬ q ∣ x*y ∧
  (∀ r : Fin q, r.val.Prime → r.val ∣ x*y ∧ M.testBit r.val = true) ∧
  (M.testBit q = false ↔ exceptional k) ∧
  (if quick x ∧ ¬ quick y then (if x ∣ y then x*y = z else Choice M x z)
   else if quick y ∧ ¬ quick x then (if y ∣ x then x*y = z else Choice M y z)
   else Choice M q z)

private lemma advance {k : ℕ} {v : ℕ → ℕ} {q : ℕ}
    (hx : a (k+1) = v (k+1)) (hy : a (k+2) = v (k+2))
    (mask : ∀ x, (seen v k).testBit x = true ↔ x ∈ terms k)
    (hr : Row (seen v k) k (v (k+1)) (v (k+2)) (v (k+3)) q) :
    a (k+3) = v (k+3) := by
  obtain ⟨hq, hd, small, _, step⟩ := hr
  simp only [quick_iff] at step
  rw [recurrence, hx, hy]
  have eq : sInf {r : ℕ | r.Prime ∧ ¬ r ∣ v (k+1) * v (k+2)} = q := by
    have hx' := a_pos (show 1 ≤ k+1 by omega)
    have hy' := a_pos (show 1 ≤ k+2 by omega)
    rw [hx] at hx'
    rw [hy] at hy'
    apply le_antisymm
    · exact Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ v (k+1) * v (k+2)}) ⟨hq, hd⟩
    by_contra! h
    obtain ⟨hs, hn⟩ := fresh_prime_spec hx' hy'
    exact hn (small ⟨_, h⟩ hs).1
  simp only [eq]
  split_ifs at step ⊢ <;> first | exact step | exact choice_sound mask step

-- 13 low bits give the sequence value and 5 high bits give the missing prime.
private def codes : List ℕ := [
    0x180cd602228104603f10108a03c380e16030280dce0201809ca031100b0602d380a96024280a0e01a185aca0211002c40231007960163806ca01910070601828050e01018054a00f10030e06228038600718024403238028600518048e0062800ca008280106002180046000,
    0x10110a08f1824c408258210e06c28231607d18198e040281e46085101e16060380f8a073181744548281a0600d181f8a06e6815ce03a281dc605110190e07018138a05f380d06063281a4405a58120e02e28154604510098a05b180e440503816060542812d603638134a046,
    0x1038060a228320e0741827ca0d9101a860c338264405e282a460d110349a0be58240e05c2832c60b910318e0c4282d1608d38158a0bb182f440aa58228e0b628280608138148a09b181ec40b0282bc609c58294e0a868259607538130a0a118244407238268a04a1821ce06f,
    0x10488e11e18498a11d58360e0882844c611f1043960d538218a10918374410828461a0cf58410e08018444a0ff10330e10a283e860c9381f0a103183f440f0383f160c0283ace0f2182e8a0f55839860b7383b8a07a18384e0b110340a0dc1839da0ae2835ce076182aca0cd,
    0x10580a16c185a16114382c8a1631859440ac28564e10b10298a15518414415e58550610238290a14f183e4409e283dc615710529a0f638260a145184fc41502850160f338250a149183b441363850860ea284c4e092184a4a13b104b160e4384d0a12718378e08e284b460db,
    0x1851ca1b83835061b9286cc4144386c8a1ae18504e0ce286ac61a9104f8e12b2868861a46867d613838674a19a184d4e0ca2865c619510659613228640e0c21863ca18b10630e18828619612f382f0a1811848c417c385d8617a285dd6120385cca17218468e0b8285b46117,
    0x185f4e1fa283e0620d5880c417438790a206187f96171383d0a1ff187e4416e38764a1f4187e160ec287bce1f110588a1e5383a0615f2870c41ea1878160e23878ca1db10570e1dc28758615638754a15218744e1ce6854ca1cc3836861ad2871c41c258358e14d286f441c0,
    0x586c0e11c2891c6253106a9623c28938624c58458a2493869c41122891461a110910e23e18678a23f384406231288dc423a5866ce10c288d4617910840a230688ad6198388a4a22618648e10628884620510888a21c58400e1892885c40fe1860ca21b10848618038850a208,
    0x28a9c413018a8ce29f10a80a29e58768e1ba28a6462946875ce29228a3c61d438a24a28a18a2d627e28a14e2845872ca280389f461c8289ece1a0189cca276684b961c5289c4412a186fca26f109b061bc384a0a1931899c4268686d8a26238490626128974425238968a258,
    0x1884c42ec28bb462ee58828e15828ba4620710b98a2e418810e14e28b8462df10b69620138b60a2d518b58e2d128b41614c387eca2cb10b0062ca28b1961f538520a2c318b0442aa387c8a2bc58adc61ec38518a1e118ad442b2684f0e1e928ab442ae18798a2a8384e861dd,
    0x38608a21518ce4433a6890ca334385f8633328cbc424038c8ca32c18ca96178388f4a32510c80631838c78a31b588d0e31728c58622e38c40a311188a0e17028c34630910c31616a38894a307107b8621f28c09a16618864a2fb1059062fd38bdc42f428be1621638568a2f3,
    0x10e3a238458698e38728dfc427c38e00a37a189e4e19c28de46375109c0e25628dc0637268d99626d38650a36518dac426a58d84e36418d68a35c38d75634428d5ce35658990a35238d3c625e28d34e18e1896ca22f10cb8634868629625528d0c41841893ca34110cf86246,
    0x68abd63ca38f3462ac28f14e3b218f18a3c058aa4e1ca28efc63bb10a98e3b828ed8629d38718a39118ec4429a58ea8a3ac18a5ce1c428e9c629110e18a3a318e89628e386f8a39d1898c439c28e61a288386d0a39518e4c4282386b0a389189fc41a82ccc4612110044437b,
    0x387d8a41518b9443f429069a41058b70e413287c0640b38b64440c2901862d3387a0a40118b3441e228f4c640510ff162c738ff8a3f218b10e1de28fdc63ed10f20e3f028fa162be38760a3e318aec41d228fa462b110f78e3e268ae0a3d93874063db28f3c42a438ef4a3d4,
    0x38878a4671919442f239104a46068c49621a2916c630f10860a42b19164445658c18e20e29144630311148a44c18c00e20c2912c644711080e4442910962fa39028a43d190e1620238bc4a433110d863ff290b8e42f58800a42938bac44282909062e8387f0a4211907c42e2,
    0x292d46345112d0a499192c0e4ad58d08a4ab39238633f29299623219284e49f10cf0a49c391e064982925d6336388b0a46d19244449258cc0e22a29234632d11228a48818c9ce22428bfc6483111f9a324391f0a47919188e475291d1632138880a46f1915c446e291a96315,
    0x2936c650111401637e393e8a254193ece4f310de0a4f638940636f293c4432619314a4ec68db164e73892863692939444e218d8ce248292bc64dd11379636029360e2421935ca4d310d50e3192934064ce688e0e3512932444c419290e4c2292fd634e392eca4ba18d2ce236,
    0x38a18a54b18eac45122951c654658ea0e27a29504650711500a53c58e94e278294e46537109d0e39f294b4427218e64a367114c86528689b8e52b2948c439639490a51e18e40e266294746519113f0e51629451638d38d00a50f19399a50829429638a38980a50518e04425c,
    0x11658e55419650a59158f90e2b02963463e111630e58618f60a58738a886549295fc458258a70e3d5295f4453e18f48a57858a606573395c443cc295b8e29618f24a56910dd0656a29591a3c338a40a5631957c43ba39570a55a18edce28c294cc655510ed1654e2954063ae,
    0x38b48a5a11978445dc58b38e41d2975c45da1905ca5d238b3065d329734441439730a5c819044e2c82971465c311038e2c228e6c658b116f9a5b959020e5b7296d06402396c0a2ba196bce3f911600a5aa196a563f629694e2b618fcca5751168865a058fa8e2b42966c63e7,
    0x38bf0a6311914c462e298b0645038bd8a5e31989c462259134e62029874644a39760a61919861643e38bc0a613190ec45c229838661258ba8a609390d442e02982c65ff110c8e3b52981065fa68b78e5fd297d4442c397d8a5f019098e2d4297bc65eb116b0e5e8297996423,
    0x4710193c0304191aca5f9119286645591a0e2fe2990c645f11900e3c2198f0a63b697b8e635298d9645c]

private def r (i : ℕ) := ((codes[i / 48]?).getD 0 >>> (18 * (i % 48))) % 262144

private def value (i : ℕ) : ℕ := r i % 8192
private def gap (i : ℕ) : ℕ := r i / 8192
private abbrev Valid (k : ℕ) : Prop :=
  Row (seen value k) k (value (k+1)) (value (k+2)) (value (k+3)) (gap k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check0 : ∀ i : Fin 128, Valid (i.val + 0) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check128 : ∀ i : Fin 128, Valid (i.val + 128) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check256 : ∀ i : Fin 128, Valid (i.val + 256) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check384 : ∀ i : Fin 128, Valid (i.val + 384) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check512 : ∀ i : Fin 128, Valid (i.val + 512) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check640 : ∀ i : Fin 128, Valid (i.val + 640) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check768 : ∀ i : Fin 128, Valid (i.val + 768) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma check896 : ∀ i : Fin 128, Valid (i.val + 896) := by
  unfold Valid Row Choice exceptional quick
  decide +kernel

private lemma table :
    ∃ v w : ℕ → ℕ, v 1 = 1 ∧ v 2 = 2 ∧
    ∀ k : Fin 1024, Row (seen v k.val) k.val (v (k.val+1)) (v (k.val+2))
      (v (k.val+3)) (w k.val) := by
  refine ⟨value, gap, by decide +kernel, by decide +kernel, ?_⟩
  intro k
  change Valid k.val
  by_cases g0 : k.val < 128
  · have hi := check0 ⟨k.val - 0, by omega⟩
    change Valid (k.val - 0 + 0) at hi
    rwa [Nat.sub_add_cancel (by omega : 0 ≤ k.val)] at hi
  by_cases g128 : k.val < 256
  · have hi := check128 ⟨k.val - 128, by omega⟩
    change Valid (k.val - 128 + 128) at hi
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ k.val)] at hi
  by_cases g256 : k.val < 384
  · have hi := check256 ⟨k.val - 256, by omega⟩
    change Valid (k.val - 256 + 256) at hi
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ k.val)] at hi
  by_cases g384 : k.val < 512
  · have hi := check384 ⟨k.val - 384, by omega⟩
    change Valid (k.val - 384 + 384) at hi
    rwa [Nat.sub_add_cancel (by omega : 384 ≤ k.val)] at hi
  by_cases g512 : k.val < 640
  · have hi := check512 ⟨k.val - 512, by omega⟩
    change Valid (k.val - 512 + 512) at hi
    rwa [Nat.sub_add_cancel (by omega : 512 ≤ k.val)] at hi
  by_cases g640 : k.val < 768
  · have hi := check640 ⟨k.val - 640, by omega⟩
    change Valid (k.val - 640 + 640) at hi
    rwa [Nat.sub_add_cancel (by omega : 640 ≤ k.val)] at hi
  by_cases g768 : k.val < 896
  · have hi := check768 ⟨k.val - 768, by omega⟩
    change Valid (k.val - 768 + 768) at hi
    rwa [Nat.sub_add_cancel (by omega : 768 ≤ k.val)] at hi
  have hi := check896 ⟨k.val - 896, by omega⟩
  change Valid (k.val - 896 + 896) at hi
  rwa [Nat.sub_add_cancel (by omega : 896 ≤ k.val)] at hi

/-- Every smaller prime has occurred, with the exact exceptions for q itself. -/
theorem frontier {k : ℕ} (hk : k ≤ 1023) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ a (k+1) * a (k+2) ∧
      (∀ r : ℕ, r.Prime → r < q → r ∣ a (k+1) * a (k+2) ∧ r ∈ terms k) ∧
      (q ∉ terms k ↔ exceptional k) := by
  obtain ⟨v, w, h1, h2, rows⟩ := table
  have state (i : ℕ) (hi : i ≤ 1023) :
      a (i+1) = v (i+1) ∧ a (i+2) = v (i+2) ∧
      (∀ x, (seen v i).testBit x = true ↔ x ∈ terms i) := by
    induction i with
    | zero =>
      refine ⟨a_one.trans h1.symm, ?_, ?_⟩
      · exact (show a 2 = 2 by rfl).trans h2.symm
      · intro x
        rw [seen, terms, show (6 : ℕ) = 2^1 ||| 2^2 by decide, Nat.testBit_or,
          Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow]
        simp [eq_comm, or_comm]
    | succ i ih =>
      obtain ⟨hx, hy, hm⟩ := ih (by omega)
      have hz := advance hx hy hm (rows ⟨i, by omega⟩)
      refine ⟨hy, hz, ?_⟩
      intro x
      rw [seen, terms, Nat.testBit_or, Bool.or_eq_true, hm, Nat.testBit_two_pow,
        List.mem_cons, ← next_eq_a, hz]
      simp [eq_comm, or_comm]
  obtain ⟨hx, hy, hm⟩ := state k hk
  have hr : Row (seen v k) k (v (k+1)) (v (k+2)) (v (k+3)) (w k) :=
    rows ⟨k, by omega⟩
  obtain ⟨hq, hd, small, he, _⟩ := hr
  refine ⟨w k, hq, ?_, ?_, ?_⟩
  · rwa [hx, hy]
  · intro r hr hlt
    obtain ⟨h, hs⟩ := small ⟨r, hlt⟩ hr
    rw [hx, hy]
    exact ⟨h, (hm r).mp hs⟩
  · simpa only [← hm, Bool.not_eq_true] using he

/-- No nonprimality assumptions or assumption on the older side are needed. -/
theorem pair {k p : ℕ} (hk : k ≤ 1023) (hp : p.Prime)
    (history : ∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p))
    (cover : ∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) :
    ¬ p ∣ a (k+1) * a (k+2) ∧ exceptional k := by
  obtain ⟨q, hq, hd, hs, he⟩ := frontier hk
  have eq : p = q := by
    apply le_antisymm
    · exact le_of_not_gt fun h => hd (cover q hq h)
    · exact le_of_not_gt fun h => (lt_irrefl p) ((history p hp).mp (hs p hp h).2)
  subst q
  exact ⟨hd, he.mp (fun h => (lt_irrefl p) ((history p hp).mp h))⟩

/-- An exact birth test valid without a bound on the index. -/
theorem birthTest {k q : ℕ} (hi : ¬ (a (k+1)).Prime) (hj : ¬ (a (k+2)).Prime)
    (h : q.Prime) (hd : ¬ q ∣ a (k+1) * a (k+2))
    (hs : ∀ r, Nat.Prime r → r < q → r ∣ a (k+1) * a (k+2)) :
    ((a (k+3)).Prime ↔ q ∉ terms k) ∧ (q ∉ terms k → a (k+3) = q) := by
  have eq : sInf {p : ℕ | p.Prime ∧ ¬ p ∣ a (k+1) * a (k+2)} = q := by
    refine le_antisymm (Nat.sInf_le (s := {p : ℕ | p.Prime ∧
      ¬ p ∣ a (k+1) * a (k+2)}) ⟨h, hd⟩) ?_
    by_contra! hlt
    obtain ⟨hp, hn⟩ := fresh_prime_spec (a_pos (j:=k+1) (by omega))
      (a_pos (j:=k+2) (by omega))
    exact hn (hs _ hp hlt)
  have ha : a (k+3) = lnm (terms k) q := by
    rw [recurrence]
    simp [hi, hj, eq]
  have birth (hf : q ∉ terms k) : a (k+3) = q := by
    rw [ha]
    obtain ⟨hx, hy, _⟩ := least_novel_spec (terms k) h.pos
    exact le_antisymm (Nat.sInf_le (s := {x : ℕ | 0 < x ∧ q ∣ x ∧ x ∉ terms k})
      ⟨h.pos, dvd_refl q, hf⟩) (Nat.le_of_dvd hx hy)
  refine ⟨⟨?_, fun hf => (birth hf).symm ▸ h⟩, birth⟩
  intro hp hm
  rw [ha] at hp
  exact lnm_composite h hm hp

/-- The local obstruction is equivalent to skipping the missing prime.
This equivalence itself holds for every index. -/
theorem noSkip {k p : ℕ} (hp : p.Prime) (fresh : p ∉ terms k)
    (hi : ¬ (a (k+1)).Prime) (hj : ¬ (a (k+2)).Prime)
    (small : ∀ r, Nat.Prime r → r < p → r ∣ a (k+1) * a (k+2)) :
    (¬ p ∣ a (k+1) * a (k+2)) ↔ a (k+3) = p := by
  refine ⟨fun miss => (birthTest hi hj hp miss small).2 fresh, ?_⟩
  intro ha
  have hm := (fresh_prime_spec (a_pos (j:=k+1) (by omega))
    (a_pos (j:=k+2) (by omega)))
  let q := sInf {r : ℕ | r.Prime ∧ ¬ r ∣ a (k+1) * a (k+2)}
  have hq : q.Prime := hm.1
  have eq : a (k+3) = lnm (terms k) q := by
    rw [recurrence]
    simp [hi, hj, q]
  have hqp : q ∣ p := by
    rw [← ha, eq]
    exact (least_novel_spec _ hq.pos).2.1
  have hqp' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  rw [← hqp']
  exact hm.2

theorem births {k : ℕ} (hk : k ≤ 1023) :
    (a (k+3)).Prime ↔ ¬ (a (k+1)).Prime ∧ ¬ (a (k+2)).Prime ∧ exceptional k := by
  obtain ⟨q, hq, hd, hs, he⟩ := frontier hk
  have test (hi : ¬ (a (k+1)).Prime) (hj : ¬ (a (k+2)).Prime) :=
    (birthTest hi hj hq hd (fun p hp hlt => (hs p hp hlt).1)).1.trans he
  constructor
  · intro h
    obtain ⟨hi, hj, _⟩ := prime_birth k h
    exact ⟨hi, hj, (test hi hj).mp h⟩
  · rintro ⟨hi, hj, hk'⟩
    exact (test hi hj).mpr hk'

end OlderProduct

theorem OMA.solution : OMA.R_oeis_a367750_R1_H3_R2_H1_R1.H1 := by
  intro k p hk hp history _ _ cover hd
  exact (OlderProduct.pair (by omega : k ≤ 1023) hp history cover).1
    (dvd_mul_of_dvd_left hd _)
