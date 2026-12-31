import OMAReductions.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1_H2_R1

/-!
# A block estimate for the first missing prime in A367750

Once the primes below 19 have occurred, count the vacant multiples up to
3100 for each prime through 19. Each transition spends at most one vacancy
per count. While all counts stay positive, the least-unused branches are
bounded by 3100. The forced-product branch can exceed this, but has a
second factor of 19 which can be cancelled in the covering test.

We check the history only through terms 1152 (ending with a 1154).
The estimate then gives both first-gap exclusions through k = 1252.
-/

open OMA.S_oeis_a367750 OMA.R_oeis_a367750_R1_H3_R2

namespace PrimeWindow

private def vacant (used : ℕ → Bool) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => vacant used p n + if used (p*(n+1)) then 0 else 1

private def stock (l : List ℕ) (p : ℕ) : ℕ :=
  vacant (fun x => decide (x ∈ l)) p (3100 / p)

private def leftIn (l : List ℕ) (p n : ℕ) : ℕ :=
  vacant (fun x => decide (x ∈ l)) p n

private lemma left_step (l : List ℕ) (p n : ℕ) :
    leftIn l p (n+1) = leftIn l p n + if p*(n+1) ∈ l then 0 else 1 := by
  simp only [leftIn, vacant, decide_eq_true_eq]

-- The effect of adjoining one term, uniformly in the prime.
private lemma spend (l : List ℕ) (p z : ℕ) (hp : 0 < p) (n : ℕ) :
    leftIn (z :: l) p n ≤ leftIn l p n ∧
    leftIn l p n ≤ leftIn (z :: l) p n + 1 ∧
    (p*n < z → leftIn (z :: l) p n = leftIn l p n) := by
  induction n with
  | zero => simp [leftIn, vacant]
  | succ n ih =>
    have h : p*n < p*(n+1) := Nat.mul_lt_mul_of_pos_left (by omega) hp
    simp only [left_step, List.mem_cons]
    by_cases e : p*(n+1) = z
    · have prev := ih.2.2 (by omega)
      simp only [e, true_or, if_true]
      split <;> omega
    · simp only [e, false_or]
      have hu := ih.2.2
      split <;> omega

private lemma lower_stock (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) :
    stock (terms j) p ≤ stock (terms i) p ∧
    stock (terms i) p + i ≤ stock (terms j) p + j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j _ ih =>
    have hstep : stock (terms (j+1)) p ≤ stock (terms j) p ∧
        stock (terms j) p ≤ stock (terms (j+1)) p + 1 := by
      rw [terms]
      have h' := spend (terms j) p (next (terms j)) hp (3100/p)
      exact ⟨h'.1, h'.2.1⟩
    omega

private lemma available (l : List ℕ) {p : ℕ} (hp : 0 < p) (n : ℕ)
    (h : 0 < leftIn l p n) : lnm l p ≤ p*n := by
  induction n with
  | zero => simp [leftIn, vacant] at h
  | succ n ih =>
    rw [left_step] at h
    split at h
    · exact (ih (by omega)).trans (Nat.mul_le_mul_left p (Nat.le_succ _))
    · rename_i hz
      apply Nat.sInf_le (s := {x : ℕ | 0 < x ∧ p ∣ x ∧ x ∉ l})
      exact ⟨by positivity, dvd_mul_right _ _, hz⟩

private def light (x : ℕ) : Prop :=
  x ≤ 3100 ∨ ∃ t : ℕ, t ≤ 163 ∧ x = 361*t

private def guarded (x : ℕ) : Prop :=
  light x ∧ (x.Prime → x = 19)

private lemma forced {y : ℕ} (h : y ≤ 3100) (hd : 19 ∣ y) (hy : 0 < y) :
    guarded (19*y) := by
  refine ⟨Or.inr ?_, fun hp => (forced_composite (by decide : Nat.Prime 19) hy hd hp).elim⟩
  obtain ⟨t, rfl⟩ := hd
  exact ⟨t, by omega, by ring⟩

-- 19# = 9699690, 17# = 510510. In the exceptional product
-- we remove all the explicit factors of 19 before comparing sizes.
private lemma noCover {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (u : light x) (v : light y) : ¬ (∀ r : ℕ, r.Prime → r ≤ 19 → r ∣ x*y) := by
  intro hall
  have small : 510510 ∣ x*y := by
    have d2 := hall 2 (by decide) (by decide)
    have d3 := hall 3 (by decide) (by decide)
    have e3 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd d2 d3
    have d5 := hall 5 (by decide) (by decide)
    have e5 := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd e3 d5
    have d7 := hall 7 (by decide) (by decide)
    have e7 := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd e5 d7
    have d11 := hall 11 (by decide) (by decide)
    have e11 := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd e7 d11
    have d13 := hall 13 (by decide) (by decide)
    have e13 := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd e11 d13
    have d17 := hall 17 (by decide) (by decide)
    have e17 := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd e13 d17
    exact e17
  have big : 9699690 ∣ x*y :=
    (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd small
      (hall 19 (by decide) (by decide))
  have cp : Nat.Coprime 510510 361 := by decide
  rcases u with ux | ⟨s,hs,rfl⟩ <;> rcases v with vy | ⟨t,ht,rfl⟩
  · have lo := Nat.le_of_dvd (Nat.mul_pos hx hy) big
    have hi := Nat.mul_le_mul ux vy
    omega
  · rw [show x * (361*t) = 361*(x*t) by ring] at small
    have lo := Nat.le_of_dvd (Nat.mul_pos hx (by omega : 0 < t)) (cp.dvd_of_dvd_mul_left small)
    have hi := Nat.mul_le_mul ux ht
    omega
  · rw [Nat.mul_assoc] at small
    have lo := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < s) hy) (cp.dvd_of_dvd_mul_left small)
    have hi := Nat.mul_le_mul hs vy
    omega
  · rw [show 361*s*(361*t) = 361*(361*(s*t)) by ring] at small
    have lo := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < s) (by omega : 0 < t))
      (cp.dvd_of_dvd_mul_left (cp.dvd_of_dvd_mul_left small))
    have hi := Nat.mul_le_mul hs ht
    omega

private def stable (k : ℕ) : Prop :=
  guarded (a (k+1)) ∧ guarded (a (k+2)) ∧ ((a (k+1)).Prime → a (k+2) ≤ 3100)

private lemma preserve {k : ℕ} (h : stable k)
    (seenSmall : ∀ p : ℕ, p.Prime → p < 19 → p ∈ terms k)
    (free : ∀ p : ℕ, p.Prime → p ≤ 19 → 0 < stock (terms k) p) :
    stable (k+1) := by
  obtain ⟨u,v,w⟩ := h
  have hx := a_pos (show 1 ≤ k+1 by omega)
  have hy := a_pos (show 1 ≤ k+2 by omega)
  have bound (p : ℕ) (hp : p.Prime) (h19 : p ≤ 19) :
      guarded (lnm (terms k) p) ∧ ((a (k+2)).Prime → lnm (terms k) p ≤ 3100) := by
    have hb : lnm (terms k) p ≤ 3100 :=
      (available _ hp.pos (3100 / p) (free p hp h19)).trans (Nat.mul_div_le 3100 p)
    refine ⟨⟨Or.inl hb, ?_⟩, fun _ => hb⟩
    intro hz
    have eq := (Nat.prime_dvd_prime_iff_eq hp hz).mp (least_novel_spec (terms k) hp.pos).2.1
    rw [← eq]
    exact h19.eq_of_not_lt (fun hlt => lnm_composite hp (seenSmall p hp hlt) hz)
  refine ⟨v, ?_⟩
  change guarded (a (k+3)) ∧ ((a (k+2)).Prime → a (k+3) ≤ 3100)
  rw [recurrence]
  dsimp only
  split
  · rename_i h
    split
    · rename_i hd
      have eq := u.2 h.1
      rw [eq] at hd ⊢
      exact ⟨forced (w h.1) hd hy, fun ht => (h.2 ht).elim⟩
    · exact bound _ h.1 (u.2 h.1).le
  · split
    · rename_i h
      rw [if_neg (prime_guard k h.1).2]
      exact bound _ h.1 (v.2 h.1).le
    · apply bound _ (fresh_prime_spec hx hy).1
      by_contra! hg
      apply noCover hx hy u.1 v.1
      intro r hr hle
      by_contra hn
      have ht := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬ q ∣ a (k+1) * a (k+2)})
        (show r ∈ {q : ℕ | q.Prime ∧ ¬ q ∣ a (k+1) * a (k+2)} from ⟨hr,hn⟩)
      exact hg.not_ge (ht.trans hle)

-- For every anchor b, the minimum stock certifies that many further
-- transitions. The same bound applies retrospectively back to the seed.
private theorem block {s b m : ℕ} (hm : 0 < m) (start : stable s)
    (prior : ∀ r : ℕ, r.Prime → r < 19 → r ∈ terms s)
    (reserve : ∀ r : ℕ, r.Prime → r ≤ 19 → m ≤ stock (terms b) r)
    (k : ℕ) (lo : s ≤ k) (hi : k ≤ b + m) :
    ¬ (∀ r : ℕ, r.Prime → r ≤ 19 → r ∣ a (k+1) * a (k+2)) := by
  have run : stable k := by
    induction k, lo using Nat.le_induction with
    | base => exact start
    | succ k hk ih =>
      apply preserve (ih (by omega))
      · intro r hr h
        obtain ⟨j,h1,h2,h3⟩ := mem_terms_iff.mp (prior r hr h)
        exact mem_terms_iff.mpr ⟨j,h1,by omega,h3⟩
      · intro r hr h
        have hu := reserve r hr h
        rcases le_total k b with e | e
        · have he := (lower_stock r hr.pos e).1
          omega
        · have he := (lower_stock r hr.pos e).2
          omega
  exact noCover (a_pos (by omega)) (a_pos (by omega)) run.1.1 run.2.1.1

-- The prefix verifier adapts the bit masks and least-multiple proof in
-- https://github.com/lefttosolve2/open-math-agents/blob/4214bf9e9f73859b260fa4236e7d70f20c16e266/proofs/oeis-a367750.R1.H3.R2.H2.R1.H2.R1.H1.lean
-- and its predecessor https://github.com/lefttosolve2/open-math-agents/pull/386795
-- Values proposed by Michael De Vlieger's https://oeis.org/A367750/b367750.txt
-- are checked below against the defining recurrence.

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

private abbrev Row (M x y z q : ℕ) : Prop :=
  q.Prime ∧ ¬ q ∣ x*y ∧
  (∀ r : Fin q, r.val.Prime → r.val ∣ x*y) ∧
  (if quick x ∧ ¬ quick y then (if x ∣ y then x*y = z else Choice M x z)
   else if quick y ∧ ¬ quick x then (if y ∣ x then x*y = z else Choice M y z)
   else Choice M q z)

private lemma advance {k : ℕ} {v : ℕ → ℕ} {q : ℕ}
    (hx : a (k+1) = v (k+1)) (hy : a (k+2) = v (k+2))
    (mask : ∀ x, (seen v k).testBit x = true ↔ x ∈ terms k)
    (hr : Row (seen v k) (v (k+1)) (v (k+2)) (v (k+3)) q) :
    a (k+3) = v (k+3) := by
  obtain ⟨hq, hd, small, step⟩ := hr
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
    exact hn (small ⟨_, h⟩ hs)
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
    0x399d0a67c19224e31a299dc614311998a67289218e61a299b4648058c50a65f191f4466838c38660f2998c4658591e8a65e38c2864772996443dc19944a65468c20e4712993c4304191aca5f9119286645591a0e2fe2990c645f11900e3c2198f0a63b697b8e635298d9645c,
    0x19b0444c829b08e64619ae8a6bd592f0e6ac29ae064b938d30a40319acc463069a94a6ae592d8e34a29aa464b311a78a6a4192a8e34629a5c669f10ce0e4a729a24469a19278e33229a54649b10ca0a18719894469088c89649529a2c46821923ca68638c70667b29a04448c,
    0x193f8e37629c34669311c00a708593e0e36e29c0c64f511bc8a6fe193c8e42a29a2066f968da964ef29bac46f4193a4e36829bbc667d11b90a6ea5938ce36229b9466dd11380a6e038d7866cf29b6c44da3999ca6d619351635829b4464d111970a6c819b3164cb38d40a6c7,
    0x450411c1ca712]

private def r (i : ℕ) := ((codes[i / 48]?).getD 0 >>> (18 * (i % 48))) % 262144

private def value (i : ℕ) : ℕ := r i % 8192
private def gap (i : ℕ) : ℕ := r i / 8192
private abbrev Valid (k : ℕ) : Prop :=
  Row (seen value k) (value (k+1)) (value (k+2)) (value (k+3)) (gap k)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check0 : ∀ i : Fin 128, Valid (i.val + 0) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check128 : ∀ i : Fin 128, Valid (i.val + 128) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check256 : ∀ i : Fin 128, Valid (i.val + 256) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check384 : ∀ i : Fin 128, Valid (i.val + 384) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check512 : ∀ i : Fin 128, Valid (i.val + 512) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check640 : ∀ i : Fin 128, Valid (i.val + 640) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check768 : ∀ i : Fin 128, Valid (i.val + 768) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check896 : ∀ i : Fin 128, Valid (i.val + 896) := by
  unfold Valid Row Choice quick
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma check1024 : ∀ i : Fin 128, Valid (i.val + 1024) := by
  unfold Valid Row Choice quick
  decide +kernel

private lemma rows (k : ℕ) (hk : k < 1152) : Valid k := by
  by_cases h0 : k < 128
  · have hi := check0 ⟨k - 0, by omega⟩
    change Valid (k - 0 + 0) at hi
    rwa [Nat.sub_add_cancel (by omega : 0 ≤ k)] at hi
  by_cases h128 : k < 256
  · have hi := check128 ⟨k - 128, by omega⟩
    change Valid (k - 128 + 128) at hi
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ k)] at hi
  by_cases h256 : k < 384
  · have hi := check256 ⟨k - 256, by omega⟩
    change Valid (k - 256 + 256) at hi
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ k)] at hi
  by_cases h384 : k < 512
  · have hi := check384 ⟨k - 384, by omega⟩
    change Valid (k - 384 + 384) at hi
    rwa [Nat.sub_add_cancel (by omega : 384 ≤ k)] at hi
  by_cases h512 : k < 640
  · have hi := check512 ⟨k - 512, by omega⟩
    change Valid (k - 512 + 512) at hi
    rwa [Nat.sub_add_cancel (by omega : 512 ≤ k)] at hi
  by_cases h640 : k < 768
  · have hi := check640 ⟨k - 640, by omega⟩
    change Valid (k - 640 + 640) at hi
    rwa [Nat.sub_add_cancel (by omega : 640 ≤ k)] at hi
  by_cases h768 : k < 896
  · have hi := check768 ⟨k - 768, by omega⟩
    change Valid (k - 768 + 768) at hi
    rwa [Nat.sub_add_cancel (by omega : 768 ≤ k)] at hi
  by_cases h896 : k < 1024
  · have hi := check896 ⟨k - 896, by omega⟩
    change Valid (k - 896 + 896) at hi
    rwa [Nat.sub_add_cancel (by omega : 896 ≤ k)] at hi
  have hi := check1024 ⟨k - 1024, by omega⟩
  change Valid (k - 1024 + 1024) at hi
  rwa [Nat.sub_add_cancel (by omega : 1024 ≤ k)] at hi

private lemma state (v w : ℕ → ℕ) (h1 : v 1 = 1) (h2 : v 2 = 2)
    (steps : ∀ k : ℕ, k < 1152 → Row (seen v k) (v (k+1)) (v (k+2)) (v (k+3)) (w k))
    (i : ℕ) (hi : i ≤ 1152) :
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
    have hz := advance hx hy hm (steps i hi)
    refine ⟨hy, hz, ?_⟩
    intro x
    rw [seen, terms, Nat.testBit_or, Bool.or_eq_true, hm, Nat.testBit_two_pow,
      List.mem_cons, ← next_eq_a, hz]
    simp [eq_comm, or_comm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma dataChecked :
    value 1 = 1 ∧ value 2 = 2 ∧ value 601 = 663 ∧ value 602 = 940 ∧
    (∀ p : Fin 19, p.val.Prime → (seen value 600).testBit p.val = true) ∧
    ∀ p : Fin 20, p.val.Prime →
      100 ≤ vacant (seen value 1152).testBit p.val (3100 / p.val) := by
  decide +kernel

private theorem anchor :
    a 601 = 663 ∧ a 602 = 940 ∧
    (∀ p : ℕ, p.Prime → p < 19 → p ∈ terms 600) ∧
    ∀ p : ℕ, p.Prime → p ≤ 19 → 100 ≤ stock (terms 1152) p := by
  obtain ⟨h1,h2,h3,h4,prior,free⟩ := dataChecked
  have hs := state value gap h1 h2 rows
  obtain ⟨u,v,m⟩ := hs 600 (by decide)
  refine ⟨u.trans h3, v.trans h4, fun p hp h => (m p).mp (prior ⟨p,h⟩ hp), ?_⟩
  intro p hp h
  have hw : (seen value 1152).testBit = fun x => decide (x ∈ terms 1152) := by
    funext x
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact (hs 1152 le_rfl).2.2 x)
  unfold stock
  rw [← hw]
  exact free ⟨p, by omega⟩ hp

/-- Both terms avoid the first missing prime when the pair covers all
smaller primes. This does not require the non-primality assumptions. -/
theorem exclude (k p : ℕ) (lo : 600 ≤ k) (hi : k ≤ 1252) (hp : p.Prime)
    (history : ∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p))
    (cover : ∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) :
    ¬ p ∣ a (k+1) * a (k+2) := by
  obtain ⟨hx,hy,hsmall,hroom⟩ := anchor
  have start : stable 600 := by
    change guarded (a 601) ∧ guarded (a 602) ∧ ((a 601).Prime → a 602 ≤ 3100)
    rw [hx,hy]
    exact ⟨⟨Or.inl (by decide), fun h => ((by rw [← quick_iff]; decide +kernel : ¬ Nat.Prime 663) h).elim⟩,
      ⟨Or.inl (by decide), fun h => ((by rw [← quick_iff]; decide +kernel : ¬ Nat.Prime 940) h).elim⟩,
      fun _ => by decide⟩
  have ge : 19 ≤ p := by
    by_contra! h
    obtain ⟨j,h1,h2,h3⟩ := mem_terms_iff.mp (hsmall p hp h)
    exact (lt_irrefl p) ((history p hp).mp (mem_terms_iff.mpr ⟨j,h1,by omega,h3⟩))
  intro hd
  apply block (by decide : 0 < 100) start hsmall hroom k lo hi
  intro r hr h
  rcases (h.trans ge).eq_or_lt with e | e
  · exact e.symm ▸ hd
  · exact cover r hr e

end PrimeWindow

theorem OMA.solution : OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k p lo hi hp history _ _ cover _ hd
  exact PrimeWindow.exclude k p lo.le (by omega) hp history cover (dvd_mul_of_dvd_right hd _)
