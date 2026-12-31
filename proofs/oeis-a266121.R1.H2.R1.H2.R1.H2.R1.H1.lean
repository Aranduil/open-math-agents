import OMAReductions.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1

/-!
# A266121, 317 ≤ m ≤ 632

Among the first 1084 terms every number from 1 through 768 occurs,
but 769 does not. Term 1084 is the first occurrence of 510. Thus 1084 is
the shortest prefix covering 1 through 633, and even 1 through 768.

The statement is by Sudharsan Rajendiran. See Antti Karttunen's numerical
table https://oeis.org/A266121/b266121.txt and nijv's longer test (note 526074).
The packing lemmas and greedy minimality argument below adapt sturdy4days'
proof for the preceding interval (receipt 141579, file
proofs/oeis-a266121.R1.H2.R1.H2.R1.H1.lean).

Here the tested word has exactly y blocks for a proposed next term y.
Two geometric identities generate the constants for each changing length.
A local product bound suffices to prevent carries. The last check records
both a missing value and the precise first time the prefix becomes complete.
-/

namespace GreedyWindow
open OMA.S_oeis_a266121
open OMA.R_oeis_a266121_R1

private def base : ℕ := 2^24

private def ones (n : ℕ) := (2^(24*n) - 1) / (base-1)
private def ramp (n : ℕ) := (n * 2^(24*n) - base * ones n) / (base-1)
private def marks (n : ℕ) : ℕ := ones n * 2^23
private def conflicts (x n : ℕ) : ℕ :=
  let v := ones n + ramp n * x
  (v &&& (2*v)) + ones n * (2^23 - 1)

private def valid (s x y : ℕ) : Bool :=
  let z := 1 + y*x
  (Nat.ble 1 y && Nat.ble z (2^23-1) && !s.testBit (24*y+23) && Nat.beq (z &&& (2*z)) 0) &&
    Nat.beq ((s ||| conflicts x y) &&& marks y) (marks y)

private def verify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, x, _ =>
    let finalWord := s ||| 2^(24*510+23)
    valid s x 510 && Nat.beq (finalWord &&& marks 769) (marks 769) &&
      !finalWord.testBit (24*769+23)
  | k+1, s, x, w =>
    let y := w % 4096
    valid s x y && verify k (s ||| 2^(24*y+23)) y (w/4096)

private def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * 2^(24*n)

private theorem words (n : ℕ) :
    pack (fun _ => 1) n * (base - 1) + 1 = 2^(24*n) ∧
    pack id n * (base - 1) + base * pack (fun _ => 1) n = n * 2^(24*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨h, g⟩ := ih
    rw [pack, pack, Nat.mul_succ 24, pow_add, show 2^24 = base by rfl, id_eq]
    constructor
    · rw [Nat.add_mul, Nat.add_right_comm _ _ 1, h, one_mul]
      unfold base
      norm_num
      ring
    · rw [Nat.add_mul, Nat.mul_add base, Nat.add_add_add_comm, g, one_mul]
      unfold base
      norm_num
      ring

private theorem ones_eq (n : ℕ) : ones n = pack (fun _ => 1) n := by
  rw [ones, ← (words n).1, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < base-1)]

private theorem ramp_eq (n : ℕ) : ramp n = pack id n := by
  rw [ramp, ones_eq, ← (words n).2, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < base-1)]

private theorem pack_mul (f : ℕ → ℕ) (c n : ℕ) :
    pack f n * c = pack (fun i => f i * c) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, Nat.add_mul, ih]
    ac_rfl

private theorem pack_add (f g : ℕ → ℕ) (n : ℕ) :
    pack f n + pack g n = pack (fun i => f i + g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, Nat.add_mul, ← ih]
    ac_rfl

private theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^24) :
    pack f n < 2^(24*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [pack]
    calc
      _ < 2^(24*n) + f n * 2^(24*n) := Nat.add_lt_add_right hn _
      _ = (f n + 1) * 2^(24*n) := by rw [Nat.succ_mul (f n), Nat.add_comm]
      _ ≤ 2^24 * 2^(24*n) := Nat.mul_le_mul_right _ (h n (by omega))
      _ = _ := by rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem block {b p : ℕ} (hb : b < 2^p) (a i : ℕ) :
    (b + a * 2^p).testBit i =
      if i < p then b.testBit i else a.testBit (i-p) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]

private theorem pack_top {f : ℕ → ℕ} {n j : ℕ} (h : ∀ i < n, f i < 2^24) (hj : j < n) :
    (pack f n).testBit (24*j+23) = (f j).testBit 23 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i < n, f i < 2^24 := fun i hi => h i (by omega)
    rw [pack, block (pack_lt h')]
    split
    · exact ih h' (by omega)
    · rw [show j = n by omega, Nat.add_sub_cancel_left]

private theorem pack_and {f g : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f i < 2^24) (hg : ∀ i < n, g i < 2^24) :
    (pack f n &&& pack g n) = pack (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ : ∀ i < n, f i < 2^24 := fun i hi => hf i (by omega)
    have h₂ : ∀ i < n, g i < 2^24 := fun i hi => hg i (by omega)
    have h₃ : ∀ i < n, f i &&& g i < 2^24 := fun i hi => Nat.and_lt_two_pow _ (h₂ i hi)
    rw [pack, pack, pack]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, block (pack_lt h₁), block (pack_lt h₂), block (pack_lt h₃)]
    split
    · rw [← ih h₁ h₂, Nat.testBit_and]
    · rw [Nat.testBit_and]

private theorem mark_top {j n : ℕ} (hj : j < n) :
    (marks n).testBit (24*j+23) = true := by
  rw [marks, ones_eq, pack_mul, pack_top (by intro i _; decide) hj]
  rfl

private theorem clear {x j n : ℕ} (h : 1 + n*x ≤ 2^23-1) (hj : j < n)
    (hf : Fibbinary (1 + j*x)) : (conflicts x n).testBit (24*j+23) = false := by
  let f := fun i => 1 + i*x
  have low : ∀ i < n, f i < 2^23 := by
    intro i hi
    have := Nat.mul_le_mul_right x hi.le
    unfold f
    omega
  have h₁ : ∀ i < n, f i < 2^24 := fun i hi => by have := low i hi; omega
  have h₂ : ∀ i < n, f i * 2 < 2^24 := fun i hi => by have := low i hi; omega
  have h₃ : ∀ i < n, (f i &&& (f i * 2)) + 1 * (2^23-1) < 2^24 := by
    intro i hi
    have : (f i &&& (f i * 2)) < 2^23 := lt_of_le_of_lt Nat.and_le_left (low i hi)
    omega
  have e : ones n + ramp n * x = pack f n := by
    rw [ones_eq, ramp_eq, pack_mul, pack_add]
    rfl
  unfold conflicts
  dsimp only
  rw [e, Nat.mul_comm 2, pack_mul, pack_and h₁ h₂, ones_eq, pack_mul, pack_add, pack_top h₃ hj]
  rw [Nat.mul_comm _ 2, show (f j &&& (2 * f j)) = 0 from hf]
  rfl

private def Aligned (k s x : ℕ) : Prop :=
  (terms k).headD 0 = x ∧
  ∀ i, 0 < i → (s.testBit (24*i+23) = true ↔ i ∈ terms k)

private theorem advance {s k x y : ℕ} (ha : Aligned k s x)
    (h : valid s x y = true) : Aligned (k+1) (s ||| 2^(24*y+23)) y := by
  obtain ⟨hx, used⟩ := ha
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hy', bound⟩, free⟩, fib⟩, lower⟩ := h
  have eligible : 0 < y ∧ y ∉ terms k ∧ Fibbinary (1 + y * (terms k).headD 0) := by
    rw [hx]
    refine ⟨hy', ?_, fib⟩
    intro hm
    have := (used y hy').mpr hm
    rw [free] at this
    contradiction
  have eq : OMA.S_oeis_a266121.next (terms k) = y := by
    unfold OMA.S_oeis_a266121.next
    refine le_antisymm (Nat.sInf_le eligible) (le_csInf ⟨y,eligible⟩ ?_)
    rintro j ⟨hj, hu, hf⟩
    by_contra! hlt
    rw [hx] at hf
    apply hu
    apply (used j hj).mp
    have hit := congrArg (fun t : ℕ => t.testBit (24*j+23)) lower
    simpa only [Nat.testBit_and, Nat.testBit_or, mark_top hlt,
      clear bound hlt hf, Bool.or_false, Bool.and_true] using hit
  unfold Aligned
  rw [terms, eq]
  refine ⟨rfl, ?_⟩
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    used i hi, List.mem_cons, or_comm, show 24*y+23 = 24*i+23 ↔ i = y by omega]

private theorem initial : Aligned 0 (2^23 ||| 2^47) 1 := by
  refine ⟨rfl, ?_⟩
  intro i hi
  change ((2:ℕ)^23 ||| 2^47).testBit (24*i+23) = true ↔ i ∈ [1]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, List.mem_singleton]
  omega

private theorem window {r k s x w : ℕ} (ha : Aligned k s x)
    (h : verify r s x w = true) :
    (∀ j, 1 ≤ j → j ≤ 768 → j ∈ terms (k+r+1)) ∧
    510 ∉ terms (k+r) ∧ 769 ∉ terms (k+r+1) := by
  induction r generalizing s k x w with
  | zero =>
    rw [verify, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨last, all⟩, miss⟩ := h
    have done := advance ha last
    rw [Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hb
      have hit := congrArg (fun t : ℕ => t.testBit (24*j+23)) all
      apply (done.2 j hj).mp
      simpa only [Nat.testBit_and, mark_top (show j < 769 by omega), Bool.and_true] using hit
    · simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at last
      intro hm
      have := (ha.2 510 (by decide)).mpr hm
      rw [last.1.1.2] at this
      contradiction
    · intro hm
      have := (done.2 769 (by decide)).mpr hm
      rw [miss] at this
      contradiction
  | succ r ih =>
    rw [verify, Bool.and_eq_true] at h
    rw [show k + (r+1) = k+1+r by omega]
    exact ih (advance ha h.1) h.2

private theorem seen {m k : ℕ} :
    m ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k+1 ∧ a n = m := by
  constructor
  · intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
    have hk : i < k+1 := by simpa only [List.length_reverse, terms_length] using hi
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [a_eq (N := k+1) (by omega) (by omega), terms, List.reverse_cons,
      Nat.add_sub_cancel, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨n, hn, hn', rfl⟩
    have hi : n-1 < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]
      omega
    rw [a_eq hn hn', terms, List.reverse_cons, List.getD_append _ _ _ _ hi,
      List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem hi)

private def tape : ℕ := 0x4ae3fc4573b14613a84883c14483bd4533d54b73d943146f39d4803b245a3d44443c846242a41a40a40840241041140f4f833c51f65c50e42e4ce3c64464d635e30e6984db3534d53934913814c13614d436226a4403c54543d14773994743b54ad3a346b4c944940740947b3a546d3bb5732fd37530b30d3634bb73047647e4bc3d64303db4293e841d4243ed41440d4034054042823a44683a94643b44753974873899573ff4014813914a33eb41848638e49840e40640c4363e053f3193674cc35732533b32328d3ef43c3cf21f3d74703de42c4d336c4b338548d38d48338c48c3862464b037c52c3263382d739c4783a72814203f12513904923824903fa52a31a2f23922fa3722b235a3123423283413443152c52fb2bd3b345c3ae22e3f043b3cd44b3bc48e4663b64a644e3b849c3874b936b26d3503052a73cc4383ee4be39647c3b74603ac45e3f842b3d84563ec4263dc4473c045b3ad24346c3a62364c036e26e34c4ee34e32e55c2fe2de3b04583af4b137930936427237a2523844a53732a133f3212a330c34b4f033e3163062dc3072cf3512c135f2614503ba22a40024a3882d53473372e72f536d26b36028b3292ef2ed2c330335527d3482d22f42e82dd32b33d27f3704f73392a936925b22d2252232753c42aa3042c22ea2ca2e22c82e42f12b92f72bf31f29d38b26937425d3a023526335c2b33332db2d32d82d639e4b63662a633627e35828c32c2863462c62ee2be2f83772e92c72e52c43592b12f92b73002b633028e1ae2b82f331b2993342ad2ff2af2fc2bc31c2931f329b3132a53082a41fd2943352843712591bb2f037e25e38029e31e19e2ce2e62f62cc2e01be29631829c3172973272b531429a3202901fa2a831d29f30f2cd2df2e12c92eb32d28f19129138f24123f39f23720c20620e27837824f22f1fc2b01de2c02ec2cb2e32d12d92d02da2d438a25a3682652172671b828333128832a28a3402791bf1813542711b127334527435d2641e922b21b1f825c2271dc24e39823b1cc29818e1a627021e26c1df23925f10f27c1b625837b24d1cb29518d2a03102a230a2ba1922923f221a20a23a2141ed2681b92b41da2321f22241e823d1d32551f721c1ef23c23e1d822c1f62560fe2ae1863562661ac2bb17d17317b1cd24b1fb2891f92311d723820f21121327b1a52871971a72771d52531bd2501f421520d20320520428519d13f21d20b2191f121021227a1d22342451c724c2072092471e52331db2291eb2181ee2261ec2162761d62301e726f1e12211e313b1bc2ab1832ac1ff2012082022221ea2201e22421ca2541ba12a2281dd15d1851871af1611d42441c41252001411cf2491c12481c214a19a2801d111f1d92401c817a17419919b1531b32601b71371a915b1f011e1ce16e17e1b018f14f1891a11631751651a01691e42621b213a1a81621a21441b51771791c916b16c1961461c614e18c14b1931511881550fd1481d011d12f0fc1171f512b0fb15918b14c1981471c51271c01260e617616017815e0f615817f15719c1660ce17016716f17116417216816d19415a18a18218416a0c21521a41420d219014d1a31430cb1951451ad1341190f91310d91391ab1330e51231c312d1b41320da14010d10310511b1e01361160ec13e0dc0c61800b60f015f17c15c1e610e10610c0f71350f311313d0d31381071091200ed1280fa1500ca1aa09a10a11a0f21220ea0a21041110f11210e30b50e80ba0b20d01540c10df0991100f51141152570ff1011290eb11810b0f812e07e1560de12c0db1300d809e0d613c19f0a10e908f0e711c0ef0b10d10510d71490c90cf09f0dd09508d0830851081021120f408908709c0ee08e08608c0770b70b90b40cd0a50c70550c40aa07a0a80c50a70cc0ae0be0b80b30bd0bb0bc0af0bf0ad06b0a30650d50c30ab07b04d0e41240e10940e204a10008a0880820a00d409d08b0780b005e0e009307309107105307d0a40c80a906106f0ac07f08108404208009207404907904404504309b06d0630c006e09806c04f0700a606605606002e05c06706905905f05707c09603e05807604604e03c04704c03602603809703f04109003a04807205a06a06202a06803205206402903905b05d07504b03b02302504002205003503302b03d05403103701503402d02f01d02401202002101f02c01e01603001701901b01301c02700f01102801a00a01001400d00b01800e00600c007009008002004005003

private theorem replay : verify 1082 (2^23 ||| 2^47) 1 tape = true := by decide +kernel

theorem covered {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ 768) :
    ∃ n, 1 ≤ n ∧ n ≤ 1084 ∧ a n = m :=
  seen.mp ((window initial replay).1 m lo hi)

theorem first_510 : IsLeast {n | 1 ≤ n ∧ a n = 510} 1084 := by
  have early : ∀ i, 1 ≤ i → a i = 510 → 1084 ≤ i := by
    intro i hi he
    by_contra! h
    exact (window initial replay).2.1 (seen.mpr ⟨i, hi, by omega, he⟩)
  obtain ⟨n, hn, hn', eq⟩ := covered (m := 510) (by decide) (by decide)
  have : n = 1084 := le_antisymm hn' (early n hn eq)
  subst n
  exact ⟨⟨hn, eq⟩, fun i h => early i h.1 h.2⟩

theorem missing_769 {i : ℕ} (hi : 1 ≤ i) (hu : i ≤ 1084) : a i ≠ 769 :=
  fun h => (window initial replay).2.2 (seen.mpr ⟨i, hi, hu, h⟩)

end GreedyWindow

theorem OMA.solution : OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m _ hm _
  obtain ⟨n, hn, _, he⟩ := GreedyWindow.covered (m := m+1) (by omega) (by omega)
  exact ⟨n, hn, he⟩
