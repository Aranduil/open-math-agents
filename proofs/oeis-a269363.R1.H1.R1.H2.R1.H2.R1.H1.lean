import OMAReductions.R_oeis_a269363_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a269363.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (Lean proof)
-- Credit: @walterreade (interval split)
-- Source: https://lefttosolve.com/r/179286
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/reductions/oeis-a269363.R1.H1.R1.H2.R1.H2.R1.lean
-- Credit: Sudharsan Rajendiran (statement), @perturbedmuffin (R1)
-- Source: https://oeis.org/A269363
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/121781
-- Credit: @benfavre (the 301 to 600 verifier adapted here)
-- Source: https://lefttosolve.com/r/176713
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/proofs/oeis-a269363.R1.H1.R1.H2.R1.H1.lean
-- Credit: @sturdy4days (original checker through 300)
-- Source: https://lefttosolve.com/r/141601
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/proofs/oeis-a269363.R1.H1.R1.H1.lean
-- Credit: Antti Karttunen (table cited by the earlier proof)
-- Source: https://oeis.org/A269363/b269363.txt

/- The first 896 terms of the greedy sequence include all 150 required
values. We regenerated the prefix from 3. Its maximum is 2643. Following
the earlier two proofs we store terms in 12-bit slots, checking all smaller
candidates in parallel with a 26-bit lane per product. -/

namespace Greedy269363
open OMA.S_oeis_a269363

private def digits : ℕ := 0x48f8d873f8de7388f072b8ef72c91370e92670796e6ce9806dc5536db96b70392b6fc936713a5363368e50f6705a35e756f6bb9966be61b6165ec6cc96c6cb4de78044f9c06af9ac69e9b66a64e66f39936b64cb6f049e49c7004a66e661769f65b67f62b6836575ae67366764668c58660762754f60e6b74c76b35fb5666b89df67c5176665ab5bc65667e51b6ac4cf6ab4f36ec5ef61c56764c56c6605b35d658360c56363052c63e54b64352363b69661357b5f059b5e657369c5875cc59367750765e51c6864eb6c35f758e5c35ee57c63653f7b08667a74334d36e054761854667650b65f51f65c53362e53862f5d863f5775dc58c5cb59f5b859c5e357064752f63c54e6d74b37e740f5166535b75c75985d75a75af5bf5eb57e63753e61e53c61f53b62c53069b60f5785e057f5df58f5ce5f35975c05be59e5b65a65b05ac5bb5965c658b5d35805de57660b54c62653762356e60356b60655b60055c5fc55f5f65605f855e5fe5585ff5573fe4ab1ff9573ff55666f4ff66b50366350666c52663852764f51e6a74e36f74c36c04c036e4dc6984db3534f774e48e3ce4374bf6bf4ef40e41750c65851842e45f43c4be47f4bc39e4b63d34874a73e34234d634f4e06c64bb3634c63764fc33e4f034b4df38b49b49f3b74533f744c4b73674cc39350e66e5133f34974a33eb41852b3f84ae3fc4af36b4fe33b32354330e3734ce3c64463fb4963b647c47e39748c3864d83834b83df4774273ee41346c3a646e41f40b41e3e741c3e641b3f04363e042c3de4703d743e4d73c744e42f3f642b3d843f4f637c4b037b4ac38f48b3be44b3bc47639849840740340640c4163ef43b3cc4383cf45e3bb46f39c4783d64303db46b3a34673b34563ec4263dc4473c045b3cb4433c348638e49338730635c2c73b84633ae45c3bf4fb3ab4663a747339b48338c2d73383262e63ac4603b04583af47b3962ef2bb3582fe35b32b53631336c4f833c2a731e2f83774ee34e3072a63664e73473372e733352e3272b332e2df2cf2db2eb2cc2e03302d62d82d32f32b830c2f72bf36028b35f28f32f28e3432c33032b63002e32dc2ce2de2cb2ec2c02f630b2bc2fc2af2ff2b737028333627e37827635e2fb2b031829631f29731729c3462861a32c62ee2be31b29e30f29f33f27734c26e38024e4571fe2ac37e25e23f39f2372631bb2f037f26f20f27035726635626c21e27c19e32c28c1f72532271dc27f36f27b1be29b31629831c2931f320e27321b1f825c21f20b23e1cb2601b718e2ae1fc2570ff2ab1831ae2672172871971a727820720320620c2431c724c1cc23b1de2472331db24b1fb2261e621c1ef2161ec22b1f62131ee2181eb25b1cf23c1e72231e32461c62560fe22f1d62301d822c1df22e1d72381ce24f1bc2581b61531b317b17319c18f14f1f02361d311b1e026b1af1871b82a31861ab1331ac1461961431b015f17716318015b19314b18c14e1981470d715c17c18b14c19b13f19f13c1c016f16716e17e15e1781bf12f11e11f25f10f13e0df1701660ce15717f16c16b1761601a61370d313810710310610b0f61130f310e0f710c1361c31230e312b07f1580ef11c0ee1270e61260fb1160ec1180eb13b0de12c0db1560c30d81300dc0c60a70cc0a60c70bc0bb0b00be0ae0f812e0fc11707e0ac0bf0b70e708f07c09703f0ab0cf09f06e0630c00b60cb0a30d609e06f09607b0af05e0e00930730b80b306705c05f06c09808709c0f009b08608308e07708c07608b07805b06606b04f07004e04604304703c05606003704c03605802f03805303305703e04b01f02c03b02302701e02b03002e01701c02601b01300e01801600f00b00c007006

private def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * 2^(26*n)

private def ones := pack (fun _ => 1) 4096
private def indices := pack id 4096
private def selectBits (y : ℕ) := (ones * 2^25) % 2^(26*y)

private def rejectBits (x : ℕ) : ℕ :=
  let v := indices * x
  (v &&& (2*v)) + ones * (2^25 - 1)

private def valid (s x y : ℕ) : Bool :=
  let z := x*y
  (Nat.ble 1 y && !s.testBit (26*y+25) && Nat.beq (z &&& (2*z)) 0) &&
    Nat.beq ((s ||| rejectBits x) &&& selectBits y) (selectBits y)

private def required := pack (fun j => if j % 4 = 3 then 2^25 else 0) 1201

private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, _, _ => Nat.beq (s &&& required) required
  | k+1, s, x, w =>
    let y := w % 4096
    valid s x y && check k (s ||| 2^(26*y+25)) y (w/4096)

private theorem fib_iff (z : ℕ) : IsFibbinary z ↔ (z &&& (2*z)) = 0 := by
  have shift (i : ℕ) : (2*z).testBit (i+1) = z.testBit i := by
    rw [Nat.testBit_succ, show 2*z/2 = z by omega]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [shift]
      by_cases e : z.testBit i = true
      · have e' : z.testBit (i+1) ≠ true := fun h' => h i ⟨e,h'⟩
        simp only [Bool.not_eq_true] at e'
        rw [e']
        rfl
      · simp only [Bool.not_eq_true] at e
        rw [e, Bool.and_false]
  · intro h i he
    have p := congrArg (fun t : ℕ => t.testBit (i+1)) h
    rw [Nat.testBit_and, shift, he.1, he.2, Nat.zero_testBit] at p
    contradiction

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

private theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^26) :
    pack f n < 2^(26*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [pack]
    calc
      _ < 2^(26*n) + f n * 2^(26*n) := Nat.add_lt_add_right hn _
      _ = (f n + 1) * 2^(26*n) := by rw [Nat.succ_mul (f n), Nat.add_comm]
      _ ≤ 2^26 * 2^(26*n) := Nat.mul_le_mul_right _ (h n (by omega))
      _ = _ := by rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem block {b p : ℕ} (hb : b < 2^p) (a i : ℕ) :
    (b + a * 2^p).testBit i =
      if i < p then b.testBit i else a.testBit (i-p) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]

private theorem pack_top {f : ℕ → ℕ} {n j : ℕ} (h : ∀ i < n, f i < 2^26) (hj : j < n) :
    (pack f n).testBit (26*j+25) = (f j).testBit 25 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i < n, f i < 2^26 := fun i hi => h i (by omega)
    rw [pack, block (pack_lt h')]
    split
    · exact ih h' (by omega)
    · rw [show j = n by omega, Nat.add_sub_cancel_left]

private theorem pack_and {f g : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f i < 2^26) (hg : ∀ i < n, g i < 2^26) :
    (pack f n &&& pack g n) = pack (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ : ∀ i < n, f i < 2^26 := fun i hi => hf i (by omega)
    have h₂ : ∀ i < n, g i < 2^26 := fun i hi => hg i (by omega)
    have h₃ : ∀ i < n, f i &&& g i < 2^26 := fun i hi => Nat.and_lt_two_pow _ (h₂ i hi)
    rw [pack, pack, pack]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, block (pack_lt h₁), block (pack_lt h₂), block (pack_lt h₃)]
    split
    · rw [← ih h₁ h₂, Nat.testBit_and]
    · rw [Nat.testBit_and]

private theorem select_top {j y : ℕ} (hj : j < y) (hy : y ≤ 4096) :
    (selectBits y).testBit (26*j+25) = true := by
  rw [selectBits, Nat.testBit_mod_two_pow, decide_eq_true (by omega : 26*j+25 < 26*y),
    ones, pack_mul, pack_top (by intro i _; decide) (by omega)]
  rfl

private theorem reject_clear {x j : ℕ} (hx : x < 4096) (hj : j < 4096)
    (hf : IsFibbinary (x*j)) : (rejectBits x).testBit (26*j+25) = false := by
  let f := fun i => i*x
  have low : ∀ i < 4096, f i < 2^24 := by
    intro i hi
    have := Nat.mul_le_mul (show i ≤ 4095 by omega) (show x ≤ 4095 by omega)
    unfold f
    omega
  have h₁ : ∀ i < 4096, f i < 2^26 := fun i hi => by have := low i hi; omega
  have h₂ : ∀ i < 4096, f i * 2 < 2^26 := fun i hi => by have := low i hi; omega
  have h₃ : ∀ i < 4096, (f i &&& (f i * 2)) + 1 * (2^25-1) < 2^26 := by
    intro i hi
    have : (f i &&& (f i * 2)) < 2^24 := lt_of_le_of_lt Nat.and_le_left (low i hi)
    omega
  have e : indices * x = pack f 4096 := pack_mul id x 4096
  unfold rejectBits
  dsimp only
  rw [e, Nat.mul_comm 2, pack_mul, pack_and h₁ h₂, ones, pack_mul, pack_add, pack_top h₃ hj]
  rw [Nat.mul_comm _ 2, show (f j &&& (2 * f j)) = 0 from
    (fib_iff _).mp (by unfold f; rw [Nat.mul_comm]; exact hf)]
  rfl


private theorem required_top {j : ℕ} (hj : j ≤ 1200) (hr : j % 4 = 3) :
    required.testBit (26*j+25) = true := by
  rw [required, pack_top (by intro i _; split <;> decide) (by omega), if_pos hr]
  rfl

private def Aligned (k s x : ℕ) : Prop :=
  (terms k).headD 0 = x ∧ x < 4096 ∧
  ∀ i, 0 < i → (s.testBit (26*i+25) = true ↔ i ∈ terms k)

private theorem advance {s k x y : ℕ} (ha : Aligned k s x) (hy : y < 4096)
    (h : valid s x y = true) : Aligned (k+1) (s ||| 2^(26*y+25)) y := by
  obtain ⟨hx, hx', used⟩ := ha
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hy', free⟩, fib⟩, lower⟩ := h
  have eligible : 0 < y ∧ y ∉ terms k ∧ IsFibbinary ((terms k).headD 0 * y) := by
    rw [hx]
    refine ⟨hy', ?_, (fib_iff _).mpr fib⟩
    intro hm
    have := (used y hy').mpr hm
    rw [free] at this
    contradiction
  have eq : OMA.S_oeis_a269363.next (terms k) = y := by
    unfold OMA.S_oeis_a269363.next
    refine le_antisymm (Nat.sInf_le eligible) (le_csInf ⟨y,eligible⟩ ?_)
    rintro j ⟨hj, hu, hf⟩
    by_contra! hlt
    rw [hx] at hf
    apply hu
    apply (used j hj).mp
    have hit := congrArg (fun t : ℕ => t.testBit (26*j+25)) lower
    simpa only [Nat.testBit_and, Nat.testBit_or, select_top hlt hy.le,
      reject_clear hx' (hlt.trans hy) hf, Bool.or_false, Bool.and_true] using hit
  unfold Aligned
  rw [terms, eq]
  refine ⟨rfl, hy, ?_⟩
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    used i hi, List.mem_cons, or_comm, show 26*y+25 = 26*i+25 ↔ i = y by omega]

private theorem covered {r s x k w j : ℕ} (ha : Aligned k s x)
    (h : check r s x w = true) (hj : j ≤ 1200) (hr : j % 4 = 3) : j ∈ terms (k+r) := by
  induction r generalizing k s x w with
  | zero =>
    rw [check, Nat.beq_eq] at h
    have hit := congrArg (fun t : ℕ => t.testBit (26*j+25)) h
    apply (ha.2.2 j (by omega)).mp
    simpa only [Nat.testBit_and, required_top hj hr, Bool.and_true] using hit
  | succ r ih =>
    rw [check, Bool.and_eq_true] at h
    rw [show k + (r+1) = k+1+r by omega]
    exact ih (advance ha (Nat.mod_lt w (by decide)) h.1) h.2

private theorem occurs {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton] at hm
    exact ⟨1, by decide, hm.symm⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with e | prev
    · refine ⟨k+2, by omega, ?_⟩
      rw [a, show k+2-1 = k+1 by omega, terms]
      exact e.symm
    · exact ih prev

private theorem initial : Aligned 0 (2^25 ||| 2^103) 3 := by
  refine ⟨rfl, by decide, ?_⟩
  intro i hi
  change ((2:ℕ)^25 ||| 2^103).testBit (26*i+25) = true ↔ i ∈ [3]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, List.mem_singleton]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem transcript : check 895 (2^25 ||| 2^103) 3 digits = true := by decide +kernel

end Greedy269363
open Greedy269363

theorem OMA.solution : OMA.R_oeis_a269363_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m _ hm _ hr
  exact occurs (covered initial transcript hm hr)
