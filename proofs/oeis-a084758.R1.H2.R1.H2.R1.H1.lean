import OMAReductions.R_oeis_a084758_R1_H2_R1_H2_R1

/-!
A084758. The first 314 even jumps cover every even gap from 2 through 606.
Gap 592 occurs for the first time at index 314. There is
also a common later window 315 through 348 supplying a prime translate for
every even shift from 2 through 608.

The prefix invariant and the cardinality argument adapt vavo's proof
of the preceding interval (proofs/oeis-a084758.R1.H2.R1.H1.lean).
Each record bounds a fully occupied interval. The remaining possibilities
are checked by coprimality with a factorial.
-/

namespace GreedyPrimes
open OMA.S_oeis_a084758

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 400 then decide n.Prime else decide (n.gcd (Nat.factorial 400) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 160000) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 400) (by decide) (by omega) h

private def reject (x m t : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (m.testBit (t+i) || !test (x+2*(t+i))) && reject x m t i

private def valid (x m j t : ℕ) : Bool :=
  let z := x+2*j
  (Nat.ble 3 x && Nat.beq (x%2) 1 && Nat.ble 1 j && Nat.ble z 160000) &&
    (!m.testBit j && test z) &&
    (Nat.beq (m &&& (2^t-1)) (2^t-1) && reject x m t (j-t))

-- Each 18-bit record holds the selected half-gap and a lower cutoff.
private def verify : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, m, _, y, s => Nat.beq x y && Nat.beq m s
  | r+1, x, m, w, y, s =>
    let j := w % 512
    let t := w / 512 % 512
    valid x m j t && verify r (x+2*j) (m ||| 2^j) (w/262144) y s

private def point : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | r+1, x, w => point r (x+2*(w%512)) (w/262144)

private def prefixOK (n x m : ℕ) : Prop :=
  a n = x ∧ ∀ j : ℕ, m.testBit j = true ↔ j = 0 ∨
    ∃ i < n, a (i+1) - a i = 2*j

private lemma firstGap : prefixOK 1 3 1 := by
  have h0 : a 0 = 2 := by rw [a]
  have h1 : a 1 = 3 := by
    rw [a, h0]
    have hm : 3 ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∀ i < 0, p - 2 ≠ a (i+1) - a i} :=
      ⟨by decide, by decide, by simp⟩
    exact le_antisymm (Nat.sInf_le hm) (Nat.sInf_mem ⟨3, hm⟩).2.1
  refine ⟨h1, fun j => ?_⟩
  rw [show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · exact fun h => Or.inl h.symm
  · rintro (h | ⟨i, hi, he⟩)
    · exact h.symm
    · have : i = 0 := by omega
      subst i
      change a 1 - a 0 = 2*j at he
      rw [h0, h1] at he
      omega

private lemma advance {n x m : ℕ} (h : prefixOK n x m) (k : ℕ)
    (odd : x % 2 = 1) (lo : 3 ≤ x) (pos : 0 < k)
    (fresh : m.testBit k = false) (hp : Nat.Prime (x+2*k))
    (hb : ∀ j < k, m.testBit j = true ∨ ¬ Nat.Prime (x+2*j)) :
    prefixOK (n+1) (x+2*k) (m ||| 2^k) := by
  have hn : a (n+1) = x+2*k := by
    rw [a, h.1]
    let S := {p : ℕ | p.Prime ∧ x < p ∧ ∀ i < n, p - x ≠ a (i+1) - a i}
    have good : x+2*k ∈ S := by
      refine ⟨hp, by omega, fun i hi he => ?_⟩
      have hh := (h.2 k).mpr (Or.inr ⟨i, hi, by omega⟩)
      simp [fresh] at hh
    refine le_antisymm (Nat.sInf_le good) ?_
    obtain ⟨pr, lt, diff⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, good⟩)
    have ho := pr.eq_two_or_odd
    let j := (sInf S - x) / 2
    change x + 2*k ≤ sInf S
    have hj : sInf S = x+2*j := by unfold j; omega
    by_contra small
    have hjk : j < k := by omega
    rcases hb j hjk with hu | hc
    · rcases (h.2 j).mp hu with hz | ⟨i, hi, he⟩
      · omega
      · exact diff i hi (by omega)
    · exact hc (hj ▸ pr)
  refine ⟨hn, fun j => ?_⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, h.2]
  constructor
  · rintro ((hz | ⟨i, hi, he⟩) | hk)
    · exact Or.inl hz
    · exact Or.inr ⟨i, by omega, he⟩
    · exact Or.inr ⟨n, by omega, by rw [hn,h.1]; omega⟩
  · rintro (hz | ⟨i, hi, he⟩)
    · exact Or.inl (Or.inl hz)
    · by_cases hi' : i < n
      · exact Or.inl (Or.inr ⟨i,hi',he⟩)
      · have : i = n := by omega
        subst i
        rw [hn,h.1] at he
        right
        omega

private lemma rejected {x m t r j : ℕ} (h : reject x m t r = true)
    (lo : t ≤ j) (hi : j < t+r) (small : x+2*j ≤ 160000) :
    m.testBit j = true ∨ ¬ Nat.Prime (x+2*j) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [reject, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    by_cases eq : j = t+r
    · subst j
      exact h.1.imp_right fun ht hp => by
        rw [(test_iff small).mpr hp] at ht
        contradiction
    · exact ih h.2 (by omega)

private lemma follow {n x m j t : ℕ} (h : prefixOK n x m) (ok : valid x m j t = true) :
    prefixOK (n+1) (x+2*j) (m ||| 2^j) := by
  simp only [valid, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨lo, odd⟩, pos⟩, top⟩, free, prime⟩, full, rem⟩ := ok
  refine advance h j odd lo pos free ((test_iff top).mp prime) ?_
  intro i hi
  by_cases lt : i < t
  · left
    have hbit := congrArg (fun z : ℕ => z.testBit i) full
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lt,
      Bool.and_true] using hbit
  · exact rejected rem (by omega) (by omega) (by omega)

private lemma trace {n x m r w y s : ℕ} (h : prefixOK n x m)
    (ok : verify r x m w y s = true) :
    prefixOK (n+r) y s ∧ ∀ i ≤ r, a (n+i) = point i x w := by
  induction r generalizing n x m w with
  | zero =>
    rw [verify, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨h, ?_⟩
    intro i hi
    rw [show i = 0 by omega, point, Nat.add_zero, h.1]
  | succ r ih =>
    rw [verify, Bool.and_eq_true] at ok
    obtain ⟨fin, walk⟩ := ih (follow h ok.1) ok.2
    refine ⟨by rwa [show n + (r+1) = n+1+r by omega], ?_⟩
    rintro (_|i) hi
    · exact h.1
    · rw [point, show n + (i+1) = n+1+i by omega]
      exact walk i (by omega)

private def first : ℕ := 0x25136944ea513c944ae5132944e25142944de513f92c964b3b92cb64b3592cb24b3492c9e4b2e92cbe492480c06032a80c66032180c76032980c8e031f80c7a032280c62031c80c6e031780c9a031080c56031480c36030680c12031280c6a030280c2e032080c4e030380c2a030f80c3a031180c5a030c7fbfdff087dbedeef77bbe1ef057bc25d2e974be9d2f674bbdd30074bf9d2fc74bf5d2f574bb9d2f974c1dd2f174bc9d2f474bb1d2eb74bc1d2f373399cae571b8dc6e46fb7db4da6d3a1b4de6d3b5b4ea6d385b4e76d381b0d86b359acd76b389acdb6a351a0d062b158aca62b398ad962b558ad162b4d8ac86231188cb6233d88c761b0d86cc61b7586c961b357ebf5f2f978bc5e37178c25e30178c65badd6ec15bae56ebd592c964b65934964bb592e95cae572cd5cb8552a954b154aa54ea753aa14eb553ab54eaf53ac14eab52a9546a34f2793a9d4da6d36ac4da9136a04da7d36b44da8536a64da7136a24ca652a954aa6924924925d24984925124964623118914623d18904624d0e8743a35028140a21028a40a25028b40a18fe7f3fa10fe803fa14fa7d3c9e4f2833ca38e874351a8d477351f0d47e351e8d478351d4d482351ecd068341d8d071341b4d07232994ca6f329ccca6b329c0ca6e3299cca66329b0ca6931188a4522391c8e63239908e5f239848e602394c8e5e239748e5a239708e58239648e4f239348e572396c8e56239548e512394086431f0f87c461f1507c4a1f1307c4b1f1087c4e1c0e070451c12470441c10070411c0f470481c0f06432158ac563b158e8563f158e45636148a45231148b05237148cc5235128944a26128d04a27128bc4a28128c04623118b84624118b4462a1008040220d068341f0d084341d0c86428140a07828150a05828170a06c281c0a0601e0f0582c161305848161105840160e05834160c040201009040280c06028140a070100804040100c0201
private def m314 : ℕ := 0x49df4feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def m315 : ℕ := 0x49df4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def second : ℕ := 0x2974b98cc6635698d7e635198d8a635998d3e635798d1e635098d4a636398d26635a98d06635598d16634d98d32634898cf6635498d0e633398cfa634698d4e634498ce6634098d2a6130
private def m348 : ℕ := 0xc86ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def hits : ℕ := 0x13470460c318a1014400800440031160010090880061c10431841c20800040010912610c424a0c128004f0c40044070890c21401022811870c40c118810100904300448210a3930c80401c22002c00500081030410c024300500304a0c41c114000220210e1191c46470812800431894841030550c108048b2820800c13014c304900008300238808018420004e1410011920440c11030c10c978a0041c11800451c02471132080470c13801070860000800045c108a00560104010100104e0820c02480010040830443823470531c01431023c010704b2021080050c0040085683048

private def offset (q : ℕ) : ℕ := (hits >>> (6*(q-1))) % 64

private theorem one : verify 313 3 1 first 98407 m314 = true := by decide +kernel
private theorem last : valid 98407 m314 296 296 = true := by decide +kernel
private theorem two : verify 33 98999 m315 second 120829 m348 = true := by decide +kernel

private theorem witnesses : ∀ q : ℕ, q ≤ 304 → 1 ≤ q →
    offset q ≤ 33 ∧ point (offset q) 98999 second + 2*q ≤ 160000 ∧
      test (point (offset q) 98999 second + 2*q) = true := by decide +kernel

private lemma before : prefixOK 314 98407 m314 :=
  (trace firstGap one).1

private lemma afterStep : prefixOK 315 98999 m315 := by
  have hh := follow before last
  rw [show m314 ||| 2^296 = m315 by decide +kernel] at hh
  exact hh

theorem lastRequired : IsLeast {i | a (i+1) - a i = 592} 314 := by
  constructor
  · change a 315 - a 314 = 592
    rw [afterStep.1, before.1]
  · intro i hi
    by_contra! hlo
    have hm := (before.2 296).mpr (Or.inr ⟨i, hlo, hi⟩)
    rw [show m314.testBit 296 = false by decide +kernel] at hm
    contradiction

theorem smallGaps (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 303) :
    ∃ i < 315, 1 ≤ i ∧ a (i+1) - a i = 2*q := by
  have bit : m315.testBit q = true := by
    have h : m315 &&& (2^304-1) = (2^304-1) := by decide +kernel
    have u := congrArg (fun t : ℕ => t.testBit q) h
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show q < 304 by omega), Bool.and_true] using u
  rcases (afterStep.2 q).mp bit with hz|⟨i, ht, hj⟩
  · omega
  refine ⟨i, ht, ?_, hj⟩
  by_contra h
  have : i = 0 := by omega
  subst i
  change a 1 - a 0 = 2*q at hj
  rw [firstGap.1, show a 0 = 2 by rw [a]] at hj
  omega

theorem primeWindow (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 304) :
    ∃ i, 315 ≤ i ∧ i ≤ 348 ∧ (a i + 2*q).Prime := by
  obtain ⟨lim, bnd, pr⟩ := witnesses q hi lo
  refine ⟨315+offset q, by omega, by omega, ?_⟩
  rw [(trace afterStep two).2 _ lim]
  exact (test_iff bnd).mp pr

-- With left endpoint fixed at 315 the right endpoint 348 is necessary.
theorem tightWindow : ∀ i : ℕ, 315 ≤ i → i < 348 → ¬ (a i + 514).Prime := by
  have check : ∀ j : ℕ, j < 33 → point j 98999 second + 514 ≤ 160000 ∧
      test (point j 98999 second + 514) = false := by decide +kernel
  intro i hlo hhi hp
  obtain ⟨bound, miss⟩ := check (i-315) (by omega)
  have eq := (trace afterStep two).2 (i-315) (by omega)
  rw [Nat.add_sub_of_le hlo] at eq
  rw [eq] at hp
  rw [(test_iff bound).mpr hp] at miss
  exact (by decide : true ≠ false) miss

theorem common {e : ℕ} (lo : 0 < e) (hi : e ≤ 608) (he : Even e) :
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧ n ≤ 348 ∧
      ((n < 315 ∧ a (n+1) - a n < e) ∨ (315 ≤ n ∧ (a n + e).Prime)) := by
  obtain ⟨q,rfl⟩ := he
  obtain ⟨k, hk, uk, hp⟩ := primeWindow q (by omega) (by omega)
  rw [two_mul] at hp
  let s := (Finset.range 315).filter (fun i => 1 ≤ i ∧ a (i+1) - a i < q+q)
  refine ⟨insert k s, ?_, ?_⟩
  · have hks : k ∉ s := fun h => (Nat.not_lt_of_le hk)
        (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have sub : Finset.range (q-1) ⊆ s.image (fun i => (a (i+1)-a i)/2-1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨i, ht, hpos, hg⟩ := smallGaps (j+1) (by omega) (by omega)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ht, hpos, by omega⟩, by omega⟩
    have hh := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range] at hh
    rw [Finset.card_insert_of_notMem hks]
    omega
  · intro i h
    rcases Finset.mem_insert.mp h with rfl | hs
    · exact ⟨by omega, uk, Or.inr ⟨hk,hp⟩⟩
    obtain ⟨hr, hpos, hlt⟩ := Finset.mem_filter.mp hs
    have ht := Finset.mem_range.mp hr
    exact ⟨hpos, by omega, Or.inl ⟨ht,hlt⟩⟩

end GreedyPrimes

theorem OMA.solution : OMA.R_oeis_a084758_R1_H2_R1_H2_R1.H1 := by
  intro e h₁ h₂ he
  obtain ⟨s,hs,good⟩ := GreedyPrimes.common (e := e) (by omega) (by omega) he
  exact ⟨315, by decide, s, hs, fun i hi => ⟨(good i hi).1,(good i hi).2.2⟩⟩
