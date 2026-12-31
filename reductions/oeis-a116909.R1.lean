import OMAStatements.S_oeis_a116909

-- Reduction oeis-a116909.R1 of A116909: Start with the sequence 2322322323222323223223 and extend by always appending the curling number (cf. A094004).
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a116909_R1

open OMA.S_oeis_a116909

-- R w n q b means that the prefix of length n ends in b+1 copies
-- of a block of length q. A shift is checked at distances 1 to bq.
-- H1 is the indexed-word version of Hughes (2026), Theorem 4.4 and
-- Helper Claim 2.1, https://hexagonmath.org/pdf/2612.05445v1.
-- Both the rule with its uniform bound and the record deadlines
-- only concern prefixes up to the first output 1.
def H1 : Prop :=
  ∀ R : (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop,
    (∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q))) →
    ∀ L : List ℕ, L ≠ [] →
    ∃ (w : ℕ → ℕ) (M : ℕ), 2 ≤ M ∧
      (∀ j : ℕ, w (L.length + j) = curlingNumber (curlingStep^[j] L)) ∧
      (∀ i, L.length ≤ i → (∀ l, L.length ≤ l → l ≤ i → w l ≠ 1) →
        2 ≤ w i ∧ w i ≤ M ∧
        (∃ q, R w i q (w i - 1)) ∧ (∀ q b, R w i q b → b < w i)) ∧
      ∀ B : ℕ, ∃ N, L.length ≤ N ∧ ((∀ l, L.length ≤ l → l ≤ N → w l ≠ 1) →
        w N = 3 ∧ ∀ q, R w N q 2 → B < q)

-- Open finite escape criterion. Only the entries through N are
-- constrained, and the interval K..N may already contain ones.
-- If the shortest terminal cube at an output 3 is sufficiently long,
-- find a record at or before N. Start again with just those 3p letters.
-- Every standalone continuation by the maximum-exponent rule must
-- reach 1 in at most p/M steps.
def H2 : Prop :=
  ∀ R : (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop,
    (∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q))) →
    ∀ K M : ℕ, 2 ≤ M → ∃ B : ℕ, ∀ (w : ℕ → ℕ) (N : ℕ), K ≤ N →
      (∀ i, K ≤ i → i ≤ N → w i ≤ M ∧
        (∃ q, R w i q (w i - 1)) ∧ (∀ q b, R w i q b → b < w i)) →
      w N = 3 → (∀ q, R w N q 2 → B < q) →
      ∃ n p : ℕ, n ≤ N ∧ K < p ∧ w n = 3 ∧ R w n p 2 ∧
        (∀ r, R w n r 2 → p ≤ r) ∧
        (∀ i, K ≤ i → i < n → w i = 3 → ∃ r, r < p ∧ R w i r 2) ∧
        ∀ y : ℕ → ℕ, (∀ i, i < 3 * p → y i = w (n - 3 * p + i)) →
          (∀ s, M * s ≤ p →
            (∃ q, R y (3 * p + s) q (y (3 * p + s) - 1)) ∧
            (∀ q b, R y (3 * p + s) q b → b < y (3 * p + s))) →
          ∃ s, M * s ≤ p ∧ y (3 * p + s) = 1

-- Compare an earlier cube of period r to the record p. If too little
-- of the earlier cube is copied to recover it, the difference p-r
-- instead gives an (M+1)-power before the record.
lemma no_overlap (R : (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop)
    (spec : ∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q)))
    (w : ℕ → ℕ) (K M n p s : ℕ) (bound : ∀ i, K ≤ i → ∀ q b, R w i q b → b < M)
    (two : 2 ≤ M) (short : M * s ≤ p) (big : K < p) (three : w n = 3)
    (cube : R w n p 2) (least : ∀ r, R w n r 2 → p ≤ r)
    (old : ∀ i, K ≤ i → i < n → w i = 3 → ∃ r, r < p ∧ R w i r 2)
    (q : ℕ) (hq : 0 < q) (late : K ≤ n - q) (mark : w n = w (n - q))
    (copy : ∀ i, 0 < i → i ≤ 2 * p - s → w (n - i) = w (n - q - i)) : False := by
  obtain ⟨_, fits, shift⟩ := (spec _ _ _ _).mp cube
  obtain ⟨r, smaller, prior⟩ := old (n - q) late (by omega) (mark.symm.trans three)
  obtain ⟨hr, _, move⟩ := (spec _ _ _ _).mp prior
  have pull (i : ℕ) (pos : 0 < i) (endR : i ≤ 2 * r) (endP : i + r ≤ 2 * p - s) :
      w (n - i) = w (n - (i + r)) := by
    rw [copy i pos (by omega), move i pos endR, ← copy (i + r) (by omega) endP]
  by_cases enough : 3 * r ≤ 2 * p - s ∨ p + r ≤ 2 * p - s
  · apply smaller.not_ge
    apply least
    refine (spec _ _ _ _).mpr ⟨hr, by omega, ?_⟩
    intro i pos last
    by_cases fit : i + r ≤ 2 * p - s
    · exact pull i pos last fit
    have one := shift (i - p) (by omega) (by omega)
    have other := shift (i - p + r) (by omega) (by omega)
    rw [show i - p + p = i by omega] at one
    rw [show i - p + r + p = i + r by omega] at other
    exact one.symm.trans ((pull (i - p) (by omega) (by omega) (by omega)).trans other)
  · let h := p - r
    have hs : h < s := by unfold h; omega
    have small : 2 * s ≤ p := (Nat.mul_le_mul_right s two).trans short
    have len : M * h ≤ p - s + h := by
      have mono := Nat.mul_le_mul_left (M - 1) hs.le
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at mono
      omega
    have part : h + r = p := by unfold h; omega
    have power : R w (n - r) h M := by
      refine (spec _ _ _ _).mpr ⟨by omega, by omega, ?_⟩
      intro i pos last
      have a := pull i pos (by omega) (by omega)
      have b := shift i pos (by omega)
      rw [show n - r - i = n - (i + r) by omega,
        show n - r - (i + h) = n - (i + p) by omega]
      exact a.symm.trans b
    exact (lt_irrefl M) (bound (n - r) (by omega) h M power)

-- Every power of exponent at least two at a positive short delay
-- fits in the bare cube and its continuation. A longer power would
-- copy the output 3 and a long overlap back to an earlier position.
lemma shield (R : (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop)
    (spec : ∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q)))
    (w : ℕ → ℕ) (K M n p s : ℕ) (bound : ∀ i, K ≤ i → ∀ q b, R w i q b → b < M)
    (two : 2 ≤ M) (short : M * s ≤ p) (big : K < p) (three : w n = 3)
    (cube : R w n p 2) (least : ∀ r, R w n r 2 → p ≤ r)
    (old : ∀ i, K ≤ i → i < n → w i = 3 → ∃ r, r < p ∧ R w i r 2)
    (delay : 0 < s) (q b : ℕ) (hb : 0 < b) (pow : R w (n + s) q b) :
    b * q + q ≤ 3 * p + s := by
  have no := no_overlap R spec w K M n p s bound two short big three cube least old
  obtain ⟨hp, size, eq⟩ := (spec _ _ _ _).mp cube
  obtain ⟨hq, fits, shift⟩ := (spec _ _ _ _).mp pow
  have small : 2 * s ≤ p := (Nat.mul_le_mul_right s two).trans short
  have many : q ≤ b * q := Nat.le_mul_of_pos_left q hb
  by_contra! cross
  have back (i : ℕ) (hi : s + i ≤ b * q) : w (n - i) = w (n - q - i) := by
    have h := shift (s + i) (by omega) hi
    rwa [show n + s - (s + i) = n - i by omega,
      show n + s - (s + i + q) = n - q - i by omega] at h
  have mark : w n = w (n - q) := by simpa using back 0 (by omega)
  by_cases near : q ≤ 2 * p
  · have same : w n = w (n - p) := by
      have e := eq q hq near
      rw [show n - (q + p) = n - q - p by omega] at e
      exact mark.trans (e.trans (back p (by omega)).symm)
    apply no p hp (by omega) same
    intro i pos fit
    rw [show n - p - i = n - (i + p) by omega]
    exact eq i pos (by omega)
  · apply no q hq (by omega) mark
    intro i _ fit
    exact back i (by omega)

-- Reindex the local suffix and retain exactly the powers that fit.
lemma crop (R : (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop)
    (spec : ∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q)))
    (w : ℕ → ℕ) (n p s q b : ℕ) (size : 3 * p ≤ n) :
    R (fun i => w (n - 3 * p + i)) (3 * p + s) q b ↔
      R w (n + s) q b ∧ b * q + q ≤ 3 * p + s := by
  rw [spec, spec]
  constructor
  · rintro ⟨hq, fit, shift⟩
    refine ⟨⟨hq, by omega, ?_⟩, fit⟩
    intro i hi top
    have e := shift i hi top
    change w (n - 3 * p + (3 * p + s - i)) = w (n - 3 * p + (3 * p + s - (i + q))) at e
    rwa [show n - 3 * p + (3 * p + s - i) = n + s - i by omega,
      show n - 3 * p + (3 * p + s - (i + q)) = n + s - (i + q) by omega] at e
  · rintro ⟨⟨hq, _, shift⟩, fit⟩
    refine ⟨hq, fit, ?_⟩
    intro i hi top
    change w (n - 3 * p + (3 * p + s - i)) = w (n - 3 * p + (3 * p + s - (i + q)))
    rw [show n - 3 * p + (3 * p + s - i) = n + s - i by omega,
      show n - 3 * p + (3 * p + s - (i + q)) = n + s - (i + q) by omega]
    exact shift i hi top

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116909.main := by
  intro structureLemma escape L nonempty
  by_contra never
  let R := fun (w : ℕ → ℕ) (n q b : ℕ) =>
    0 < q ∧ b * q + q ≤ n ∧ ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q))
  have spec : ∀ w n q b, R w n q b ↔ 0 < q ∧ b * q + q ≤ n ∧
      ∀ i : ℕ, 0 < i → i ≤ b * q → w (n - i) = w (n - (i + q)) :=
    fun _ _ _ _ => Iff.rfl
  let K := L.length
  obtain ⟨w, M, two, emitted, prefixRule, unbounded⟩ := structureLemma R spec L nonempty
  have noOne (i : ℕ) (hi : L.length ≤ i) : w i ≠ 1 := by
    have eq := emitted (i - L.length)
    rw [Nat.add_sub_of_le hi] at eq
    exact fun z => never ⟨i - L.length, eq.symm.trans z⟩
  have rule := fun (i : ℕ) (hi : K ≤ i) => prefixRule i hi (fun l hl _ => noOne l hl)
  obtain ⟨B, test⟩ := escape R spec K M two
  obtain ⟨N, late, records⟩ := unbounded B
  obtain ⟨out, high⟩ := records (fun l hl _ => noOne l hl)
  obtain ⟨n, p, _, big, three, cube, least, old, stop⟩ :=
    test w N late (fun i hi _ => (rule i hi).2) out high
  have size : 3 * p ≤ n := by
    have h := ((spec _ _ _ _).mp cube).2.1
    omega
  have bound (i : ℕ) (hi : K ≤ i) (q b : ℕ) (h : R w i q b) : b < M :=
    ((rule i hi).2.2.2 q b h).trans_le (rule i hi).2.1
  let y := fun i => w (n - 3 * p + i)
  have align (s : ℕ) : y (3 * p + s) = w (n + s) := by
    unfold y
    rw [show n - 3 * p + (3 * p + s) = n + s by omega]
  have localRule (s : ℕ) (short : M * s ≤ p) :
      (∃ q, R y (3 * p + s) q (y (3 * p + s) - 1)) ∧
      (∀ q b, R y (3 * p + s) q b → b < y (3 * p + s)) := by
    rw [align]
    obtain ⟨low, _, hit, maxExp⟩ := rule (n + s) (by omega)
    constructor
    · by_cases zero : s = 0
      · subst s
        refine ⟨p, (crop R spec w n p 0 p _ size).mpr ?_⟩
        simp only [Nat.add_zero, three]
        exact ⟨cube, by omega⟩
      obtain ⟨q, power⟩ := hit
      refine ⟨q, (crop R spec w n p s q _ size).mpr ⟨power, ?_⟩⟩
      exact shield R spec w K M n p s bound two short big three cube least old
        (by omega) q (w (n + s) - 1) (by omega) power
    · intro q b pow
      exact maxExp q b ((crop R spec w n p s q b size).mp pow).1
  obtain ⟨s, _, hit⟩ := stop y (fun _ _ => rfl) localRule
  rw [align] at hit
  have low := (rule (n + s) (by omega)).1
  omega

end OMA.R_oeis_a116909_R1
