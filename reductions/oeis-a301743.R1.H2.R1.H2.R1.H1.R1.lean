import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# A301743. Prefix growth windows from significant parts and rare trailing zeroes

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The growth-window target `R1.H2.R1.H2.R1.H1` and `guarded_cut` are from
`Window.lean` (PR 400065, following @bjquinn PR 385781, @brennanmceachran, and
@qxy2003); the significant-part / trailing-zero reduction is adapted from
`Parts.lean` (PR 400491) and `ModDensity.lean` in
https://github.com/Magicalliuning/math-research-supplements/tree/344f297/increments/sum301.

Reduces the open growth-window leaf `oeis-a301743.R1.H2.R1.H2.R1.H1` directly to
two concrete finite-sample estimates at scale `Q²` (`Q = bᵏ`, `R = (b - 1)ᵏ`):
* `H1`: arbitrarily large scales have more than `10 Q R` post-seed sampled
  terms (`12 ≤ i < Q²`) with significant part in `[10, Q²)`.
* `H2`: eventually at most `Q R` post-seed sampled terms are divisible by
  `10^(⌊Q/R⌋)`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem binom_lower (A k : ℕ) (hA : 1 ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have h1 : A * A ^ (m + 1) ≤ A * ((A - 1) ^ (m + 1) + (m + 1) * A ^ m) :=
        Nat.mul_le_mul_left A (by simpa using ih)
      have hAeq : A = (A - 1) + 1 := by omega
      have h2 : A * (A - 1) ^ (m + 1) = (A - 1) ^ (m + 2) + (A - 1) ^ (m + 1) := by
        conv_lhs => arg 1; rw [hAeq]
        rw [Nat.add_mul, one_mul, ← pow_succ']
      have h3 : (A - 1) ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le A 1) _
      have h4 : A * ((m + 1) * A ^ m) = (m + 1) * A ^ (m + 1) := by
        rw [pow_succ']; ring
      have h5 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have h6 : (m + 2) * A ^ (m + 1) = A ^ (m + 1) + (m + 1) * A ^ (m + 1) := by ring
      rw [Nat.mul_add, h2, h4] at h1
      change A ^ (m + 2) ≤ (A - 1) ^ (m + 2) + (m + 2) * A ^ (m + 1)
      omega

private theorem add_one_pow_ge (a n : ℕ) :
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) ≤ (a + 1) * (a + 1) ^ (m + 1) :=
        Nat.mul_le_mul_left (a + 1) (by simpa using ih)
      have h2 : (a + 1) ^ (m + 2) = (a + 1) * (a + 1) ^ (m + 1) := pow_succ' _ _
      have h3 : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) =
          a ^ (m + 2) + (m + 2) * a ^ (m + 1) + (m + 1) * a ^ m := by
        rw [pow_succ' a (m + 1), pow_succ' a m]; ring
      change a ^ (m + 2) + (m + 2) * a ^ (m + 1) ≤ (a + 1) ^ (m + 2)
      omega

private theorem two_pow_ge_mul (a : ℕ) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := add_one_pow_ge a a
  have hpow : a * a ^ (a - 1) = a ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [hpow] at h
  omega

private theorem pow_two_ge_succ (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; omega

private theorem parent_hit_guarded {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {j y t : ℕ} (hj : 12 ≤ j) (heq : a j = 10 ^ t * y) (hy : 10 ≤ y) (hz : y % 10 ≠ 0) :
    ∃ i < j, a i = y / 10 := by
  have hq_pos : 0 < y / 10 := by omega
  have hd : (Nat.digits 10 (a j)).reverse =
      (Nat.digits 10 (y / 10)).reverse ++ (y % 10) :: List.replicate t 0 := by
    have h1 := Nat.digits_append_zeroes_append_digits (b := 10) (k := t) (n := 0)
      (by decide) (by omega : 0 < y)
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at h1
    have h2 := Nat.digits_add 10 (by decide) (y % 10) (y / 10) (by omega) (Or.inl hz)
    rw [Nat.mod_add_div] at h2
    rw [heq, ← h1, h2, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc]
    rfl
  exact OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hj hq_pos hz hd

private theorem growth_of_parts {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    (small : ∀ b : ℕ, 1 < b → ∀ K, ∃ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      10 * Q * R < (V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q * Q ∧ y % 10 ≠ 0 ∧
        ∃ t, x = 10 ^ t * y).card)
    (rare : ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      (V.filter fun x => 10 ^ (Q / R) ∣ x).card ≤ Q * R) :
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ, (∀ i, a i < b ^ k → a i ∈ S) →
      (b - 1) ^ k < S.card := by
  intro b hb
  obtain ⟨K, hK⟩ := rare b hb
  obtain ⟨k, hk, hs⟩ := small b hb K
  let Q := b ^ k
  let R := (b - 1) ^ k
  let M := Q / R
  let V := (Finset.Ico 12 (Q * Q)).image a
  let A := V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q * Q ∧ y % 10 ≠ 0 ∧ ∃ t, x = 10 ^ t * y
  let Z := V.filter fun x => 10 ^ M ∣ x
  change 10 * Q * R < A.card at hs
  have hz : Z.card ≤ Q * R := hK k hk
  refine ⟨k + k, ?_⟩
  intro S hS
  rw [pow_add] at hS ⊢
  change ∀ i, a i < Q * Q → a i ∈ S at hS
  change R * R < S.card
  let E := (Finset.range M ×ˢ Finset.Ico 1 10) ×ˢ S
  let T := E.image (fun z => 10 ^ z.1.1 * (z.1.2 + 10 * z.2))
  have sub : A ⊆ Z ∪ T := by
    intro x hx
    obtain ⟨hV, y, hy, hq, hn, t, he⟩ := Finset.mem_filter.mp hx
    by_cases ht : M ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hV, he.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) y⟩)
    apply Finset.mem_union_right
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hV
    have h12 := (Finset.mem_Ico.mp hj).1
    obtain ⟨i, _, hi⟩ := parent_hit_guarded ha hv h12 (hej.trans he) hy hn
    have mem : y / 10 ∈ S := by rw [← hi]; exact hS i (by omega)
    refine Finset.mem_image.mpr ⟨((t, y % 10), y / 10), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge ht),
        Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn, Nat.mod_lt _ (by decide)⟩⟩, mem⟩, ?_⟩
    change 10 ^ t * (y % 10 + 10 * (y / 10)) = x
    rw [Nat.mod_add_div, he]
  have cap : T.card ≤ M * 9 * S.card := by
    refine Finset.card_image_le.trans ?_
    unfold E
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hz cap))
  by_contra! weak
  have bound : M * 9 * S.card ≤ 9 * (Q * R) := by
    calc
      M * 9 * S.card ≤ M * 9 * (R * R) := Nat.mul_le_mul_left _ weak
      _ = 9 * ((M * R) * R) := by ring
      _ ≤ 9 * (Q * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R (Nat.div_mul_le_self Q R))
  rw [Nat.mul_assoc] at hs
  omega

/-- At arbitrarily large sample scales `Q²` (`Q = bᵏ`, `R = (b - 1)ᵏ`), more than
`10 Q R` post-seed sampled values have a significant part in `[10, Q²)`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ b : ℕ, 1 < b → ∀ K, ∃ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      10 * Q * R < (V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q * Q ∧ y % 10 ≠ 0 ∧
        ∃ t, x = 10 ^ t * y).card

/-- Eventually, at most `Q R` post-seed sampled values are divisible by
`10^(⌊Q/R⌋)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      (V.filter fun x => 10 ^ (Q / R) ∣ x).card ≤ Q * R

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R1.H1 := by
  intro small rare a ha hv P A k hk N
  have hfull := growth_of_parts ha hv (small a ha hv) (rare a ha hv)
  by_contra! h
  let M := 2 * k * 10 ^ k
  have hM : 0 < M := by unfold M; positivity
  let P0 := 10 * M - 1
  have hP0 : 1 ≤ P0 := by unfold P0; omega
  have hratio : (2 * 10 ^ k - 1) * M ^ k ≤ 2 * P0 ^ k := by
    have hbl := binom_lower (10 * M) k (by omega)
    have h1 := Nat.mul_le_mul_left 2 hbl
    have hpow : (10 * M) ^ k = 10 ^ k * M ^ k := mul_pow 10 M k
    have hterm : 2 * k * (10 * M) ^ (k - 1) ≤ M ^ k := by
      calc
        2 * k * (10 * M) ^ (k - 1) = (2 * k * 10 ^ (k - 1)) * M ^ (k - 1) := by
          rw [mul_pow]; ring
        _ ≤ M * M ^ (k - 1) := Nat.mul_le_mul_right _ (by
          have : 10 ^ (k - 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)
          unfold M; nlinarith)
        _ = M ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have heq : (2 * 10 ^ k - 1) * M ^ k + M ^ k = 2 * (10 * M) ^ k := by
      rw [hpow]
      calc
        (2 * 10 ^ k - 1) * M ^ k + M ^ k = ((2 * 10 ^ k - 1) + 1) * M ^ k := by ring
        _ = 2 * (10 ^ k * M ^ k) := by rw [show 2 * 10 ^ k - 1 + 1 = 2 * 10 ^ k by omega]; ring
    have heq2 : 2 * (k * (10 * M) ^ (k - 1)) = 2 * k * (10 * M) ^ (k - 1) := by ring
    rw [Nat.mul_add, heq2] at h1
    change (2 * 10 ^ k - 1) * M ^ k ≤ 2 * (10 * M - 1) ^ k
    omega
  have hmono_A : Monotone (fun t => (A t).card) := by
    intro t1 t2 hle
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hr, hpx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hr).trans_le (Nat.pow_le_pow_right (by decide) hle)), hpx⟩
  let q := fun t => (A t).card + 12
  have hmono_q : Monotone q := fun _ _ hle => Nat.add_le_add_right (hmono_A hle) 12
  have hstep (n : ℕ) (hn : N ≤ n) : 2 * q (n + k) ≤ (2 * 10 ^ k - 1) * q n := by
    have hn' : 2 * (A (n + k)).card + (A n).card ≤ 2 * (10 ^ k * (A n).card) := h n hn
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have hA : 2 * (A (n + k)).card ≤ (2 * 10 ^ k - 1) * (A n).card := by
      have : (2 * 10 ^ k - 1) * (A n).card + (A n).card = 2 * (10 ^ k * (A n).card) := by
        calc
          (2 * 10 ^ k - 1) * (A n).card + (A n).card = ((2 * 10 ^ k - 1) + 1) * (A n).card := by ring
          _ = 2 * (10 ^ k * (A n).card) := by rw [show 2 * 10 ^ k - 1 + 1 = 2 * 10 ^ k by omega]; ring
      omega
    have h12 : 2 * 12 ≤ (2 * 10 ^ k - 1) * 12 := Nat.mul_le_mul_right 12 (by
      have : 10 ≤ 10 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
      omega)
    dsimp only [q]; rw [Nat.mul_add, Nat.mul_add]; omega
  let K := M ^ (N + k) * q (N + k)
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (by dsimp only [q]; omega)
  have hbound (n : ℕ) : M ^ n * q n ≤ K * P0 ^ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < N + k
      · calc
          M ^ n * q n ≤ M ^ (N + k) * q (N + k) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (hmono_q hlt.le)
          _ = K * 1 := by simp [K]
          _ ≤ K * P0 ^ n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP0)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
        rw [Nat.add_comm]
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        calc
          2 * (M ^ (m + k) * q (m + k)) = M ^ k * (M ^ m * (2 * q (m + k))) := by rw [pow_add]; ring
          _ ≤ M ^ k * (M ^ m * ((2 * 10 ^ k - 1) * q m)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hstep m (by omega)))
          _ = ((2 * 10 ^ k - 1) * M ^ k) * (M ^ m * q m) := by ring
          _ ≤ (2 * P0 ^ k) * (K * P0 ^ m) := Nat.mul_le_mul hratio (ih m (by omega))
          _ = 2 * (K * P0 ^ (m + k)) := by rw [pow_add]; ring
  let w := P0 * (K + 1)
  have hw_pos : 1 ≤ w := by unfold w; exact Nat.mul_pos hP0 (by omega)
  let b := 10 ^ w
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨j, hj⟩ := hfull b hb
  have hj_pos : 1 ≤ j := by
    by_contra! hz
    have hj0 : j = 0 := by omega
    subst hj0
    have hcontra := hj ∅ (fun i hi => by
      have := hv.1 i; simp at hi; omega)
    simp at hcontra
  let S := (Finset.range (10 ^ (w * j))).filter (fun x => ∃ i, a i = x)
  have hS_big : (b - 1) ^ j < S.card := by
    apply hj S
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, i, rfl⟩
    simpa [b, pow_mul] using hi
  have hS_le_q : S.card ≤ q (w * j) := by
    have sub : S ⊆ A (w * j) ∪ (Finset.range 12).image a := by
      intro x hx
      obtain ⟨hr, i, rfl⟩ := Finset.mem_filter.mp hx
      by_cases h12 : i < 12
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h12, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hr, i, by omega, ⟨[], by simp⟩⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _))
  have hstep_w : (K + 1) * P0 ^ w ≤ M ^ w * (b - 1) := by
    have h1 : 2 ^ (K + 1) * P0 ^ w ≤ (P0 + 1) ^ w := by
      have hbase := two_pow_ge_mul P0 hP0
      have hpow := Nat.pow_le_pow_left hbase (K + 1)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
      exact hpow
    have hP0_succ : P0 + 1 = 10 * M := by unfold P0; omega
    rw [hP0_succ, mul_pow] at h1
    have h2K : 2 * (K + 1) ≤ 2 ^ (K + 1) := by
      have h := pow_two_ge_succ K
      rw [pow_succ']
      omega
    have h2 : 2 * ((K + 1) * P0 ^ w) ≤ b * M ^ w := by
      calc
        2 * ((K + 1) * P0 ^ w) = (2 * (K + 1)) * P0 ^ w := by ring
        _ ≤ 2 ^ (K + 1) * P0 ^ w := Nat.mul_le_mul_right _ h2K
        _ ≤ 10 ^ w * M ^ w := h1
        _ = b * M ^ w := rfl
    have hb2 : b ≤ 2 * (b - 1) := by omega
    have h3 : b * M ^ w ≤ 2 * (M ^ w * (b - 1)) := by
      calc
        b * M ^ w ≤ (2 * (b - 1)) * M ^ w := Nat.mul_le_mul_right _ hb2
        _ = 2 * (M ^ w * (b - 1)) := by ring
    omega
  have hpow_j : (K + 1) ^ j * P0 ^ (w * j) ≤ M ^ (w * j) * (b - 1) ^ j := by
    have h1 := Nat.pow_le_pow_left hstep_w j
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h1
    exact h1
  have hK_le : K + 1 ≤ (K + 1) ^ j := by
    calc
      K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ j := Nat.pow_le_pow_right (by omega) hj_pos
  have hstrict : K * P0 ^ (w * j) < M ^ (w * j) * (b - 1) ^ j := by
    have hposP : 0 < P0 ^ (w * j) := Nat.pow_pos hP0
    have hlt1 : K * P0 ^ (w * j) < (K + 1) * P0 ^ (w * j) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) hposP
    exact hlt1.trans_le ((Nat.mul_le_mul_right _ hK_le).trans hpow_j)
  have hup := hbound (w * j)
  have hlow : M ^ (w * j) * (b - 1) ^ j < M ^ (w * j) * q (w * j) :=
    Nat.mul_lt_mul_of_pos_left (hS_big.trans_le hS_le_q) (Nat.pow_pos hM)
  omega

end OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H1_R1
