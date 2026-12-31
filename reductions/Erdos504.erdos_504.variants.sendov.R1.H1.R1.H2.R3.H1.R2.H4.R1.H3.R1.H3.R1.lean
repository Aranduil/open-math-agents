import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1
import Mathlib

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2.H4.R1.H3.R1.H3.R1 of step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2.H4.R1.H3.R1.H3
-- Credit: @artnoage
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2.H4.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2.H4.R2.H2.R1.H2.lean (via LTS Wiki)

/-
# Narrow-center and five-center elimination for the remaining Sendov leaf

Proves directly inside `main`:
1. The five-center non-narrow case (`P.card = 5` and `∀ v ∈ P, r v ≤ n - 3`).
2. The entire narrow-center case (`∃ v₀ ∈ P, n - 2 ≤ r v₀`), for every `n ≥ 7` and `P.card ≥ 5`:
   by `R2.H4.R1.H1`, all rays from `v₀` lie in two adjacent directions `{c, c + 1} (mod 2K)`;
   rotating to `{0, 1}` splits `P \ {v₀}` into `R` and `B`, cloning via `clone_sigma_sub`
   preserves `R`/`B` separation, and a binary bit-injection bounds `P_R` by `2^(n-3)` and
   `(R \ P_R) ∪ B` by `2^(n-2)`, yielding `2^(n-2) + 2^(n-3) + 2^(n-2) = 2^(n-1) + 2^(n-3)`.

This leaves only non-narrow prime configurations with `∀ v ∈ P, r v ≤ n - 3`:
- `H1`: `P.card = 6` (uniformly provable across `K`);
- `H2`: `7 ≤ P.card` and `n = 7` (`K = 13`, bound `80`);
- `H3`: `7 ≤ P.card` and `8 ≤ n`.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1

open Finset

/-- Six-center non-narrow prime configurations for `n ≥ 7`. -/
def H1 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 7 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), P.card = 6 →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  (∀ v ∈ P, r v ≤ n - 3) →
  (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

/-- Seven or more non-narrow prime centers at `n = 7` (`K = 13`, bound `80`). -/
def H2 : Prop :=
  ∀ {N : ℕ}, ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 7 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * 13) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 13 = d x y ∨ d x y + 13 = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * 13 - d x y) % (2 * 13); let b := (d z x + 2 * 13 - d y z) % (2 * 13); let c := (d x y + 2 * 13 - d z x) % (2 * 13);
  (2 ≤ a ∧ a ≤ 13 ∧ 2 ≤ b ∧ b ≤ 13 ∧ 2 ≤ c ∧ c ≤ 13) ∨
  (13 ≤ a ∧ a + 2 ≤ 2 * 13 ∧ 13 ≤ b ∧ b + 2 ≤ 2 * 13 ∧ 13 ≤ c ∧ c + 2 ≤ 2 * 13)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < 13, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % 13 ≠ c ∧ d v w % 13 ≠ (c + 1) % 13 ∧ d v w % 13 ≠ (c + 2) % 13) →
  let r (v : Fin N) := ((((Finset.range 13).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + 13 - d v w % 13) % 13) ((d v w % 13 + 13 - i) % 13))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + 13 - j) % 13) ((j + 13 - i) % 13))).sup
  Finset.card)
  (∀ v ∈ P, r v ≤ 4) →
  (∑ v ∈ P, 2 ^ r v) ≤ 80

/-- Seven or more non-narrow prime centers for `n ≥ 8`. -/
def H3 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 8 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 7 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  (∀ v ∈ P, r v ≤ n - 3) →
  (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

section Helpers

private lemma rem_cases {L x : ℕ} (hx : x < 2 * L) :
    x % L = if x < L then x else x - L := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma residue {M x y : ℕ} (hx : x < M) (hy : y < M) :
    (x + M - y) % M = if y ≤ x then x - y else x + M - y := by
  split_ifs with h
  · rw [show x + M - y = x - y + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cdist_ge_two {K a b : ℕ} (ha : a < K) (hb : b < K)
    (h : 2 ≤ min ((a + K - b) % K) ((b + K - a) % K)) :
    (a + 2 ≤ b ∧ b + 2 ≤ a + K) ∨ (b + 2 ≤ a ∧ a + 2 ≤ b + K) := by
  rw [residue ha hb, residue hb ha] at h
  by_cases hab : b ≤ a
  · rw [if_pos hab] at h
    by_cases hba : a ≤ b
    · rw [if_pos hba] at h; omega
    · rw [if_neg hba] at h; right; omega
  · rw [if_neg hab, if_pos (by omega : a ≤ b)] at h
    left; omega

private lemma far_ne {K i j : ℕ}
    (h : 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) : i ≠ j := by
  rintro rfl
  simp at h

private lemma far_symm {K i j : ℕ}
    (h : 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) :
    2 ≤ min ((j + K - i) % K) ((i + K - j) % K) := by
  rwa [min_comm]

private lemma add_tick_raw {K a : ℕ} {X : Finset ℕ}
    (hX : ∀ i ∈ X, i < K)
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))
    (ha : a < K)
    (hf : ∀ i ∈ X, 2 ≤ min ((i + K - a) % K) ((a + K - i) % K)) :
    (∀ i ∈ insert a X, i < K) ∧
    (∀ i ∈ insert a X, ∀ j ∈ insert a X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) ∧
    (insert a X).card = X.card + 1 := by
  have hn : a ∉ X := fun he => far_ne (hf a he) rfl
  refine ⟨?_, ?_, card_insert_of_notMem hn⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | e
    · exact ha
    · exact hX i e
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl | e
    · rcases mem_insert.mp hj with rfl | d
      · exact (ne rfl).elim
      · exact far_symm (hf j d)
    · rcases mem_insert.mp hj with rfl | d
      · exact hf i e
      · exact hsep i e j d ne

private lemma pack_bound_raw {K : ℕ} (hk : 9 ≤ K) {X : Finset ℕ}
    (hX : ∀ i ∈ X, i < K)
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) :
    2 * X.card ≤ K := by
  let f (i : ℕ) := (i + 1) % K
  have form (i) (hi : i ∈ X) : f i = if i + 1 < K then i + 1 else i + 1 - K :=
    rem_cases (by have := hX i hi; omega)
  have size : (X.image f).card = X.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    have := hX i hi
    have := hX j hj
    rw [form i hi, form j hj] at eq
    split_ifs at eq <;> omega
  have dis : Disjoint X (X.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi e
    obtain ⟨j, hj, ej⟩ := mem_image.mp e
    have bi := hX i hi
    have bj := hX j hj
    rw [form j hj] at ej
    have ne : i ≠ j := by split_ifs at ej <;> omega
    have q := hsep i hi j hj ne
    rw [residue bi bj, residue bj bi] at q
    split_ifs at ej q <;> omega
  have sub : X ∪ X.image f ⊆ range K := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with e | e
    · exact hX i e
    · obtain ⟨j, _, rfl⟩ := mem_image.mp e
      exact Nat.mod_lt _ (by omega)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis, size, card_range] at le
  omega

private lemma close_turn {K p q : ℕ} (hk : 9 ≤ K) (hp : p < 2 * K) (hq : q < 2 * K)
    (h : ¬ 2 ≤ min ((p % K + K - q % K) % K) ((q % K + K - p % K) % K))
    (a : 2 ≤ (q + 2 * K - p) % (2 * K)) (b : (q + 2 * K - p) % (2 * K) + 2 ≤ 2 * K) :
    K ≤ (q + 2 * K - p) % (2 * K) + 1 ∧ (q + 2 * K - p) % (2 * K) ≤ K + 1 := by
  have u := Nat.mod_lt p (show 0 < K by omega)
  have v := Nat.mod_lt q (show 0 < K by omega)
  rw [residue u v, residue v u, rem_cases hp, rem_cases hq] at h
  rw [residue hq hp] at a b ⊢
  split_ifs at h a b ⊢ <;> omega

private lemma near_half_of_max_rank {n N K : ℕ} (hk : K = 2 * n - 1) (hn : 5 ≤ n)
    (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (_size : 2 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (opp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (v : Fin N) (hv : v ∈ P)
    (hr : n - 2 ≤ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card))
    (y : Fin N) (hy : y ∈ P) (z : Fin N) (hz : z ∈ P) (vy : v ≠ y) (vz : v ≠ z)
    (h2 : 2 ≤ (d v z + 2 * K - d y v) % (2 * K))
    (h2' : (d v z + 2 * K - d y v) % (2 * K) + 2 ≤ 2 * K) :
    K ≤ (d v z + 2 * K - d y v) % (2 * K) + 1 ∧ (d v z + 2 * K - d y v) % (2 * K) ≤ K + 1 := by
  have hk9 : 9 ≤ K := by omega
  let S := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)))
  have non : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨X, hx, he⟩ := exists_mem_eq_sup S non card
  obtain ⟨sub, sep⟩ := mem_filter.mp hx
  have free (i) (hi : i ∈ X) := mem_filter.mp (mem_powerset.mp sub hi)
  have hX : ∀ i ∈ X, i < K := fun i hi => mem_range.mp (free i hi).1
  apply close_turn hk9 (bd y hy v hv) (bd v hv z hz) _ h2 h2'
  have proj : d y v % K = d v y % K := by
    rcases opp v hv y hy vy with h | h
    · rw [← h, Nat.add_mod_right]
    · rw [← h, Nat.add_mod_right]
  rw [proj]
  intro f
  obtain ⟨hXy, hsepy, cy⟩ := add_tick_raw hX sep (Nat.mod_lt (d v y) (by omega))
    (fun i hi => (free i hi).2 y hy vy.symm)
  have ff (i) (hi : i ∈ insert (d v y % K) X) :
      2 ≤ min ((i + K - d v z % K) % K) ((d v z % K + K - i) % K) := by
    rcases mem_insert.mp hi with rfl | hi
    · exact f
    · exact (free i hi).2 z hz vz.symm
  obtain ⟨hXz, hsepz, cz⟩ := add_tick_raw hXy hsepy (Nat.mod_lt (d v z) (by omega)) ff
  have bad := pack_bound_raw hk9 hXz hsepz
  rw [cz, cy] at bad
  rw [he] at hr
  omega

private lemma narrow_exists_rot {n N K : ℕ} (hk : K = 2 * n - 1) (hn : 5 ≤ n)
    (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (size : 2 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (opp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2 * K - d x y) % (2 * K)
      let b := (d z x + 2 * K - d y z) % (2 * K)
      let c := (d x y + 2 * K - d z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K))
    (v₀ : Fin N) (hv₀ : v₀ ∈ P)
    (hr : n - 2 ≤ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v₀ →
      2 ≤ min ((i + K - d v₀ w % K) % K) ((d v₀ w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card)) :
    ∃ c < 2 * K, ∀ w ∈ P, w ≠ v₀ → d v₀ w = c ∨ d v₀ w = (c + 1) % (2 * K) := by
  have close : ∀ y ∈ P, ∀ z ∈ P, y ≠ v₀ → z ≠ v₀ →
      (d v₀ z + 2 * K - d v₀ y) % (2 * K) = 0 ∨
      (d v₀ z + 2 * K - d v₀ y) % (2 * K) = 1 ∨
      (d v₀ z + 2 * K - d v₀ y) % (2 * K) = 2 * K - 1 := by
    intro y hy z hz hy0 hz0
    by_cases hyz : y = z
    · subst hyz
      rw [residue (bd v₀ hv₀ y hy) (bd v₀ hv₀ y hy), if_pos le_rfl, Nat.sub_self]
      left; rfl
    · have ht := tri y hy v₀ hv₀ z hz hy0 hz0.symm hyz
      dsimp only at ht
      have h2 : 2 ≤ (d v₀ z + 2 * K - d y v₀) % (2 * K) ∧
          (d v₀ z + 2 * K - d y v₀) % (2 * K) + 2 ≤ 2 * K := by
        rcases ht with h | h <;> omega
      have hnh := near_half_of_max_rank hk hn d P size bd opp v₀ hv₀ hr y hy z hz hy0.symm hz0.symm h2.1 h2.2
      rw [residue (bd v₀ hv₀ z hz) (bd y hy v₀ hv₀)] at hnh
      rw [residue (bd v₀ hv₀ z hz) (bd v₀ hv₀ y hy)]
      rcases opp v₀ hv₀ y hy hy0.symm with hop | hop <;>
        have hby := bd v₀ hv₀ y hy <;>
        have hbz := bd v₀ hv₀ z hz <;>
        split_ifs at hnh ⊢ <;> omega
  have hne : (P.erase v₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv₀]; omega
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀P : w₀ ∈ P := (Finset.mem_erase.mp hw₀).2
  have hw₀ne : w₀ ≠ v₀ := (Finset.mem_erase.mp hw₀).1
  set u₀ := d v₀ w₀
  have hu₀ : u₀ < 2 * K := bd v₀ hv₀ w₀ hw₀P
  by_cases hpred : ∃ w₁ ∈ P, w₁ ≠ v₀ ∧ d v₀ w₁ = (u₀ + 2 * K - 1) % (2 * K)
  · obtain ⟨w₁, hw₁P, hw₁ne, hu₁⟩ := hpred
    refine ⟨(u₀ + 2 * K - 1) % (2 * K), Nat.mod_lt _ (by omega), ?_⟩
    intro w hw hne_w
    have h1 := close w₁ hw₁P w hw hw₁ne hne_w
    have h0 := close w₀ hw₀P w hw hw₀ne hne_w
    have hbw := bd v₀ hv₀ w hw
    rw [hu₁] at h1
    rw [residue hbw hu₀] at h0
    by_cases hu0_pos : 1 ≤ u₀
    · have hmod1 : (u₀ + 2 * K - 1) % (2 * K) = u₀ - 1 := by
        rw [residue hu₀ (by omega), if_pos hu0_pos]
      rw [hmod1] at h1 ⊢
      rw [residue hbw (by omega)] at h1
      rw [show u₀ - 1 + 1 = u₀ by omega, Nat.mod_eq_of_lt hu₀]
      split_ifs at h1 h0 <;> omega
    · have hu0_zero : u₀ = 0 := by omega
      have hmod1 : (u₀ + 2 * K - 1) % (2 * K) = 2 * K - 1 := by
        rw [hu0_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at h1 ⊢
      rw [residue hbw (by omega)] at h1
      rw [hu0_zero] at h0
      rw [show 2 * K - 1 + 1 = 2 * K by omega, Nat.mod_self]
      split_ifs at h1 h0 <;> omega
  · refine ⟨u₀, hu₀, ?_⟩
    intro w hw hne_w
    have h0 := close w₀ hw₀P w hw hw₀ne hne_w
    have hbw := bd v₀ hv₀ w hw
    rw [residue hbw hu₀] at h0
    rcases h0 with h0 | h0 | h0
    · left; split_ifs at h0 <;> omega
    · right
      have hm : (u₀ + 1) % (2 * K) = if u₀ + 1 < 2 * K then u₀ + 1 else 0 := by
        by_cases hlt : u₀ + 1 < 2 * K
        · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
        · rw [if_neg hlt, show u₀ + 1 = 2 * K by omega, Nat.mod_self]
      rw [hm]
      split_ifs at h0 ⊢ <;> omega
    · exfalso
      apply hpred
      refine ⟨w, hw, hne_w, ?_⟩
      rw [residue hu₀ (by omega)]
      split_ifs at h0 ⊢ <;> omega

private lemma rot_preserves {K N : ℕ} (hK : 3 ≤ K) (c : ℕ) (hc : c < 2 * K)
    (d d₁ : Fin N → Fin N → ℕ) (hd₁ : ∀ x y, d₁ x y = (d x y + 2 * K - c) % (2 * K))
    (P : Finset (Fin N))
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (opp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2 * K - d x y) % (2 * K)
      let b := (d z x + 2 * K - d y z) % (2 * K)
      let c := (d x y + 2 * K - d z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) :
    (∀ x ∈ P, ∀ y ∈ P, d₁ x y < 2 * K) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d₁ y x + K = d₁ x y ∨ d₁ x y + K = d₁ y x) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d₁ y z + 2 * K - d₁ x y) % (2 * K)
      let b := (d₁ z x + 2 * K - d₁ y z) % (2 * K)
      let c := (d₁ x y + 2 * K - d₁ z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) ∧
    (∀ v ∈ P,
      ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
        Finset.card) ≤
      ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + K - d₁ v w % K) % K) ((d₁ v w % K + K - i) % K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
        Finset.card)) := by
  have hbd₁ : ∀ x ∈ P, ∀ y ∈ P, d₁ x y < 2 * K := fun x _ y _ => by
    rw [hd₁]; exact Nat.mod_lt _ (by omega)
  have hopp₁ : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d₁ y x + K = d₁ x y ∨ d₁ x y + K = d₁ y x := by
    intro x hx y hy hxy
    rw [hd₁ x y, hd₁ y x, residue (bd x hx y hy) hc, residue (bd y hy x hx) hc]
    rcases opp x hx y hy hxy with h | h <;> split_ifs <;> omega
  have hshift_diff : ∀ p q, p < 2 * K → q < 2 * K →
      ((q + 2 * K - c) % (2 * K) + 2 * K - (p + 2 * K - c) % (2 * K)) % (2 * K) =
      (q + 2 * K - p) % (2 * K) := by
    intro p q hp hq
    rw [residue hp hc, residue hq hc]
    rw [residue (by split_ifs <;> omega) (by split_ifs <;> omega), residue hq hp]
    split_ifs <;> omega
  have htri₁ : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d₁ y z + 2 * K - d₁ x y) % (2 * K)
      let b := (d₁ z x + 2 * K - d₁ y z) % (2 * K)
      let c := (d₁ x y + 2 * K - d₁ z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K) := by
    intro x hx y hy z hz hxy hyz hxz
    dsimp only
    rw [hd₁ y z, hd₁ x y, hd₁ z x]
    rw [hshift_diff _ _ (bd x hx y hy) (bd y hy z hz),
        hshift_diff _ _ (bd y hy z hz) (bd z hz x hx),
        hshift_diff _ _ (bd z hz x hx) (bd x hx y hy)]
    exact tri x hx y hy z hz hxy hyz hxz
  refine ⟨hbd₁, hopp₁, htri₁, ?_⟩
  intro v hv
  let ck := c % K
  have hck : ck < K := Nat.mod_lt c (by omega)
  let rot : ℕ → ℕ := fun i => (i + K - ck) % K
  have hrot_lt : ∀ i, rot i < K := fun i => Nat.mod_lt _ (by omega)
  have hrot_inj : ∀ i < K, ∀ j < K, rot i = rot j → i = j := by
    intro i hi j hj heq
    dsimp only [rot] at heq
    rw [residue hi hck, residue hj hck] at heq
    split_ifs at heq <;> omega
  have hrot_dist : ∀ i < K, ∀ j < K,
      ((rot i + K - rot j) % K) = (i + K - j) % K := by
    intro i hi j hj
    dsimp only [rot]
    rw [residue hi hck, residue hj hck]
    rw [residue (by split_ifs <;> omega) (by split_ifs <;> omega), residue hi hj]
    split_ifs <;> omega
  have hd₁_mod : ∀ x ∈ P, ∀ y ∈ P, d₁ x y % K = rot (d x y % K) := by
    intro x hx y hy
    rw [hd₁ x y]
    dsimp only [rot, ck]
    have hdx := bd x hx y hy
    rw [residue hdx hc]
    by_cases hle : c ≤ d x y
    · rw [if_pos hle, rem_cases (by omega), rem_cases hdx, rem_cases hc,
          residue (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs <;> omega
    · rw [if_neg hle, rem_cases (by omega), rem_cases hdx, rem_cases hc,
          residue (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs <;> omega
  let C0 := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)))
  let C1 := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d₁ v w % K) % K) ((d₁ v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)))
  have hnon0 : C0.Nonempty := ⟨∅, by simp [C0]⟩
  obtain ⟨X, hXC0, hsup0⟩ := exists_mem_eq_sup C0 hnon0 card
  change C0.sup card ≤ C1.sup card
  rw [hsup0]
  obtain ⟨hsubX, hsepX⟩ := mem_filter.mp hXC0
  have hX_mem : ∀ i ∈ X, i < K ∧ ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K) := by
    intro i hi
    have hf := mem_filter.mp (mem_powerset.mp hsubX hi)
    exact ⟨mem_range.mp hf.1, hf.2⟩
  let X' := X.image rot
  have hX'_card : X'.card = X.card :=
    card_image_of_injOn (fun i hi j hj heq => hrot_inj i (hX_mem i hi).1 j (hX_mem j hj).1 heq)
  have hX'_mem : X' ∈ C1 := by
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (hrot_lt i), ?_⟩
      intro w hw hne
      rw [hd₁_mod v hv w hw, hrot_dist i (hX_mem i hi).1 (d v w % K) (Nat.mod_lt _ (by omega)),
          hrot_dist (d v w % K) (Nat.mod_lt _ (by omega)) i (hX_mem i hi).1]
      exact (hX_mem i hi).2 w hw hne
    · intro u hu u' hu' hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hu'
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [hrot_dist i (hX_mem i hi).1 j (hX_mem j hj).1,
          hrot_dist j (hX_mem j hj).1 i (hX_mem i hi).1]
      exact hsepX i hi j hj hij
  rw [← hX'_card]
  exact Finset.le_sup hX'_mem

private lemma tri_two_same {K Pdir D Dopp : ℕ} (hK : 3 ≤ K)
    (hP : Pdir < 2 * K) (hD : D < 2 * K) (hDo : Dopp < 2 * K)
    (hopp : Dopp + K = D ∨ D + K = Dopp)
    (hdist : 2 ≤ min ((Pdir % K + K - D % K) % K) ((D % K + K - Pdir % K) % K)) :
    let a := (D + 2 * K - Pdir) % (2 * K)
    let b := (Dopp + 2 * K - D) % (2 * K)
    let c := (Pdir + 2 * K - Dopp) % (2 * K)
    (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
    (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K) := by
  intro a b c
  have hp_lt : Pdir % K < K := Nat.mod_lt Pdir (by omega)
  have hd_lt : D % K < K := Nat.mod_lt D (by omega)
  have hsep := cdist_ge_two hp_lt hd_lt hdist
  have hPcase : Pdir = Pdir % K ∨ Pdir = Pdir % K + K := by
    by_cases h : Pdir < K
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hDcase : D = D % K ∨ D = D % K + K := by
    by_cases h : D < K
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha : a = if Pdir ≤ D then D - Pdir else D + 2 * K - Pdir := residue hD hP
  have hb : b = K := by
    dsimp only [b]
    rw [residue hDo hD]
    rcases hopp with h | h
    · rw [if_neg (by omega)]; omega
    · rw [if_pos (by omega)]; omega
  have hc : c = if Dopp ≤ Pdir then Pdir - Dopp else Pdir + 2 * K - Dopp := residue hP hDo
  rw [ha, hb, hc]
  rcases hPcase with hPe | hPe <;> rcases hDcase with hDe | hDe <;> rcases hopp with hO | hO <;>
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    try (rw [if_pos (by omega)]; rw [if_pos (by omega)]; omega)
    try (rw [if_pos (by omega)]; rw [if_neg (by omega)]; omega)
    try (rw [if_neg (by omega)]; rw [if_pos (by omega)]; omega)
    try (rw [if_neg (by omega)]; rw [if_neg (by omega)]; omega)

private lemma tri_cyc {K a b c : ℕ}
    (h : (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
         (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) :
    (2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K ∧ 2 ≤ a ∧ a ≤ K) ∨
    (K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K ∧ K ≤ a ∧ a + 2 ≤ 2 * K) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h3, h4, h5, h6, h1, h2⟩
  · exact Or.inr ⟨h3, h4, h5, h6, h1, h2⟩

private lemma clone_sigma_sub {α : Type} [DecidableEq α] {K : ℕ} (hK : 3 ≤ K)
    (d : α → α → ℕ) (P Q : Finset α) (hQP : Q ⊆ P)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (rev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2 * K - d x y) % (2 * K)
      let b := (d z x + 2 * K - d y z) % (2 * K)
      let c := (d x y + 2 * K - d z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K))
    (r : α → ℕ) (S : Q → Finset ℕ)
    (hS_sub : ∀ v : Q, ∀ i ∈ S v, i < K ∧ ∀ w ∈ P, w ≠ v.1 →
      2 ≤ min ((i + K - d v.1 w % K) % K) ((d v.1 w % K + K - i) % K))
    (hS_ind : ∀ v : Q, ∀ i ∈ S v, ∀ j ∈ S v, i ≠ j →
      2 ≤ min ((i + K - j) % K) ((j + K - i) % K))
    (hS_card : ∀ v : Q, (S v).card = r v.1) :
    ∃ (d' : (Σ v : Q, Fin (r v.1) → Bool) → (Σ v : Q, Fin (r v.1) → Bool) → ℕ),
      (∀ x y, d' x y < 2 * K) ∧
      (∀ x y, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        let a := (d' y z + 2 * K - d' x y) % (2 * K)
        let b := (d' z x + 2 * K - d' y z) % (2 * K)
        let c := (d' x y + 2 * K - d' z x) % (2 * K)
        (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
        (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) ∧
      (∀ x y, x.1 ≠ y.1 → d' x y = d x.1.1 y.1.1) ∧
      (∀ x y, x.1 = y.1 → x ≠ y → ∀ w ∈ P, w ≠ x.1.1 →
        2 ≤ min ((d' x y % K + K - d x.1.1 w % K) % K)
                ((d x.1.1 w % K + K - d' x y % K) % K)) := by
  let s : ∀ v : Q, Fin (r v.1) → ℕ := fun v k => ((S v).equivFinOfCardEq (hS_card v)).symm k
  have hs_mem : ∀ (v : Q) (k : Fin (r v.1)), s v k ∈ S v := fun v k =>
    (((S v).equivFinOfCardEq (hS_card v)).symm k).2
  have hs_lt : ∀ (v : Q) (k : Fin (r v.1)), s v k < K := fun v k =>
    (hS_sub v (s v k) (hs_mem v k)).1
  have hs_inj : ∀ (v : Q), Function.Injective (s v) := fun v k1 k2 h => by
    have hsub : ((S v).equivFinOfCardEq (hS_card v)).symm k1 = ((S v).equivFinOfCardEq (hS_card v)).symm k2 :=
      Subtype.ext h
    exact ((S v).equivFinOfCardEq (hS_card v)).symm.injective hsub
  let firstDiff : ∀ {m : ℕ} (f g : Fin m → Bool), f ≠ g → Fin m := fun {m} f g hne =>
    Finset.min' (Finset.univ.filter fun k : Fin m => f k ≠ g k) (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      funext k
      by_contra hk
      have hmem : k ∈ Finset.univ.filter (fun j : Fin m => f j ≠ g j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty k hmem)
  have firstDiff_spec : ∀ {m : ℕ} (f g : Fin m → Bool) (hne : f ≠ g),
      f (firstDiff f g hne) ≠ g (firstDiff f g hne) ∧
      ∀ j : Fin m, j < firstDiff f g hne → f j = g j := by
    intro m f g hne
    constructor
    · exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun k : Fin m => f k ≠ g k) _)).2
    · intro j hj
      by_contra hne_j
      have hle : firstDiff f g hne ≤ j := Finset.min'_le (Finset.univ.filter fun k : Fin m => f k ≠ g k) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
      exact absurd (Fin.le_def.mp hle) (by have := Fin.lt_def.mp hj; omega)
  have firstDiff_symm : ∀ {m : ℕ} (f g : Fin m → Bool) (hne : f ≠ g),
      firstDiff g f hne.symm = firstDiff f g hne := by
    intro m f g hne
    dsimp only [firstDiff]
    congr 1
    ext k
    simp [ne_comm]
  let V := Σ v : Q, (Fin (r v.1) → Bool)
  let dV : V → V → ℕ := fun a b =>
    if h : a.1 = b.1 then
      if hne : a.2 = (h ▸ b.2) then 0
      else
        let k := firstDiff a.2 (h ▸ b.2) hne
        if a.2 k = false then s a.1 k else s a.1 k + K
    else d a.1.1 b.1.1
  have hdV_diff : ∀ a b : V, a.1 ≠ b.1 → dV a b = d a.1.1 b.1.1 := fun a b h => by
    dsimp only [dV]; rw [dif_neg h]
  have hdV_same : ∀ (v : Q) (f g : Fin (r v.1) → Bool) (hne : f ≠ g),
      dV ⟨v, f⟩ ⟨v, g⟩ = if f (firstDiff f g hne) = false then s v (firstDiff f g hne) else s v (firstDiff f g hne) + K := by
    intro v f g hne
    dsimp only [dV]; rw [dif_pos rfl, dif_neg hne]
  have hdV_lt : ∀ a b : V, dV a b < 2 * K := fun a b => by
    dsimp only [dV]
    split_ifs with h1 h2 h3
    · omega
    · have := hs_lt a.1 (firstDiff a.2 (h1 ▸ b.2) h2); omega
    · have := hs_lt a.1 (firstDiff a.2 (h1 ▸ b.2) h2); omega
    · exact bd a.1.1 (hQP a.1.2) b.1.1 (hQP b.1.2)
  have hdV_rev : ∀ a b : V, a ≠ b → dV b a + K = dV a b ∨ dV a b + K = dV b a := by
    intro a b hab
    rcases a with ⟨v, f⟩; rcases b with ⟨w, g⟩
    by_cases hvw : v = w
    · subst hvw
      have hfg : f ≠ g := fun h => hab (by rw [h])
      rw [hdV_same v f g hfg, hdV_same v g f hfg.symm, firstDiff_symm f g hfg]
      have hdiff := (firstDiff_spec f g hfg).1
      cases hf : f (firstDiff f g hfg) <;> cases hg : g (firstDiff f g hfg)
      · rw [hf, hg] at hdiff; exact absurd rfl hdiff
      · simp only [ite_true, ite_false, Bool.true_eq_false]; exact Or.inr trivial
      · simp only [ite_true, ite_false, Bool.true_eq_false]; exact Or.inl trivial
      · rw [hf, hg] at hdiff; exact absurd rfl hdiff
    · rw [hdV_diff ⟨v, f⟩ ⟨w, g⟩ hvw, hdV_diff ⟨w, g⟩ ⟨v, f⟩ (Ne.symm hvw)]
      exact rev v.1 (hQP v.2) w.1 (hQP w.2) (fun h => hvw (Subtype.ext h))
  have hdV_tri : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
      let t1 := (dV b c + 2 * K - dV a b) % (2 * K)
      let t2 := (dV c a + 2 * K - dV b c) % (2 * K)
      let t3 := (dV a b + 2 * K - dV c a) % (2 * K)
      (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
      (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K) := by
    have hcase2 : ∀ (v w : Q) (f g : Fin (r v.1) → Bool) (h : Fin (r w.1) → Bool),
        v ≠ w → f ≠ g →
        let a : V := ⟨v, f⟩; let b : V := ⟨v, g⟩; let c : V := ⟨w, h⟩
        let t1 := (dV b c + 2 * K - dV a b) % (2 * K)
        let t2 := (dV c a + 2 * K - dV b c) % (2 * K)
        let t3 := (dV a b + 2 * K - dV c a) % (2 * K)
        (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
        (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K) := by
      intro v w f g h hvw hfg a b c
      have hab_val : dV a b % K = s v (firstDiff f g hfg) := by
        dsimp only [a, b]
        rw [hdV_same v f g hfg]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v _)
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v _)]
      have hbc_val : dV b c = d v.1 w.1 := hdV_diff b c hvw
      have hca_val : dV c a = d w.1 v.1 := hdV_diff c a hvw.symm
      have hvw_ne : v.1 ≠ w.1 := fun heq => hvw (Subtype.ext heq)
      have hdist : 2 ≤ min ((dV a b % K + K - dV b c % K) % K) ((dV b c % K + K - dV a b % K) % K) := by
        rw [hab_val, hbc_val]
        exact (hS_sub v (s v (firstDiff f g hfg)) (hs_mem v (firstDiff f g hfg))).2 w.1 (hQP w.2) hvw_ne.symm
      exact tri_two_same hK (hdV_lt a b) (hdV_lt b c) (hdV_lt c a)
        (by rw [hbc_val, hca_val]; exact rev v.1 (hQP v.2) w.1 (hQP w.2) hvw_ne) hdist
    have hcase3 : ∀ (v : Q) (f g h : Fin (r v.1) → Bool)
        (hfg : f ≠ g) (hgh : g ≠ h) (hfh : f ≠ h),
        firstDiff f h hfh < firstDiff f g hfg →
        let a : V := ⟨v, f⟩; let b : V := ⟨v, g⟩; let c : V := ⟨v, h⟩
        let t1 := (dV b c + 2 * K - dV a b) % (2 * K)
        let t2 := (dV c a + 2 * K - dV b c) % (2 * K)
        let t3 := (dV a b + 2 * K - dV c a) % (2 * K)
        (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
        (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K) := by
      intro v f g h hfg hgh hfh hlt a b c
      set k := firstDiff f h hfh
      set k' := firstDiff f g hfg
      have hfg_k : f k = g k := (firstDiff_spec f g hfg).2 k hlt
      have hgh_eq : firstDiff g h hgh = k := by
        apply le_antisymm
        · exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            rw [← hfg_k]; exact (firstDiff_spec f h hfh).1⟩)
        · by_contra hgt
          push Not at hgt
          have h1 : f (firstDiff g h hgh) = g (firstDiff g h hgh) :=
            (firstDiff_spec f g hfg).2 _ (lt_trans hgt hlt)
          have h2 : f (firstDiff g h hgh) = h (firstDiff g h hgh) :=
            (firstDiff_spec f h hfh).2 _ hgt
          exact (firstDiff_spec g h hgh).1 (h1.symm.trans h2)
      have hbc_opp : dV c a + K = dV b c ∨ dV b c + K = dV c a := by
        dsimp only [a, b, c]
        rw [hdV_same v g h hgh, hdV_same v h f hfh.symm, hgh_eq, firstDiff_symm f h hfh]
        have hdiff := (firstDiff_spec f h hfh).1
        rw [← hfg_k]
        cases hf : f k <;> cases hh : h k
        · rw [hf, hh] at hdiff; exact absurd rfl hdiff
        · simp only [ite_true, ite_false, Bool.true_eq_false, k]; exact Or.inr trivial
        · simp only [ite_true, ite_false, Bool.true_eq_false, k]; exact Or.inl trivial
        · rw [hf, hh] at hdiff; exact absurd rfl hdiff
      have hab_mod : dV a b % K = s v k' := by
        dsimp only [a, b]; rw [hdV_same v f g hfg]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v k')
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v k')]
      have hbc_mod : dV b c % K = s v k := by
        dsimp only [b, c]; rw [hdV_same v g h hgh, hgh_eq]
        split_ifs
        · exact Nat.mod_eq_of_lt (hs_lt v k)
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v k)]
      have hdist : 2 ≤ min ((dV a b % K + K - dV b c % K) % K) ((dV b c % K + K - dV a b % K) % K) := by
        rw [hab_mod, hbc_mod]
        exact hS_ind v (s v k') (hs_mem v k') (s v k) (hs_mem v k)
          (fun heq => hlt.ne' (hs_inj v heq))
      exact tri_two_same hK (hdV_lt a b) (hdV_lt b c) (hdV_lt c a) hbc_opp hdist
    intro a b c hab hbc hac
    rcases a with ⟨v1, f1⟩; rcases b with ⟨v2, f2⟩; rcases c with ⟨v3, f3⟩
    by_cases h12 : v1 = v2
    · subst h12
      by_cases h13 : v1 = v3
      · subst h13
        have hf12 : f1 ≠ f2 := fun h => hab (by rw [h])
        have hf23 : f2 ≠ f3 := fun h => hbc (by rw [h])
        have hf13 : f1 ≠ f3 := fun h => hac (by rw [h])
        set k12 := firstDiff f1 f2 hf12 with hk12
        set k23 := firstDiff f2 f3 hf23 with hk23
        set k13 := firstDiff f1 f3 hf13 with hk13
        rcases lt_trichotomy k13 k12 with hlt | heq | hgt
        · exact hcase3 v1 f1 f2 f3 hf12 hf23 hf13 hlt
        · have hlt23 : firstDiff f2 f1 hf12.symm < k23 := by
            rw [firstDiff_symm f1 f2 hf12, ← hk12]
            by_contra hle
            push Not at hle
            rcases lt_or_eq_of_le hle with hlt' | heq'
            · have h1 := (firstDiff_spec f1 f2 hf12).2 k23 (hk12 ▸ hlt')
              have h2 := (firstDiff_spec f1 f3 hf13).2 k23 (hk13 ▸ heq.symm ▸ hlt')
              exact (firstDiff_spec f2 f3 hf23).1 (h1.symm.trans h2)
            · have d12 : f1 k12 ≠ f2 k12 := (firstDiff_spec f1 f2 hf12).1
              have d13 : f1 k13 ≠ f3 k13 := (firstDiff_spec f1 f3 hf13).1
              have d23 : f2 k23 ≠ f3 k23 := (firstDiff_spec f2 f3 hf23).1
              rw [heq] at d13; rw [heq'] at d23
              cases hf1 : f1 k12 <;> cases hf2 : f2 k12 <;> cases hf3 : f3 k12
              all_goals
                first
                | exact d12 (hf1.trans hf2.symm)
                | exact d13 (hf1.trans hf3.symm)
                | exact d23 (hf2.trans hf3.symm)
          exact tri_cyc (tri_cyc (hcase3 v1 f2 f3 f1 hf23 hf13.symm hf12.symm hlt23))
        · have hlt32 : firstDiff f3 f2 hf23.symm < firstDiff f3 f1 hf13.symm := by
            rw [firstDiff_symm f2 f3 hf23, firstDiff_symm f1 f3 hf13]
            have h23_le : k23 ≤ k12 := Finset.min'_le _ k12 (Finset.mem_filter.mpr ⟨Finset.mem_univ k12, by
              have h13_k := (firstDiff_spec f1 f3 hf13).2 k12 hgt
              rw [← h13_k]; exact (firstDiff_spec f1 f2 hf12).1.symm⟩)
            exact lt_of_le_of_lt h23_le hgt
          exact tri_cyc (hcase3 v1 f3 f1 f2 hf13.symm hf12 hf23.symm hlt32)
      · exact hcase2 v1 v3 f1 f2 f3 h13 (fun h => hab (by rw [h]))
    · by_cases h23 : v2 = v3
      · subst h23
        exact tri_cyc (tri_cyc (hcase2 v2 v1 f2 f3 f1 (Ne.symm h12) (fun h => hbc (by rw [h]))))
      · by_cases h13 : v1 = v3
        · subst h13
          exact tri_cyc (hcase2 v1 v2 f3 f1 f2 h12 (fun h => hac (by rw [h])))
        · rw [hdV_diff ⟨v1, f1⟩ ⟨v2, f2⟩ h12, hdV_diff ⟨v2, f2⟩ ⟨v3, f3⟩ h23, hdV_diff ⟨v3, f3⟩ ⟨v1, f1⟩ (Ne.symm h13)]
          exact tri v1.1 (hQP v1.2) v2.1 (hQP v2.2) v3.1 (hQP v3.2)
            (fun h => h12 (Subtype.ext h)) (fun h => h23 (Subtype.ext h)) (fun h => h13 (Subtype.ext h))
  refine ⟨dV, hdV_lt, hdV_rev, hdV_tri, hdV_diff, ?_⟩
  intro x y hxyeq hne w hw hwx
  rcases x with ⟨v1, f1⟩; rcases y with ⟨v2, f2⟩
  dsimp only at hxyeq hwx
  subst hxyeq
  have hfne : f1 ≠ f2 := fun h => hne (by rw [h])
  rw [hdV_same v1 f1 f2 hfne]
  have hmem := hS_sub v1 (s v1 (firstDiff f1 f2 hfne)) (hs_mem v1 (firstDiff f1 f2 hfne))
  have hmod : (if f1 (firstDiff f1 f2 hfne) = false then s v1 (firstDiff f1 f2 hfne)
      else s v1 (firstDiff f1 f2 hfne) + K) % K = s v1 (firstDiff f1 f2 hfne) := by
    split_ifs
    · exact Nat.mod_eq_of_lt (hs_lt v1 _)
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (hs_lt v1 _)]
  rw [hmod]
  exact hmem.2 w hw hwx

private lemma interval_card_le_pow {V : Type*} {K a m : ℕ} (_hK : 3 ≤ K) (ham : a + 2 * m ≤ K)
    (d' : V → V → ℕ) (S : Finset V)
    (bd : ∀ x ∈ S, ∀ y ∈ S, d' x y < 2 * K)
    (opp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x)
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
      let t1 := (d' y z + 2 * K - d' x y) % (2 * K)
      let t2 := (d' z x + 2 * K - d' y z) % (2 * K)
      let t3 := (d' x y + 2 * K - d' z x) % (2 * K)
      (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
      (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K))
    (hrange : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ≤ d' x y % K ∧ d' x y % K < a + 2 * m) :
    S.card ≤ 2 ^ m := by
  classical
  let f (x : V) (i : Fin m) : Bool :=
    decide (∃ y ∈ S, x ≠ y ∧ (d' x y = a + 2 * i.val ∨ d' x y = a + 2 * i.val + 1))
  have hinj : Set.InjOn f S := by
    intro x hx y hy heq
    by_contra hne
    have hdir : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d' u v < K → f u = f v → False := by
      intro u hu v hv huv hlt heq_uv
      have hrg := hrange u hu v hv huv
      rw [Nat.mod_eq_of_lt hlt] at hrg
      let i : Fin m := ⟨(d' u v - a) / 2, by omega⟩
      have hfu : f u i = true := by
        apply decide_eq_true
        refine ⟨v, hv, huv, ?_⟩
        dsimp only [i]
        omega
      have hfv : f v i = true := by rw [← heq_uv]; exact hfu
      obtain ⟨w, hw, hvw, hdw⟩ := of_decide_eq_true hfv
      have huw : u ≠ w := by
        rintro rfl
        rcases opp u hu v hv huv with hop | hop <;> omega
      have htri := tri u hu v hv w hw huv hvw huw
      dsimp only at htri
      have hbuv := bd u hu v hv
      have hbvw := bd v hv w hw
      have hres : (d' v w + 2 * K - d' u v) % (2 * K) =
          if d' u v ≤ d' v w then d' v w - d' u v else d' v w + 2 * K - d' u v :=
        residue hbvw hbuv
      have huv_val : d' u v = a + 2 * i.val ∨ d' u v = a + 2 * i.val + 1 := by
        dsimp only [i]; omega
      rcases huv_val with huv_val | huv_val <;> rcases hdw with hdw | hdw
      all_goals
        rcases htri with ⟨ht1, ht1_le, _⟩ | ⟨ht1, ht1_le, _⟩
        · rw [hres] at ht1 ht1_le
          rw [huv_val, hdw] at ht1 ht1_le
          split_ifs at ht1 ht1_le <;> omega
        · rw [hres] at ht1 ht1_le
          rw [huv_val, hdw] at ht1 ht1_le
          split_ifs at ht1 ht1_le <;> omega
    rcases opp x hx y hy hne with hop | hop
    · have hlt : d' y x < K := by have := bd x hx y hy; omega
      exact hdir y hy x hx (Ne.symm hne) hlt heq.symm
    · have hlt : d' x y < K := by have := bd y hy x hx; omega
      exact hdir x hx y hy hne hlt heq
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

private lemma narrow_unweighted_bound {V' : Type*} [Fintype V'] [DecidableEq V']
    {K n : ℕ} (hk : K = 2 * n - 1) (hn : 7 ≤ n)
    (d' : V' → V' → ℕ)
    (hd'_lt : ∀ x y, d' x y < 2 * K)
    (hd'_rev : ∀ x y, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x)
    (hd'_tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let t1 := (d' y z + 2 * K - d' x y) % (2 * K)
      let t2 := (d' z x + 2 * K - d' y z) % (2 * K)
      let t3 := (d' x y + 2 * K - d' z x) % (2 * K)
      (2 ≤ t1 ∧ t1 ≤ K ∧ 2 ≤ t2 ∧ t2 ≤ K ∧ 2 ≤ t3 ∧ t3 ≤ K) ∨
      (K ≤ t1 ∧ t1 + 2 ≤ 2 * K ∧ K ≤ t2 ∧ t2 + 2 ≤ 2 * K ∧ K ≤ t3 ∧ t3 + 2 ≤ 2 * K))
    (isB : V' → Bool)
    (hRR : ∀ x y : V', isB x = false → isB y = false → x ≠ y → 2 ≤ d' x y % K ∧ d' x y % K ≤ K - 2)
    (hBB : ∀ x y : V', isB x = true → isB y = true → x ≠ y → 3 ≤ d' x y % K ∧ d' x y % K ≤ K - 1)
    (hRB : ∀ x y : V', isB x = false → isB y = true → 2 ≤ d' x y ∧ d' x y ≤ K - 1) :
    Fintype.card V' ≤ 2 ^ (n - 3) + 2 ^ (n - 2) := by
  let R := (Finset.univ : Finset V').filter (fun x => isB x = false)
  let B := (Finset.univ : Finset V').filter (fun x => isB x = true)
  let PR := R.filter (fun x => ∃ y : V', x ≠ y ∧ d' x y = 2)
  have hPR_bound : PR.card ≤ 2 ^ (n - 3) := by
    apply interval_card_le_pow (K := K) (a := 4) (m := n - 3) (by omega) (by omega) d' PR
      (fun x _ y _ => hd'_lt x y) (fun x _ y _ h => hd'_rev x y h) (fun x _ y _ z _ => hd'_tri x y z)
    intro x hx y hy hxy
    obtain ⟨hxR, z, hxz, hdxz⟩ := mem_filter.mp hx
    obtain ⟨hyR, w, hyw, hdyw⟩ := mem_filter.mp hy
    have hm := hRR x y (mem_filter.mp hxR).2 (mem_filter.mp hyR).2 hxy
    have hno23 : ∀ u v z0 : V', u ≠ v → u ≠ z0 → d' u z0 = 2 → d' v u ≠ 2 ∧ d' v u ≠ 3 := by
      intro u v z0 huv huz hduz
      by_cases hvz : v = z0
      · subst hvz
        rcases hd'_rev u v huv with h | h <;> omega
      · have ht := hd'_tri v u z0 (Ne.symm huv) huz hvz
        dsimp only at ht
        rw [hduz, residue (by omega) (hd'_lt v u)] at ht
        rcases ht with ⟨ht1, ht2, _⟩ | ⟨ht1, ht2, _⟩ <;> split_ifs at ht1 ht2 <;> omega
    have h1 := hno23 x y z hxy hxz hdxz
    have h2 := hno23 y x w (Ne.symm hxy) hyw hdyw
    have hmod : d' x y % K = if d' x y < K then d' x y else d' y x := by
      rcases hd'_rev x y hxy with h | h
      · have hlt : d' y x < K := by have := hd'_lt x y; omega
        rw [if_neg (by omega), ← h, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      · have hlt : d' x y < K := by have := hd'_lt y x; omega
        rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    rw [hmod] at hm ⊢
    split_ifs at hm ⊢ <;> omega
  have hS_bound : ((R \ PR) ∪ B).card ≤ 2 ^ (n - 2) := by
    apply interval_card_le_pow (K := K) (a := 3) (m := n - 2) (by omega) (by omega) d' ((R \ PR) ∪ B)
      (fun x _ y _ => hd'_lt x y) (fun x _ y _ h => hd'_rev x y h) (fun x _ y _ z _ => hd'_tri x y z)
    intro x hx y hy hxy
    have hmod_sym : d' y x % K = d' x y % K := by
      rcases hd'_rev x y hxy with h | h
      · rw [← h, Nat.add_mod_right]
      · rw [← h, Nat.add_mod_right]
    rcases mem_union.mp hx with hxRP | hxB <;> rcases mem_union.mp hy with hyRP | hyB
    · obtain ⟨hxR, hxPR⟩ := mem_sdiff.mp hxRP
      obtain ⟨hyR, hyPR⟩ := mem_sdiff.mp hyRP
      have hm := hRR x y (mem_filter.mp hxR).2 (mem_filter.mp hyR).2 hxy
      have hne2_xy : d' x y ≠ 2 := fun h => hxPR (mem_filter.mpr ⟨hxR, y, hxy, h⟩)
      have hne2_yx : d' y x ≠ 2 := fun h => hyPR (mem_filter.mpr ⟨hyR, x, Ne.symm hxy, h⟩)
      have hmod : d' x y % K = if d' x y < K then d' x y else d' y x := by
        rcases hd'_rev x y hxy with h | h
        · have hlt : d' y x < K := by have := hd'_lt x y; omega
          rw [if_neg (by omega), ← h, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have hlt : d' x y < K := by have := hd'_lt y x; omega
          rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
      rw [hmod] at hm ⊢
      split_ifs at hm ⊢ <;> omega
    · obtain ⟨hxR, hxPR⟩ := mem_sdiff.mp hxRP
      have hd := hRB x y (mem_filter.mp hxR).2 (mem_filter.mp hyB).2
      have hne2_xy : d' x y ≠ 2 := fun h => hxPR (mem_filter.mpr ⟨hxR, y, hxy, h⟩)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · obtain ⟨hyR, hyPR⟩ := mem_sdiff.mp hyRP
      have hd := hRB y x (mem_filter.mp hyR).2 (mem_filter.mp hxB).2
      have hne2_yx : d' y x ≠ 2 := fun h => hyPR (mem_filter.mpr ⟨hyR, x, Ne.symm hxy, h⟩)
      rw [← hmod_sym, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hm := hBB x y (mem_filter.mp hxB).2 (mem_filter.mp hyB).2 hxy
      omega
  have hcov : (Finset.univ : Finset V') ⊆ PR ∪ ((R \ PR) ∪ B) := by
    intro x _
    cases hxB : isB x
    · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, hxB⟩
      by_cases hxPR : x ∈ PR
      · exact mem_union_left _ hxPR
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hxR, hxPR⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxB⟩))
  have hu := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le PR ((R \ PR) ∪ B)
  have hu2 := Finset.card_union_le (R \ PR) B
  have hs : (R \ PR).card ≤ R.card := Finset.card_le_card Finset.sdiff_subset
  rw [Finset.card_univ] at hu
  omega

private lemma narrow_center_step {n N K : ℕ} (hk : K = 2 * n - 1) (hn : 7 ≤ n)
    (d₁ : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (v₀ : Fin N) (hv₀ : v₀ ∈ P)
    (bd₁ : ∀ x ∈ P, ∀ y ∈ P, d₁ x y < 2 * K)
    (opp₁ : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d₁ y x + K = d₁ x y ∨ d₁ x y + K = d₁ y x)
    (tri₁ : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d₁ y z + 2 * K - d₁ x y) % (2 * K)
      let b := (d₁ z x + 2 * K - d₁ y z) % (2 * K)
      let c := (d₁ x y + 2 * K - d₁ z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K))
    (hd₁_01 : ∀ w ∈ P, w ≠ v₀ → d₁ v₀ w = 0 ∨ d₁ v₀ w = 1)
    (r r₁ : Fin N → ℕ)
    (hr_le : r v₀ ≤ n - 2)
    (hr_r₁ : ∀ v ∈ P, r v ≤ r₁ v)
    (S : P.erase v₀ → Finset ℕ)
    (hS_sub : ∀ v : P.erase v₀, ∀ i ∈ S v, i < K ∧ ∀ w ∈ P, w ≠ v.1 →
      2 ≤ min ((i + K - d₁ v.1 w % K) % K) ((d₁ v.1 w % K + K - i) % K))
    (hS_ind : ∀ v : P.erase v₀, ∀ i ∈ S v, ∀ j ∈ S v, i ≠ j →
      2 ≤ min ((i + K - j) % K) ((j + K - i) % K))
    (hS_card : ∀ v : P.erase v₀, (S v).card = r₁ v.1) :
    (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  let Q := P.erase v₀
  obtain ⟨d', hd'_lt, hd'_rev, hd'_tri, hd'_diff, hd'_same⟩ :=
    clone_sigma_sub (by omega) d₁ P Q (Finset.erase_subset _ _) bd₁ opp₁ tri₁ r₁ S hS_sub hS_ind hS_card
  let V' := Σ v : Q, (Fin (r₁ v.1) → Bool)
  let isB : V' → Bool := fun x => decide (d₁ v₀ x.1.1 = 1)
  have hVcard : Fintype.card V' ≤ 2 ^ (n - 3) + 2 ^ (n - 2) := by
    apply narrow_unweighted_bound hk hn d' hd'_lt hd'_rev hd'_tri isB
    · intro x y hxB hyB hxy
      have hxQ : x.1.1 ∈ P ∧ x.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp x.1.2; exact ⟨h.2, h.1⟩
      have hyQ : y.1.1 ∈ P ∧ y.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp y.1.2; exact ⟨h.2, h.1⟩
      have hdx0 : d₁ v₀ x.1.1 = 0 := by
        rcases hd₁_01 x.1.1 hxQ.1 hxQ.2 with h0 | h1
        · exact h0
        · simp [isB, h1] at hxB
      have hdy0 : d₁ v₀ y.1.1 = 0 := by
        rcases hd₁_01 y.1.1 hyQ.1 hyQ.2 with h0 | h1
        · exact h0
        · simp [isB, h1] at hyB
      have hd₁_xv0 : d₁ x.1.1 v₀ = K := by
        rcases opp₁ v₀ hv₀ x.1.1 hxQ.1 hxQ.2.symm with h | h <;> omega
      by_cases hv : x.1 = y.1
      · have hdist := hd'_same x y hv hxy v₀ hv₀ hxQ.2.symm
        rw [hd₁_xv0, Nat.mod_self] at hdist
        have hlt := Nat.mod_lt (d' x y) (show 0 < K by omega)
        rw [residue hlt (by omega), residue (by omega) hlt] at hdist
        split_ifs at hdist <;> omega
      · rw [hd'_diff x y hv]
        have hxy1 : x.1.1 ≠ y.1.1 := fun h => hv (Subtype.ext h)
        have hdyv0 : d₁ y.1.1 v₀ = K := by
          rcases opp₁ v₀ hv₀ y.1.1 hyQ.1 hyQ.2.symm with h | h <;> omega
        have ht := tri₁ v₀ hv₀ x.1.1 hxQ.1 y.1.1 hyQ.1 hxQ.2.symm hxy1 hyQ.2.symm
        dsimp only at ht
        set u := d₁ x.1.1 y.1.1
        have hu_lt : u < 2 * K := bd₁ x.1.1 hxQ.1 y.1.1 hyQ.1
        rw [hdx0, hdyv0, residue hu_lt (by omega), residue (by omega) hu_lt, residue (by omega) (by omega)] at ht
        rw [rem_cases hu_lt]
        rcases ht with ⟨ht1, ht2, ht3, ht4, _, _⟩ | ⟨ht1, ht2, ht3, ht4, _, _⟩ <;>
          split_ifs at ht1 ht2 ht3 ht4 ⊢ <;> omega
    · intro x y hxB hyB hxy
      have hxQ : x.1.1 ∈ P ∧ x.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp x.1.2; exact ⟨h.2, h.1⟩
      have hyQ : y.1.1 ∈ P ∧ y.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp y.1.2; exact ⟨h.2, h.1⟩
      have hdx1 : d₁ v₀ x.1.1 = 1 := by simpa [isB] using hxB
      have hdy1 : d₁ v₀ y.1.1 = 1 := by simpa [isB] using hyB
      have hd₁_xv0 : d₁ x.1.1 v₀ = K + 1 := by
        rcases opp₁ v₀ hv₀ x.1.1 hxQ.1 hxQ.2.symm with h | h <;> omega
      by_cases hv : x.1 = y.1
      · have hdist := hd'_same x y hv hxy v₀ hv₀ hxQ.2.symm
        rw [hd₁_xv0, show (K + 1) % K = 1 by rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hdist
        have hlt := Nat.mod_lt (d' x y) (show 0 < K by omega)
        rw [residue hlt (by omega), residue (by omega) hlt] at hdist
        split_ifs at hdist <;> omega
      · rw [hd'_diff x y hv]
        have hxy1 : x.1.1 ≠ y.1.1 := fun h => hv (Subtype.ext h)
        have hdyv0 : d₁ y.1.1 v₀ = K + 1 := by
          rcases opp₁ v₀ hv₀ y.1.1 hyQ.1 hyQ.2.symm with h | h <;> omega
        have ht := tri₁ v₀ hv₀ x.1.1 hxQ.1 y.1.1 hyQ.1 hxQ.2.symm hxy1 hyQ.2.symm
        dsimp only at ht
        set u := d₁ x.1.1 y.1.1
        have hu_lt : u < 2 * K := bd₁ x.1.1 hxQ.1 y.1.1 hyQ.1
        rw [hdx1, hdyv0, residue hu_lt (by omega), residue (by omega) hu_lt, residue (by omega) (by omega)] at ht
        rw [rem_cases hu_lt]
        rcases ht with ⟨ht1, ht2, ht3, ht4, _, _⟩ | ⟨ht1, ht2, ht3, ht4, _, _⟩ <;>
          split_ifs at ht1 ht2 ht3 ht4 ⊢ <;> omega
    · intro x y hxB hyB
      have hxQ : x.1.1 ∈ P ∧ x.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp x.1.2; exact ⟨h.2, h.1⟩
      have hyQ : y.1.1 ∈ P ∧ y.1.1 ≠ v₀ := by
        have h := Finset.mem_erase.mp y.1.2; exact ⟨h.2, h.1⟩
      have hdx0 : d₁ v₀ x.1.1 = 0 := by
        rcases hd₁_01 x.1.1 hxQ.1 hxQ.2 with h0 | h1
        · exact h0
        · simp [isB, h1] at hxB
      have hdy1 : d₁ v₀ y.1.1 = 1 := by simpa [isB] using hyB
      have hxy_ne : x.1 ≠ y.1 := fun h => by rw [h, hdy1] at hdx0; omega
      have hxy1 : x.1.1 ≠ y.1.1 := fun h => hxy_ne (Subtype.ext h)
      have hdyv0 : d₁ y.1.1 v₀ = K + 1 := by
        rcases opp₁ v₀ hv₀ y.1.1 hyQ.1 hyQ.2.symm with h | h <;> omega
      rw [hd'_diff x y hxy_ne]
      have ht := tri₁ v₀ hv₀ x.1.1 hxQ.1 y.1.1 hyQ.1 hxQ.2.symm hxy1 hyQ.2.symm
      dsimp only at ht
      set u := d₁ x.1.1 y.1.1
      have hu_lt : u < 2 * K := bd₁ x.1.1 hxQ.1 y.1.1 hyQ.1
      rw [hdx0, hdyv0, residue hu_lt (by omega), residue (by omega) hu_lt, residue (by omega) (by omega)] at ht
      rcases ht with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ | ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ <;>
        split_ifs at ht1 ht2 ht3 ht4 ht5 ht6 <;> omega
  have hVsum : Fintype.card V' = ∑ v ∈ Q, 2 ^ r₁ v := by
    rw [Fintype.card_sigma]
    calc ∑ v : Q, Fintype.card (Fin (r₁ v.1) → Bool)
        = ∑ v : Q, 2 ^ r₁ v.1 := Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ v ∈ Q, 2 ^ r₁ v := Finset.sum_coe_sort Q (fun v => 2 ^ r₁ v)
  have hsumQ : ∑ v ∈ Q, 2 ^ r v ≤ 2 ^ (n - 3) + 2 ^ (n - 2) := by
    calc ∑ v ∈ Q, 2 ^ r v ≤ ∑ v ∈ Q, 2 ^ r₁ v := by
          apply Finset.sum_le_sum
          intro v hv
          exact Nat.pow_le_pow_right (by decide) (hr_r₁ v (Finset.erase_subset _ _ hv))
      _ ≤ 2 ^ (n - 3) + 2 ^ (n - 2) := by rw [← hVsum]; exact hVcard
  have hsumP : ∑ v ∈ P, 2 ^ r v = 2 ^ r v₀ + ∑ v ∈ Q, 2 ^ r v := by
    rw [← Finset.add_sum_erase _ _ hv₀]
  have hr₀_pow : 2 ^ r v₀ ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by decide) hr_le
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  omega

private lemma narrow_center_bound {n N K : ℕ} (hk : K = 2 * n - 1) (hn : 7 ≤ n)
    (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (hcard : 5 ≤ P.card)
    (bd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K)
    (opp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2 * K - d x y) % (2 * K)
      let b := (d z x + 2 * K - d y z) % (2 * K)
      let c := (d x y + 2 * K - d z x) % (2 * K)
      (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
      (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K))
    (bound : ∀ v ∈ P, ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card) ≤ n - 2)
    (v₀ : Fin N) (hv₀ : v₀ ∈ P)
    (hr₀ : n - 2 ≤ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v₀ →
      2 ≤ min ((i + K - d v₀ w % K) % K) ((d v₀ w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card)) :
    (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
    Finset.card)
  change ∀ v ∈ P, r v ≤ n - 2 at bound
  change n - 2 ≤ r v₀ at hr₀
  change (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)
  obtain ⟨c, hc, hrot⟩ := narrow_exists_rot hk (by omega) d P (by omega) bd opp tri v₀ hv₀ hr₀
  let d₁ : Fin N → Fin N → ℕ := fun x y => (d x y + 2 * K - c) % (2 * K)
  obtain ⟨bd₁, opp₁, tri₁, hr₁⟩ := rot_preserves (by omega) c hc d d₁ (fun _ _ => rfl) P bd opp tri
  let r₁ (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d₁ v w % K) % K) ((d₁ v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
    Finset.card)
  change ∀ v ∈ P, r v ≤ r₁ v at hr₁
  have hd₁_01 : ∀ w ∈ P, w ≠ v₀ → d₁ v₀ w = 0 ∨ d₁ v₀ w = 1 := by
    intro w hw hne
    dsimp only [d₁]
    rcases hrot w hw hne with h | h
    · rw [h, residue hc hc, if_pos le_rfl, Nat.sub_self]; left; rfl
    · rw [h]
      by_cases hlt : c + 1 < 2 * K
      · rw [Nat.mod_eq_of_lt hlt, residue (by omega) hc, if_pos (by omega)]; right; omega
      · rw [show c + 1 = 2 * K by omega, Nat.mod_self, residue (by omega) hc, if_neg (by omega)]; right; omega
  have hexS : ∀ v : P.erase v₀, ∃ Sv : Finset ℕ,
      (∀ i ∈ Sv, i < K ∧ ∀ w ∈ P, w ≠ v.1 →
        2 ≤ min ((i + K - d₁ v.1 w % K) % K) ((d₁ v.1 w % K + K - i) % K)) ∧
      (∀ i ∈ Sv, ∀ j ∈ Sv, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)) ∧
      Sv.card = r₁ v.1 := fun v => by
    let C := ((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v.1 →
      2 ≤ min ((i + K - d₁ v.1 w % K) % K) ((d₁ v.1 w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))
    have hne : C.Nonempty := ⟨∅, by simp [C]⟩
    obtain ⟨Sv, hSC, hcard⟩ := Finset.exists_mem_eq_sup C hne Finset.card
    rcases Finset.mem_filter.mp hSC with ⟨hsub, hind⟩
    refine ⟨Sv, ?_, hind, ?_⟩
    · intro i hi
      have hf := Finset.mem_filter.mp (Finset.mem_powerset.mp hsub hi)
      exact ⟨Finset.mem_range.mp hf.1, hf.2⟩
    · exact hcard.symm
  let S : P.erase v₀ → Finset ℕ := fun v => (hexS v).choose
  exact narrow_center_step hk hn d₁ P v₀ hv₀ bd₁ opp₁ tri₁ hd₁_01 r r₁ (bound v₀ hv₀) hr₁ S
    (fun v => (hexS v).choose_spec.1) (fun v => (hexS v).choose_spec.2.1) (fun v => (hexS v).choose_spec.2.2)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1.H3 := by
  intro h6 hn7 hge8 n N K hk hn d P hcard bd opp tri prime gap r bound one
  by_cases hnar : (P.filter (fun v => n - 2 ≤ r v)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hnar
    obtain ⟨hv₀P, hr₀⟩ := Finset.mem_filter.mp hv₀
    exact narrow_center_bound hk hn d P hcard bd opp tri bound v₀ hv₀P hr₀
  · have hle3 : ∀ v ∈ P, r v ≤ n - 3 := by
      intro v hv
      have hnot : ¬ (n - 2 ≤ r v) := fun h => hnar ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
      have hb := bound v hv
      omega
    by_cases hc5 : P.card = 5
    · calc (∑ v ∈ P, 2 ^ r v)
          ≤ ∑ _v ∈ P, 2 ^ (n - 3) := Finset.sum_le_sum fun v hv =>
            Nat.pow_le_pow_right (by decide) (hle3 v hv)
        _ = 5 * 2 ^ (n - 3) := by simp [hc5]
        _ = 2 ^ (n - 1) + 2 ^ (n - 3) := by
            rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
    · by_cases hc6 : P.card = 6
      · exact h6 hk hn d P hc6 bd opp tri prime gap hle3
      · have h7 : 7 ≤ P.card := by omega
        by_cases hn7_eq : n = 7
        · subst hn7_eq
          have hK13 : K = 13 := by omega
          subst hK13
          have h80 : 2 ^ (7 - 1) + 2 ^ (7 - 3) = 80 := by norm_num
          rw [h80]
          exact hn7 d P h7 bd opp tri prime gap hle3
        · exact hge8 hk (by omega) d P h7 bd opp tri prime gap hle3

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1