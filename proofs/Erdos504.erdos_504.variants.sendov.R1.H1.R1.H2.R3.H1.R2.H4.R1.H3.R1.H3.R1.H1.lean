import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Six-center non-narrow prime configurations for Sendov

Proves `OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1.H1`:
for any `n ≥ 7`, `K = 2n - 1`, and 6-point valid angle configuration `P` with
`∀ v ∈ P, r v ≤ n - 3`, the weighted sum satisfies `∑ v ∈ P, 2 ^ r v ≤ 2 ^ (n - 1) + 2 ^ (n - 3)`.

Key steps:
1. For any `v ∈ P` with `r v ≥ n - 3`, the 1-neighborhood `U K (S v) = S v ∪ (S v + 1) (mod K)`
   of the incident slope set `S v` is disjoint from `X ∪ (X + 1)` for a maximal independent set `X`
   of size `n - 3`, forcing `|U K (S v)| ≤ 5`.
2. Any 6-point configuration where 5 vertices satisfy `|U K (S v)| ≤ 5` is impossible for every
   `K ≥ 5`: by 2-gap shrinking (`c, c+1 ∉ S(P)` maps `K ↦ K - 1` preserving all constraints),
   it reduces to `K = 5` or a no-2-gap configuration with `6 ≤ K ≤ 17`, which is refuted by
   symmetry reduction and finite kernel verification.
3. Hence at most 4 of the 6 vertices can have `r v = n - 3`, giving
   `∑ v ∈ P, 2 ^ r v ≤ 4 * 2 ^ (n - 3) + 2 * 2 ^ (n - 4) = 5 * 2 ^ (n - 3) = 2 ^ (n - 1) + 2 ^ (n - 3)`.
-/

namespace SendovH1

open Finset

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

private lemma succMod_inj {K a b : ℕ} (_hK : 1 ≤ K) (ha : a < K) (hb : b < K)
    (heq : (a + 1) % K = (b + 1) % K) : a = b := by
  rw [rem_cases (by omega : a + 1 < 2 * K), rem_cases (by omega : b + 1 < 2 * K)] at heq
  split_ifs at heq <;> omega

private def U (K : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S ∪ S.image (fun s => (s + 1) % K)

private lemma U_mono {K : ℕ} {S T : Finset ℕ} (h : S ⊆ T) : U K S ⊆ U K T :=
  Finset.union_subset_union h (Finset.image_subset_image h)

private lemma U_subset_range {K : ℕ} (hK : 1 ≤ K) {S : Finset ℕ} (hS : ∀ s ∈ S, s < K) :
    U K S ⊆ Finset.range K := by
  intro t ht
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp ht with h1 | h2
  · exact hS t h1
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
    exact Nat.mod_lt _ (by omega)

private lemma uSize_le_five_of_rank_ge {n N K : ℕ} (hk : K = 2 * n - 1) (hn : 5 ≤ n)
    (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (v : Fin N) (_hv : v ∈ P)
    (hr : n - 3 ≤ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
      Finset.card)) :
    (U K ((P.erase v).image (fun w => d v w % K))).card ≤ 5 := by
  have hK9 : 9 ≤ K := by omega
  let C := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K)))
  have hne : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨X, hXC, hcard⟩ := Finset.exists_mem_eq_sup C hne Finset.card
  rw [hcard] at hr
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hXC
  have hX : ∀ i ∈ X, i < K ∧ ∀ w ∈ P, w ≠ v →
      2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K) := by
    intro i hi
    have hf := Finset.mem_filter.mp (Finset.mem_powerset.mp hsub hi)
    exact ⟨Finset.mem_range.mp hf.1, hf.2⟩
  let f : ℕ → ℕ := fun i => (i + 1) % K
  have hXf_card : (X.image f).card = X.card :=
    Finset.card_image_of_injOn (fun i hi j hj heq =>
      succMod_inj (by omega) (hX i hi).1 (hX j hj).1 heq)
  have hXdisj : Disjoint X (X.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    have bi := (hX i hi).1
    have bj := (hX j hj).1
    dsimp only [f] at heq
    rw [rem_cases (by omega : j + 1 < 2 * K)] at heq
    have hij : i ≠ j := by split_ifs at heq <;> omega
    have q := hsep i hi j hj hij
    rw [residue bi bj, residue bj bi] at q
    split_ifs at heq q <;> omega
  let Y := X ∪ X.image f
  have hY_card : Y.card = 2 * X.card := by
    rw [Finset.card_union_of_disjoint hXdisj, hXf_card]; omega
  let S := (P.erase v).image (fun w => d v w % K)
  have hS_lt : ∀ s ∈ S, s < K := by
    intro s hs
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.mod_lt _ (by omega)
  have hXS : ∀ i ∈ X, ∀ s ∈ S, 2 ≤ min ((i + K - s) % K) ((s + K - i) % K) := by
    intro i hi s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    have hwe := Finset.mem_erase.mp hw
    exact (hX i hi).2 w hwe.2 hwe.1
  have hYU_disj : Disjoint Y (U K S) := by
    apply Finset.disjoint_left.mpr
    intro t htY htU
    rcases Finset.mem_union.mp htY with htX | htXf
    · rcases Finset.mem_union.mp htU with htS | htSf
      · have q := hXS t htX t htS
        simp at q
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htSf
        have bs := hS_lt s hs
        have q := hXS ((s + 1) % K) htX s hs
        have bt := (hX ((s + 1) % K) htX).1
        rw [residue bt bs, residue bs bt] at q
        rw [rem_cases (by omega : s + 1 < 2 * K)] at q
        split_ifs at q <;> omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htXf
      have bi := (hX i hi).1
      rcases Finset.mem_union.mp htU with htS | htSf
      · have q := hXS i hi (f i) htS
        have bt := hS_lt (f i) htS
        rw [residue bi bt, residue bt bi] at q
        simp only [f, rem_cases (by omega : i + 1 < 2 * K)] at q
        split_ifs at q <;> omega
      · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp htSf
        have his : i = s := succMod_inj (by omega) bi (hS_lt s hs) heq.symm
        subst his
        have q := hXS i hi i hs
        simp at q
  have hsubR : Y ∪ U K S ⊆ Finset.range K := by
    apply Finset.union_subset
    · apply Finset.union_subset
      · intro i hi; exact Finset.mem_range.mpr (hX i hi).1
      · intro t ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact U_subset_range (by omega) hS_lt
  have hle := Finset.card_le_card hsubR
  rw [Finset.card_union_of_disjoint hYU_disj, hY_card, Finset.card_range] at hle
  change (U K S).card ≤ 5
  omega

private def validTri (K dxy dyz dzx : ℕ) : Prop :=
  let a := (dyz + 2 * K - dxy) % (2 * K)
  let b := (dzx + 2 * K - dyz) % (2 * K)
  let c := (dxy + 2 * K - dzx) % (2 * K)
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)

private def slopes6 (K : ℕ) (D : Fin 6 → Fin 6 → ℕ) (i : Fin 6) : Finset ℕ :=
  (Finset.univ.erase i).image (fun j => D i j % K)

private structure Config6 (K : ℕ) (D : Fin 6 → Fin 6 → ℕ) : Prop where
  bd : ∀ i j : Fin 6, i ≠ j → D i j < 2 * K
  opp : ∀ i j : Fin 6, i ≠ j → D j i + K = D i j ∨ D i j + K = D j i
  tri : ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l → validTri K (D i j) (D j l) (D l i)
  u5 : ∀ i : Fin 6, i.val < 5 → (U K (slopes6 K D i)).card ≤ 5

private def no2gap (K : ℕ) (D : Fin 6 → Fin 6 → ℕ) : Prop :=
  ∀ c < K, ∃ i j : Fin 6, i ≠ j ∧ (D i j % K = c ∨ D i j % K = (c + 1) % K)

private lemma mod_K_symm {K : ℕ} {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    {i j : Fin 6} (hij : i ≠ j) : D i j % K = D j i % K := by
  rcases hc.opp i j hij with h | h
  · rw [← h, Nat.add_mod_right]
  · rw [← h, Nat.add_mod_right]

private lemma rot_config6 {K : ℕ} (hK : 3 ≤ K) {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    (c : ℕ) (hck : c < 2 * K) :
    let D₁ : Fin 6 → Fin 6 → ℕ := fun i j => (D i j + 2 * K - c) % (2 * K)
    Config6 K D₁ ∧ (no2gap K D → no2gap K D₁) := by
  intro D₁
  have hbd₁ : ∀ i j : Fin 6, i ≠ j → D₁ i j < 2 * K := fun i j _ =>
    Nat.mod_lt _ (by omega)
  have hopp₁ : ∀ i j : Fin 6, i ≠ j → D₁ j i + K = D₁ i j ∨ D₁ i j + K = D₁ j i := by
    intro i j hij
    dsimp only [D₁]
    rw [residue (hc.bd i j hij) hck, residue (hc.bd j i hij.symm) hck]
    rcases hc.opp i j hij with h | h <;> split_ifs <;> omega
  have hshift_diff : ∀ p q, p < 2 * K → q < 2 * K →
      ((q + 2 * K - c) % (2 * K) + 2 * K - (p + 2 * K - c) % (2 * K)) % (2 * K) =
      (q + 2 * K - p) % (2 * K) := by
    intro p q hp hq
    rw [residue hp hck, residue hq hck]
    rw [residue (by split_ifs <;> omega) (by split_ifs <;> omega), residue hq hp]
    split_ifs <;> omega
  have htri₁ : ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l →
      validTri K (D₁ i j) (D₁ j l) (D₁ l i) := by
    intro i j l hij hjl hil
    unfold validTri
    dsimp only [D₁]
    rw [hshift_diff _ _ (hc.bd i j hij) (hc.bd j l hjl),
        hshift_diff _ _ (hc.bd j l hjl) (hc.bd l i hil.symm),
        hshift_diff _ _ (hc.bd l i hil.symm) (hc.bd i j hij)]
    exact hc.tri i j l hij hjl hil
  let ck := c % K
  have hck_lt : ck < K := Nat.mod_lt c (by omega)
  let rot : ℕ → ℕ := fun s => (s + K - ck) % K
  have hrot_inj : ∀ a < K, ∀ b < K, rot a = rot b → a = b := by
    intro a ha b hb heq
    dsimp only [rot] at heq
    rw [residue ha hck_lt, residue hb hck_lt] at heq
    split_ifs at heq <;> omega
  have hD₁_mod : ∀ i j : Fin 6, i ≠ j → D₁ i j % K = rot (D i j % K) := by
    intro i j hij
    dsimp only [D₁, rot, ck]
    have hdx := hc.bd i j hij
    rw [residue hdx hck]
    by_cases hle : c ≤ D i j
    · rw [if_pos hle, rem_cases (by omega), rem_cases hdx, rem_cases hck,
          residue (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs <;> omega
    · rw [if_neg hle, rem_cases (by omega), rem_cases hdx, rem_cases hck,
          residue (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs <;> omega
  have hrot_succ : ∀ s < K, (rot s + 1) % K = rot ((s + 1) % K) := by
    intro s hs
    dsimp only [rot]
    rw [residue hs hck_lt, rem_cases (by omega : s + 1 < 2 * K)]
    split_ifs with h1 h2
    · rw [residue (by omega) hck_lt, rem_cases (by omega)]
      split_ifs <;> omega
    · rw [residue (by omega) hck_lt, rem_cases (by omega)]
      split_ifs <;> omega
    · rw [residue (by omega) hck_lt, rem_cases (by omega)]
      split_ifs <;> omega
    · rw [residue (by omega) hck_lt, rem_cases (by omega)]
      split_ifs <;> omega
  have hu5₁ : ∀ i : Fin 6, i.val < 5 → (U K (slopes6 K D₁ i)).card ≤ 5 := by
    intro i hi
    have hS_eq : slopes6 K D₁ i = (slopes6 K D i).image rot := by
      ext t
      simp only [slopes6, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hji, rfl⟩
        exact ⟨D i j % K, ⟨j, hji, rfl⟩, (hD₁_mod i j hji.symm).symm⟩
      · rintro ⟨s, ⟨j, hji, rfl⟩, rfl⟩
        exact ⟨j, hji, hD₁_mod i j hji.symm⟩
    have hU_eq : U K (slopes6 K D₁ i) = (U K (slopes6 K D i)).image rot := by
      rw [hS_eq]
      ext t
      simp only [U, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨u, ⟨s, hs, rfl⟩, rfl⟩)
        · exact ⟨s, Or.inl hs, rfl⟩
        · have hs_lt : s < K := by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
            exact Nat.mod_lt _ (by omega)
          exact ⟨(s + 1) % K, Or.inr ⟨s, hs, rfl⟩, (hrot_succ s hs_lt).symm⟩
      · rintro ⟨u, hu | ⟨s, hs, rfl⟩, rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · have hs_lt : s < K := by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
            exact Nat.mod_lt _ (by omega)
          exact Or.inr ⟨rot s, ⟨s, hs, rfl⟩, hrot_succ s hs_lt⟩
    rw [hU_eq]
    calc ((U K (slopes6 K D i)).image rot).card
        ≤ (U K (slopes6 K D i)).card := Finset.card_image_le
      _ ≤ 5 := hc.u5 i hi
  refine ⟨⟨hbd₁, hopp₁, htri₁, hu5₁⟩, ?_⟩
  intro hng d hd
  let d0 := (d + ck) % K
  have hd0 : d0 < K := Nat.mod_lt _ (by omega)
  obtain ⟨i, j, hij, hcase⟩ := hng d0 hd0
  refine ⟨i, j, hij, ?_⟩
  rw [hD₁_mod i j hij]
  dsimp only [rot, d0] at hcase ⊢
  rcases hcase with h1 | h2
  · left
    rw [h1, rem_cases (by omega : d + ck < 2 * K), residue (by split_ifs <;> omega) hck_lt]
    split_ifs <;> omega
  · right
    rw [h2]
    have hmod : ((d + ck) % K + 1) % K = ((d + 1) % K + ck) % K := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm,
          Nat.add_mod (d + 1) ck, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have hd1_lt : (d + 1) % K < K := Nat.mod_lt _ (by omega)
    rw [rem_cases (by omega : (d + 1) % K + ck < 2 * K),
        residue (by split_ifs <;> omega) hck_lt]
    split_ifs <;> omega

private lemma refl_config6 {K : ℕ} (hK : 3 ≤ K) {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D) :
    let D₁ : Fin 6 → Fin 6 → ℕ := fun i j => (2 * K - D i j) % (2 * K)
    Config6 K D₁ ∧ (no2gap K D → no2gap K D₁) := by
  intro D₁
  have hbd₁ : ∀ i j : Fin 6, i ≠ j → D₁ i j < 2 * K := fun i j _ =>
    Nat.mod_lt _ (by omega)
  have hrefl_val : ∀ x, x < 2 * K → (2 * K - x) % (2 * K) = if x = 0 then 0 else 2 * K - x := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.mod_eq_of_lt (by omega)]
  have hopp₁ : ∀ i j : Fin 6, i ≠ j → D₁ j i + K = D₁ i j ∨ D₁ i j + K = D₁ j i := by
    intro i j hij
    have h1 := hc.bd i j hij
    have h2 := hc.bd j i hij.symm
    dsimp only [D₁]
    rw [hrefl_val _ h1, hrefl_val _ h2]
    rcases hc.opp i j hij with h | h <;> split_ifs <;> omega
  have hrefl_diff : ∀ p q, p < 2 * K → q < 2 * K →
      ((2 * K - q) % (2 * K) + 2 * K - (2 * K - p) % (2 * K)) % (2 * K) =
      (2 * K - (q + 2 * K - p) % (2 * K)) % (2 * K) := by
    intro p q hp hq
    by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
    · subst hp0 hq0; simp
    · subst hp0
      rw [hrefl_val 0 hp, if_pos rfl, hrefl_val q hq, if_neg hq0,
          residue (by omega) (by omega), residue hq (by omega),
          hrefl_val _ (by split_ifs <;> omega)]
      split_ifs <;> omega
    · subst hq0
      rw [hrefl_val p hp, if_neg hp0, hrefl_val 0 hq, if_pos rfl,
          residue (by omega) (by omega), residue (by omega) hp,
          hrefl_val _ (by split_ifs <;> omega)]
      split_ifs <;> omega
    · rw [hrefl_val p hp, if_neg hp0, hrefl_val q hq, if_neg hq0,
          residue (by omega) (by omega), residue hq hp,
          hrefl_val _ (by split_ifs <;> omega)]
      split_ifs <;> omega
  have htri₁ : ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l →
      validTri K (D₁ i j) (D₁ j l) (D₁ l i) := by
    intro i j l hij hjl hil
    unfold validTri
    dsimp only [D₁]
    rw [hrefl_diff _ _ (hc.bd i j hij) (hc.bd j l hjl),
        hrefl_diff _ _ (hc.bd j l hjl) (hc.bd l i hil.symm),
        hrefl_diff _ _ (hc.bd l i hil.symm) (hc.bd i j hij)]
    have ht := hc.tri i j l hij hjl hil
    unfold validTri at ht
    set a := (D j l + 2 * K - D i j) % (2 * K)
    set b := (D l i + 2 * K - D j l) % (2 * K)
    set c := (D i j + 2 * K - D l i) % (2 * K)
    have ha : a < 2 * K := Nat.mod_lt _ (by omega)
    have hb : b < 2 * K := Nat.mod_lt _ (by omega)
    have hc' : c < 2 * K := Nat.mod_lt _ (by omega)
    rw [hrefl_val a ha, hrefl_val b hb, hrefl_val c hc']
    rcases ht with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · right; split_ifs <;> omega
    · left; split_ifs <;> omega
  let negK : ℕ → ℕ := fun s => (K - s) % K
  have hD₁_mod : ∀ i j : Fin 6, i ≠ j → D₁ i j % K = negK (D i j % K) := by
    intro i j hij
    dsimp only [D₁, negK]
    have haux : ∀ x, x < 2 * K → ((2 * K - x) % (2 * K)) % K = (K - x % K) % K := by
      intro x hx
      by_cases h0 : x = 0
      · subst h0; simp
      · by_cases hKeq : x = K
        · rw [hKeq]; simp [show 2 * K - K = K by omega]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * K - x < 2 * K),
              rem_cases hx, rem_cases (by omega : 2 * K - x < 2 * K)]
          split_ifs
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · omega
    exact haux (D i j) (hc.bd i j hij)
  let invU : ℕ → ℕ := fun t => (K + 1 - t) % K
  have hu5₁ : ∀ i : Fin 6, i.val < 5 → (U K (slopes6 K D₁ i)).card ≤ 5 := by
    intro i hi
    have hsub : U K (slopes6 K D₁ i) ⊆ (U K (slopes6 K D i)).image invU := by
      intro t ht
      rw [Finset.mem_image]
      rcases Finset.mem_union.mp ht with htS | htSf
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htS
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hD₁_mod i j hji.symm]
        have hs : D i j % K < K := Nat.mod_lt _ (by omega)
        refine ⟨(D i j % K + 1) % K, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨D i j % K,
          Finset.mem_image.mpr ⟨j, hj, rfl⟩, rfl⟩), ?_⟩
        generalize D i j % K = s at hs
        dsimp only [invU, negK]
        rw [rem_cases (by omega : s + 1 < 2 * K)]
        split_ifs with h1
        · rw [show K + 1 - (s + 1) = K - s by omega]
        · have hsK : s = K - 1 := by omega
          subst hsK
          rw [show K + 1 - (K - 1 + 1 - K) = 1 + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), show K - (K - 1) = 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp htSf
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hD₁_mod i j hji.symm]
        have hs : D i j % K < K := Nat.mod_lt _ (by omega)
        refine ⟨D i j % K, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩), ?_⟩
        generalize D i j % K = s at hs
        dsimp only [invU, negK]
        by_cases h0 : s = 0
        · subst h0
          rw [show K + 1 - 0 = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega : K - s < K),
              show K - s + 1 = K + 1 - s by omega]
    calc (U K (slopes6 K D₁ i)).card
        ≤ ((U K (slopes6 K D i)).image invU).card := Finset.card_le_card hsub
      _ ≤ (U K (slopes6 K D i)).card := Finset.card_image_le
      _ ≤ 5 := hc.u5 i hi
  refine ⟨⟨hbd₁, hopp₁, htri₁, hu5₁⟩, ?_⟩
  intro hng c hc_lt
  let c0 := (K - 1 - c) % K
  have hc0_lt : c0 < K := Nat.mod_lt _ (by omega)
  obtain ⟨i, j, hij, hcase⟩ := hng c0 hc0_lt
  refine ⟨i, j, hij, ?_⟩
  rw [hD₁_mod i j hij]
  dsimp only [negK, c0] at hcase ⊢
  rw [Nat.mod_eq_of_lt (by omega : K - 1 - c < K)] at hcase
  rcases hcase with h1 | h2
  · right
    rw [h1]
    by_cases hlt : c + 1 < K
    · rw [Nat.mod_eq_of_lt hlt, show K - (K - 1 - c) = c + 1 by omega, Nat.mod_eq_of_lt hlt]
    · have hcK : c = K - 1 := by omega
      subst hcK
      rw [show K - 1 + 1 = K by omega, Nat.mod_self, show K - 1 - (K - 1) = 0 by omega,
          Nat.sub_zero, Nat.mod_self]
  · left
    rw [h2, rem_cases (by omega : K - 1 - c + 1 < 2 * K)]
    split_ifs with h1
    · rw [show K - (K - 1 - c + 1) = c by omega, Nat.mod_eq_of_lt hc_lt]
    · have hc0 : c = 0 := by omega
      subst hc0
      rw [show K - 1 - 0 + 1 - K = 0 by omega, Nat.sub_zero, Nat.mod_self]

private lemma perm_config6 {K : ℕ} {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    (σ : Equiv.Perm (Fin 6)) (hσ5 : σ 5 = 5) :
    let D₁ : Fin 6 → Fin 6 → ℕ := fun i j => D (σ i) (σ j)
    Config6 K D₁ ∧ (no2gap K D → no2gap K D₁) := by
  intro D₁
  have hbd₁ : ∀ i j : Fin 6, i ≠ j → D₁ i j < 2 * K := fun i j hij =>
    hc.bd (σ i) (σ j) (fun h => hij (σ.injective h))
  have hopp₁ : ∀ i j : Fin 6, i ≠ j → D₁ j i + K = D₁ i j ∨ D₁ i j + K = D₁ j i :=
    fun i j hij => hc.opp (σ i) (σ j) (fun h => hij (σ.injective h))
  have htri₁ : ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l →
      validTri K (D₁ i j) (D₁ j l) (D₁ l i) := fun i j l hij hjl hil =>
    hc.tri (σ i) (σ j) (σ l) (fun h => hij (σ.injective h))
      (fun h => hjl (σ.injective h)) (fun h => hil (σ.injective h))
  have hu5₁ : ∀ i : Fin 6, i.val < 5 → (U K (slopes6 K D₁ i)).card ≤ 5 := by
    intro i hi
    have hσi : (σ i).val < 5 := by
      have hne5 : σ i ≠ 5 := by
        intro h; have : i = 5 := σ.injective (h.trans hσ5.symm); omega
      have hlt6 := (σ i).isLt
      have hval : (σ i).val ≠ 5 := fun hv => hne5 (Fin.ext hv)
      omega
    have hSeq : slopes6 K D₁ i = slopes6 K D (σ i) := by
      ext s
      simp only [slopes6, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, D₁]
      constructor
      · rintro ⟨j, hji, rfl⟩
        exact ⟨σ j, fun h => hji (σ.injective h), rfl⟩
      · rintro ⟨j, hji, rfl⟩
        refine ⟨σ.symm j, fun h => hji ?_, by simp⟩
        rw [← h]; simp
    rw [hSeq]
    exact hc.u5 (σ i) hσi
  refine ⟨⟨hbd₁, hopp₁, htri₁, hu5₁⟩, ?_⟩
  intro hng c hc_lt
  obtain ⟨i, j, hij, hcase⟩ := hng c hc_lt
  refine ⟨σ.symm i, σ.symm j, fun h => hij (σ.symm.injective h), ?_⟩
  simpa [D₁] using hcase

private lemma shrink_2gap {K : ℕ} (hK : 6 ≤ K) {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    (c : ℕ) (hc_lt : c < K)
    (hgap : ∀ i j : Fin 6, i ≠ j → D i j % K ≠ c ∧ D i j % K ≠ (c + 1) % K) :
    ∃ D' : Fin 6 → Fin 6 → ℕ, Config6 (K - 1) D' := by
  let shift := (c + 2) % K
  have hshift_lt : shift < 2 * K := by
    have := Nat.mod_lt (c + 2) (show 0 < K by omega); omega
  obtain ⟨hc₁, _⟩ := rot_config6 (by omega) hc shift hshift_lt
  let D₁ : Fin 6 → Fin 6 → ℕ := fun i j => (D i j + 2 * K - shift) % (2 * K)
  change Config6 K D₁ at hc₁
  have hD₁_mod_lt : ∀ i j : Fin 6, i ≠ j → D₁ i j % K < K - 2 := by
    intro i j hij
    have hdx := hc.bd i j hij
    have hgp := hgap i j hij
    have hs_lt : shift < K := Nat.mod_lt _ (by omega)
    have hD1_eq : D₁ i j % K = (D i j % K + K - shift) % K := by
      dsimp only [D₁]
      rw [residue hdx hshift_lt]
      by_cases hle : shift ≤ D i j
      · rw [if_pos hle, rem_cases (by omega), rem_cases hdx,
            residue (by split_ifs <;> omega) hs_lt]
        split_ifs <;> omega
      · rw [if_neg hle, rem_cases (by omega), rem_cases hdx,
            residue (by split_ifs <;> omega) hs_lt]
        split_ifs <;> omega
    rw [hD1_eq, residue (Nat.mod_lt _ (by omega)) hs_lt]
    have hsh : shift = if c + 2 < K then c + 2 else c + 2 - K :=
      rem_cases (by omega : c + 2 < 2 * K)
    rw [rem_cases (by omega : c + 1 < 2 * K)] at hgp
    have hm := Nat.mod_lt (D i j) (show 0 < K by omega)
    split_ifs at hsh hgp ⊢ <;> omega
  have hD₁_range : ∀ i j : Fin 6, i ≠ j →
      D₁ i j < K - 2 ∨ (K ≤ D₁ i j ∧ D₁ i j < 2 * K - 2) := by
    intro i j hij
    have hlt := hD₁_mod_lt i j hij
    have hbd := hc₁.bd i j hij
    rw [rem_cases hbd] at hlt
    split_ifs at hlt
    · left; exact hlt
    · right; omega
  let D' : Fin 6 → Fin 6 → ℕ := fun i j => if D₁ i j < K then D₁ i j else D₁ i j - 1
  refine ⟨D', ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [D']
    rcases hD₁_range i j hij with h1 | h2
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega)]; omega
  · intro i j hij
    dsimp only [D']
    rcases hD₁_range i j hij with h1 | h2 <;>
    rcases hD₁_range j i hij.symm with h3 | h4 <;>
    rcases hc₁.opp i j hij with ho | ho <;>
    split_ifs <;> omega
  · intro i j l hij hjl hil
    unfold validTri
    have ht := hc₁.tri i j l hij hjl hil
    unfold validTri at ht
    have hstep : ∀ p q, (p < K - 2 ∨ (K ≤ p ∧ p < 2 * K - 2)) →
        (q < K - 2 ∨ (K ≤ q ∧ q < 2 * K - 2)) →
        let p' := if p < K then p else p - 1
        let q' := if q < K then q else q - 1
        let a := (q + 2 * K - p) % (2 * K)
        let a' := (q' + 2 * (K - 1) - p') % (2 * (K - 1))
        ((2 ≤ a ∧ a ≤ K) → (2 ≤ a' ∧ a' ≤ K - 1)) ∧
        ((K ≤ a ∧ a + 2 ≤ 2 * K) → (K - 1 ≤ a' ∧ a' + 2 ≤ 2 * (K - 1))) := by
      intro p q hp hq
      dsimp only
      have hp_lt : p < 2 * K := by rcases hp with h | h <;> omega
      have hq_lt : q < 2 * K := by rcases hq with h | h <;> omega
      have hp'_lt : (if p < K then p else p - 1) < 2 * (K - 1) := by
        rcases hp with h | h <;> split_ifs <;> omega
      have hq'_lt : (if q < K then q else q - 1) < 2 * (K - 1) := by
        rcases hq with h | h <;> split_ifs <;> omega
      rw [residue hq_lt hp_lt, residue hq'_lt hp'_lt]
      rcases hp with h1 | h1 <;> rcases hq with h2 | h2 <;>
        constructor <;> intro ha <;> split_ifs at ha ⊢ <;> omega
    have h1 := hstep (D₁ i j) (D₁ j l) (hD₁_range i j hij) (hD₁_range j l hjl)
    have h2 := hstep (D₁ j l) (D₁ l i) (hD₁_range j l hjl) (hD₁_range l i hil.symm)
    have h3 := hstep (D₁ l i) (D₁ i j) (hD₁_range l i hil.symm) (hD₁_range i j hij)
    dsimp only [D'] at h1 h2 h3 ⊢
    rcases ht with ⟨a1, a2, b1, b2, c1, c2⟩ | ⟨a1, a2, b1, b2, c1, c2⟩
    · left
      exact ⟨(h1.1 ⟨a1, a2⟩).1, (h1.1 ⟨a1, a2⟩).2,
             (h2.1 ⟨b1, b2⟩).1, (h2.1 ⟨b1, b2⟩).2,
             (h3.1 ⟨c1, c2⟩).1, (h3.1 ⟨c1, c2⟩).2⟩
    · right
      exact ⟨(h1.2 ⟨a1, a2⟩).1, (h1.2 ⟨a1, a2⟩).2,
             (h2.2 ⟨b1, b2⟩).1, (h2.2 ⟨b1, b2⟩).2,
             (h3.2 ⟨c1, c2⟩).1, (h3.2 ⟨c1, c2⟩).2⟩
  · intro i hi
    have hmod_eq : ∀ j : Fin 6, j ≠ i → D' i j % (K - 1) = D₁ i j % K := by
      intro j hji
      dsimp only [D']
      rcases hD₁_range i j hji.symm with h1 | h2
      · rw [if_pos (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg (by omega), rem_cases (by omega : D₁ i j - 1 < 2 * (K - 1)),
            rem_cases (by omega : D₁ i j < 2 * K)]
        split_ifs <;> omega
    have hSeq : slopes6 (K - 1) D' i = slopes6 K D₁ i := by
      ext s
      simp only [slopes6, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hji, rfl⟩; exact ⟨j, hji, (hmod_eq j hji).symm⟩
      · rintro ⟨j, hji, rfl⟩; exact ⟨j, hji, hmod_eq j hji⟩
    have hUeq : U (K - 1) (slopes6 (K - 1) D' i) = U K (slopes6 K D₁ i) := by
      rw [hSeq]
      ext t
      simp only [U, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · exact Or.inl h
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          have hji := (Finset.mem_erase.mp hj).1
          have hlt := hD₁_mod_lt i j hji.symm
          refine Or.inr ⟨D₁ i j % K, hs, ?_⟩
          rw [Nat.mod_eq_of_lt (by omega : D₁ i j % K + 1 < K),
              Nat.mod_eq_of_lt (by omega : D₁ i j % K + 1 < K - 1)]
      · rintro (h | ⟨s, hs, rfl⟩)
        · exact Or.inl h
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          have hji := (Finset.mem_erase.mp hj).1
          have hlt := hD₁_mod_lt i j hji.symm
          refine Or.inr ⟨D₁ i j % K, hs, ?_⟩
          rw [Nat.mod_eq_of_lt (by omega : D₁ i j % K + 1 < K - 1),
              Nat.mod_eq_of_lt (by omega : D₁ i j % K + 1 < K)]
    rw [hUeq]
    exact hc₁.u5 i hi

private lemma range_subset_union_U {K : ℕ} (hK : 2 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) (hng : no2gap K D) :
    ∀ t < K, ∃ i : Fin 6, i.val < 5 ∧ t ∈ U K (slopes6 K D i) := by
  intro t ht
  let c := if t = 0 then K - 1 else t - 1
  have hc_lt : c < K := by dsimp only [c]; split_ifs <;> omega
  have hc_succ : (c + 1) % K = t := by
    dsimp only [c]
    split_ifs with h0
    · subst h0; rw [show K - 1 + 1 = K by omega, Nat.mod_self]
    · rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht]
  obtain ⟨a, b, hab, hcase⟩ := hng c hc_lt
  have hpick : ∃ i j : Fin 6, i.val < 5 ∧ i ≠ j ∧ (D i j % K = c ∨ D i j % K = t) := by
    rw [hc_succ] at hcase
    by_cases ha5 : a.val < 5
    · exact ⟨a, b, ha5, hab, hcase⟩
    · have hb5 : b.val < 5 := by
        have ha_eq : a.val = 5 := by omega
        have hb_ne : b.val ≠ 5 := fun hb => hab (Fin.ext (by omega))
        omega
      refine ⟨b, a, hb5, hab.symm, ?_⟩
      rw [mod_K_symm hc hab.symm]; exact hcase
  obtain ⟨i, j, hi5, hij, hdir⟩ := hpick
  refine ⟨i, hi5, ?_⟩
  have hmemS : D i j % K ∈ slopes6 K D i :=
    Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
  rcases hdir with hc_eq | ht_eq
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨D i j % K, hmemS, by rw [hc_eq, hc_succ]⟩
  · apply Finset.mem_union_left
    rwa [← ht_eq]

private lemma no2gap_imp_K_le_17 {K : ℕ} (hK : 6 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) (hng : no2gap K D) : K ≤ 17 := by
  let Uv (i : Fin 6) := U K (slopes6 K D i)
  have hcov : Finset.range K ⊆
      Uv 0 ∪ ((Uv 1 \ Uv 0) ∪ ((Uv 2 \ Uv 0) ∪ ((Uv 3 \ Uv 0) ∪ (Uv 4 \ Uv 0)))) := by
    intro t ht
    obtain ⟨i, hi5, hti⟩ := range_subset_union_U (by omega) hc hng t (Finset.mem_range.mp ht)
    by_cases h0 : t ∈ Uv 0
    · exact Finset.mem_union_left _ h0
    · apply Finset.mem_union_right
      fin_cases i
      · exact (h0 hti).elim
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hti, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hti, h0⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hti, h0⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hti, h0⟩)))
      · simp at hi5
  have hdiff_le : ∀ i : Fin 6, i ≠ 0 → i.val < 5 → (Uv i \ Uv 0).card ≤ 3 := by
    intro i hi0 hi5
    let s := D 0 i % K
    have hs_lt : s < K := Nat.mod_lt _ (by omega)
    have hne : s ≠ (s + 1) % K := by
      rw [rem_cases (by omega : s + 1 < 2 * K)]; split_ifs <;> omega
    have hs0 : s ∈ slopes6 K D 0 :=
      Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, rfl⟩
    have hsi : s ∈ slopes6 K D i :=
      Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨hi0.symm, Finset.mem_univ 0⟩,
        mod_K_symm hc hi0⟩
    have hpair_sub : ({s, (s + 1) % K} : Finset ℕ) ⊆ Uv i ∩ Uv 0 := by
      intro x hx
      rw [Finset.mem_inter]
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨Finset.mem_union_left _ hsi, Finset.mem_union_left _ hs0⟩
      · rw [Finset.mem_singleton.mp hx1]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hsi, rfl⟩),
               Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs0, rfl⟩)⟩
    have hinter_ge : 2 ≤ (Uv i ∩ Uv 0).card := by
      calc 2 = ({s, (s + 1) % K} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ (Uv i ∩ Uv 0).card := Finset.card_le_card hpair_sub
    have hsum := Finset.card_sdiff_add_card_inter (Uv i) (Uv 0)
    have hle5 : (Uv i).card ≤ 5 := hc.u5 i hi5
    omega
  have hle := Finset.card_le_card hcov
  rw [Finset.card_range] at hle
  have hu1 := Finset.card_union_le (Uv 0) ((Uv 1 \ Uv 0) ∪ ((Uv 2 \ Uv 0) ∪ ((Uv 3 \ Uv 0) ∪ (Uv 4 \ Uv 0))))
  have hu2 := Finset.card_union_le (Uv 1 \ Uv 0) ((Uv 2 \ Uv 0) ∪ ((Uv 3 \ Uv 0) ∪ (Uv 4 \ Uv 0)))
  have hu3 := Finset.card_union_le (Uv 2 \ Uv 0) ((Uv 3 \ Uv 0) ∪ (Uv 4 \ Uv 0))
  have hu4 := Finset.card_union_le (Uv 3 \ Uv 0) (Uv 4 \ Uv 0)
  have h0 : (Uv 0).card ≤ 5 := hc.u5 0 (by decide)
  have h1 := hdiff_le 1 (by decide) (by decide)
  have h2 := hdiff_le 2 (by decide) (by decide)
  have h3 := hdiff_le 3 (by decide) (by decide)
  have h4 := hdiff_le 4 (by decide) (by decide)
  omega

private lemma okGap_bound {K : ℕ} (hK : 2 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) (hng : no2gap K D)
    {L0 L1 L2 L3 L4 S_all : Finset ℕ}
    (h0s : L0 ⊆ slopes6 K D 0) (h1s : L1 ⊆ slopes6 K D 1)
    (h2s : L2 ⊆ slopes6 K D 2) (h3s : L3 ⊆ slopes6 K D 3) (h4s : L4 ⊆ slopes6 K D 4)
    (h0a : L0 ⊆ S_all) (h1a : L1 ⊆ S_all)
    (h2a : L2 ⊆ S_all) (h3a : L3 ⊆ S_all) (h4a : L4 ⊆ S_all) :
    (U K L0).card + (U K L1).card + (U K L2).card + (U K L3).card + (U K L4).card + K ≤
      (U K S_all).card + 25 := by
  let Uv (i : Fin 6) := U K (slopes6 K D i)
  have hcov : Finset.range K ⊆
      U K S_all ∪ ((Uv 0 \ U K L0) ∪ ((Uv 1 \ U K L1) ∪
        ((Uv 2 \ U K L2) ∪ ((Uv 3 \ U K L3) ∪ (Uv 4 \ U K L4))))) := by
    intro t ht
    obtain ⟨i, hi5, hti⟩ := range_subset_union_U hK hc hng t (Finset.mem_range.mp ht)
    by_cases ha : t ∈ U K S_all
    · exact Finset.mem_union_left _ ha
    · apply Finset.mem_union_right
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hti, fun h => ha (U_mono h0a h)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hti, fun h => ha (U_mono h1a h)⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hti, fun h => ha (U_mono h2a h)⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hti, fun h => ha (U_mono h3a h)⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hti, fun h => ha (U_mono h4a h)⟩))))
      · simp at hi5
  have hle := Finset.card_le_card hcov
  rw [Finset.card_range] at hle
  have c1 := Finset.card_union_le (U K S_all) ((Uv 0 \ U K L0) ∪ ((Uv 1 \ U K L1) ∪
    ((Uv 2 \ U K L2) ∪ ((Uv 3 \ U K L3) ∪ (Uv 4 \ U K L4)))))
  have c2 := Finset.card_union_le (Uv 0 \ U K L0) ((Uv 1 \ U K L1) ∪
    ((Uv 2 \ U K L2) ∪ ((Uv 3 \ U K L3) ∪ (Uv 4 \ U K L4))))
  have c3 := Finset.card_union_le (Uv 1 \ U K L1)
    ((Uv 2 \ U K L2) ∪ ((Uv 3 \ U K L3) ∪ (Uv 4 \ U K L4)))
  have c4 := Finset.card_union_le (Uv 2 \ U K L2) ((Uv 3 \ U K L3) ∪ (Uv 4 \ U K L4))
  have c5 := Finset.card_union_le (Uv 3 \ U K L3) (Uv 4 \ U K L4)
  have s0 : (Uv 0 \ U K L0).card + (U K L0).card = (Uv 0).card :=
    Finset.card_sdiff_add_card_eq_card (U_mono (K := K) h0s)
  have s1 : (Uv 1 \ U K L1).card + (U K L1).card = (Uv 1).card :=
    Finset.card_sdiff_add_card_eq_card (U_mono (K := K) h1s)
  have s2 : (Uv 2 \ U K L2).card + (U K L2).card = (Uv 2).card :=
    Finset.card_sdiff_add_card_eq_card (U_mono (K := K) h2s)
  have s3 : (Uv 3 \ U K L3).card + (U K L3).card = (Uv 3).card :=
    Finset.card_sdiff_add_card_eq_card (U_mono (K := K) h3s)
  have s4 : (Uv 4 \ U K L4).card + (U K L4).card = (Uv 4).card :=
    Finset.card_sdiff_add_card_eq_card (U_mono (K := K) h4s)
  have b0 : (Uv 0).card ≤ 5 := hc.u5 0 (by decide)
  have b1 : (Uv 1).card ≤ 5 := hc.u5 1 (by decide)
  have b2 : (Uv 2).card ≤ 5 := hc.u5 2 (by decide)
  have b3 : (Uv 3).card ≤ 5 := hc.u5 3 (by decide)
  have b4 : (Uv 4).card ≤ 5 := hc.u5 4 (by decide)
  omega

-- Computable kernel checker (pure Nat arithmetic, zero bitwise ops)

private def forallRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => if p lo then forallRange (lo + 1) n p else false

private lemma forallRange_spec {lo n : ℕ} {p : ℕ → Bool}
    (h : forallRange lo n p = true) :
    ∀ x, lo ≤ x → x < lo + n → p x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ m ih =>
    simp only [forallRange] at h
    split at h
    · next hp =>
      intro x h1 h2
      by_cases hx : x = lo
      · subst hx; exact hp
      · exact ih h x (by omega) (by omega)
    · simp at h

private def subMod (M x y : ℕ) : ℕ :=
  if y ≤ x then x - y else x + M - y

private def validTriB (K M dxy dyz dzx : ℕ) : Bool :=
  let a := subMod M dyz dxy
  let b := subMod M dzx dyz
  let c := subMod M dxy dzx
  (2 ≤ a && a ≤ K && 2 ≤ b && b ≤ K && 2 ≤ c && c ≤ K) ||
  (K ≤ a && a + 2 ≤ M && K ≤ b && b + 2 ≤ M && K ≤ c && c + 2 ≤ M)

private def oppDir (K d : ℕ) : ℕ :=
  if d < K then d + K else d - K

private def slopeOf (K d : ℕ) : ℕ :=
  if d < K then d else d - K

private def succMod (K s : ℕ) : ℕ :=
  if s + 1 < K then s + 1 else 0

private def predMod (K s : ℕ) : ℕ :=
  if s == 0 then K - 1 else s - 1

private def memL (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if x == y then true else memL x ys

private def addSlope (K : ℕ) (l : List ℕ) (u : ℕ) (s : ℕ) : List ℕ × ℕ :=
  if memL s l then (l, u)
  else
    let d1 := if memL (succMod K s) l then 1 else 0
    let d2 := if memL (predMod K s) l then 1 else 0
    (s :: l, u + 2 - d1 - d2)

private def okGap (useNo2Gap : Bool) (K allU uSum : ℕ) : Bool :=
  if useNo2Gap then uSum + K ≤ allU + 25 else true

private lemma memL_iff (x : ℕ) (l : List ℕ) : memL x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memL]
  | cons y ys ih =>
    simp only [memL, List.mem_cons]
    split_ifs with h
    · simp only [beq_iff_eq] at h; simp [h]
    · simp only [beq_iff_eq] at h; simp [h, ih]

private lemma validTriB_of_validTri {K dxy dyz dzx : ℕ}
    (hxy : dxy < 2 * K) (hyz : dyz < 2 * K) (hzx : dzx < 2 * K)
    (ht : validTri K dxy dyz dzx) :
    validTriB K (2 * K) dxy dyz dzx = true := by
  unfold validTri at ht
  rw [residue hyz hxy, residue hzx hyz, residue hxy hzx] at ht
  unfold validTriB subMod
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases ht with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · left; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · right; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

private lemma oppDir_eq {K x y : ℕ} (_hx : x < 2 * K) (hy : y < 2 * K)
    (ho : y + K = x ∨ x + K = y) : oppDir K x = y := by
  unfold oppDir; split_ifs <;> omega

private lemma slopeOf_eq {K x : ℕ} (hx : x < 2 * K) : slopeOf K x = x % K := by
  unfold slopeOf; rw [rem_cases hx]

private lemma U_singleton_card {K s : ℕ} (hK : 2 ≤ K) (hs : s < K) :
    (U K ({s} : Finset ℕ)).card = 2 := by
  have hne : s ≠ (s + 1) % K := by
    rw [rem_cases (by omega : s + 1 < 2 * K)]; split_ifs <;> omega
  have hEq : U K ({s} : Finset ℕ) = {s, (s + 1) % K} := by
    ext t; simp [U]
  rw [hEq, Finset.card_pair hne]

private lemma addSlope_spec {K : ℕ} (hK : 3 ≤ K) {l : List ℕ} {u s : ℕ}
    (hl : ∀ x ∈ l, x < K) (hu : u = (U K l.toFinset).card) (hs : s < K) :
    (addSlope K l u s).1.toFinset = insert s l.toFinset ∧
    (∀ x ∈ (addSlope K l u s).1, x < K) ∧
    (addSlope K l u s).2 = (U K (insert s l.toFinset)).card := by
  unfold addSlope
  by_cases hmem : memL s l = true
  · rw [if_pos hmem]
    have hsS : s ∈ l.toFinset := List.mem_toFinset.mpr ((memL_iff s l).mp hmem)
    refine ⟨(Finset.insert_eq_of_mem hsS).symm, hl, ?_⟩
    rw [Finset.insert_eq_of_mem hsS, hu]
  · have hmemf : memL s l = false := Bool.eq_false_iff.mpr hmem
    rw [if_neg (by simp [hmemf])]
    have hs_not : s ∉ l.toFinset := fun h => hmem ((memL_iff s l).mpr (List.mem_toFinset.mp h))
    refine ⟨List.toFinset_cons, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · exact hl x hx'
    · set S := l.toFinset
      set s' := succMod K s
      set p' := predMod K s
      have hs'_eq : s' = (s + 1) % K := by
        dsimp only [s', succMod]; rw [rem_cases (by omega : s + 1 < 2 * K)]
        split_ifs <;> omega
      have hp'_lt : p' < K := by dsimp only [p', predMod]; split_ifs <;> omega
      have hp'_succ : (p' + 1) % K = s := by
        dsimp only [p', predMod]
        split_ifs with h0
        · simp only [beq_iff_eq] at h0; subst h0
          rw [show K - 1 + 1 = K by omega, Nat.mod_self]
        · simp only [beq_iff_eq] at h0
          rw [show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt hs]
      have hs_ne_s' : s ≠ s' := by
        dsimp only [s', succMod]; split_ifs <;> omega
      have hU_ins : U K (insert s S) = insert s' (insert s (U K S)) := by
        ext t
        simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_insert, hs'_eq]
        constructor
        · rintro ((rfl | htS) | ⟨x, rfl | hxS, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl htS))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨x, hxS, rfl⟩))
        · rintro (rfl | rfl | (htS | ⟨x, hxS, rfl⟩))
          · exact Or.inr ⟨s, Or.inl rfl, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr htS)
          · exact Or.inr ⟨x, Or.inr hxS, rfl⟩
      have hs_mem_U : s ∈ U K S ↔ p' ∈ S := by
        constructor
        · intro h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact (hs_not h1).elim
          · obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp h2
            have hxl : x < K := hl x (List.mem_toFinset.mp hxS)
            have hxp : x = p' := succMod_inj (by omega) hxl hp'_lt (hfx.trans hp'_succ.symm)
            rwa [← hxp]
        · intro hpS
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p', hpS, hp'_succ⟩)
      have hs'_mem_ins : s' ∈ insert s (U K S) ↔ s' ∈ S := by
        rw [Finset.mem_insert]
        constructor
        · rintro (heq | h)
          · exact (hs_ne_s' heq.symm).elim
          · rcases Finset.mem_union.mp h with h1 | h2
            · exact h1
            · obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp h2
              have hxl : x < K := hl x (List.mem_toFinset.mp hxS)
              have hxs : x = s := succMod_inj (by omega) hxl hs (hfx.trans hs'_eq)
              exact (hs_not (hxs ▸ hxS)).elim
        · intro h; exact Or.inr (Finset.mem_union_left _ h)
      rw [hU_ins, hu]
      dsimp only
      by_cases h1 : memL s' l = true <;> by_cases h2 : memL p' l = true
      · have hs'S : s' ∈ S := List.mem_toFinset.mpr ((memL_iff s' l).mp h1)
        have hp'S : p' ∈ S := List.mem_toFinset.mpr ((memL_iff p' l).mp h2)
        rw [if_pos h1, if_pos h2, Finset.insert_eq_of_mem (hs'_mem_ins.mpr hs'S),
            Finset.insert_eq_of_mem (hs_mem_U.mpr hp'S)]
        omega
      · have hs'S : s' ∈ S := List.mem_toFinset.mpr ((memL_iff s' l).mp h1)
        have hp'nS : p' ∉ S := fun h => h2 ((memL_iff p' l).mpr (List.mem_toFinset.mp h))
        rw [if_pos h1, if_neg h2, Finset.insert_eq_of_mem (hs'_mem_ins.mpr hs'S),
            Finset.card_insert_of_notMem (fun h => hp'nS (hs_mem_U.mp h))]
        omega
      · have hs'nS : s' ∉ S := fun h => h1 ((memL_iff s' l).mpr (List.mem_toFinset.mp h))
        have hp'S : p' ∈ S := List.mem_toFinset.mpr ((memL_iff p' l).mp h2)
        rw [if_neg h1, if_pos h2,
            Finset.card_insert_of_notMem (fun h => hs'nS (hs'_mem_ins.mp h)),
            Finset.insert_eq_of_mem (hs_mem_U.mpr hp'S)]
        omega
      · have hs'nS : s' ∉ S := fun h => h1 ((memL_iff s' l).mpr (List.mem_toFinset.mp h))
        have hp'nS : p' ∉ S := fun h => h2 ((memL_iff p' l).mpr (List.mem_toFinset.mp h))
        rw [if_neg h1, if_neg h2,
            Finset.card_insert_of_notMem (fun h => hs'nS (hs'_mem_ins.mp h)),
            Finset.card_insert_of_notMem (fun h => hp'nS (hs_mem_U.mp h))]
        omega

private def checkCase1 (K : ℕ) (useNo2Gap : Bool) : Bool :=
  let M := 2 * K
  let d01 := 0; let d02 := 0; let d20 := K
  forallRange 2 (K / 2 + 1 - 2) fun d12 =>
    if !validTriB K M d01 d12 d20 then true else
    let s12 := slopeOf K d12
    let a12 := addSlope K [0] 2 s12
    if !(a12.2 ≤ 5) then true else
    forallRange 0 M fun d03 =>
      let s03 := slopeOf K d03
      let a03 := addSlope K [0] 2 s03
      if !(a03.2 ≤ 5) then true else
      let b03 := addSlope K a12.1 a12.2 s03
      if !okGap useNo2Gap K b03.2 (a03.2 + a12.2 + a12.2 + 2) then true else
      let d30 := oppDir K d03
      forallRange 0 M fun d13 =>
        if !validTriB K M d01 d13 d30 then true else
        let s13 := slopeOf K d13
        let a13_1 := addSlope K a12.1 a12.2 s13
        if !(a13_1.2 ≤ 5) then true else
        let a13_3 := addSlope K [s03] 2 s13
        if !(a13_3.2 ≤ 5) then true else
        let b13 := addSlope K b03.1 b03.2 s13
        if !okGap useNo2Gap K b13.2 (a03.2 + a13_1.2 + a12.2 + a13_3.2) then true else
        let d31 := oppDir K d13
        forallRange 0 M fun d23 =>
          if !validTriB K M d02 d23 d30 then true else
          if !validTriB K M d12 d23 d31 then true else
          let s23 := slopeOf K d23
          let a23_2 := addSlope K a12.1 a12.2 s23
          if !(a23_2.2 ≤ 5) then true else
          let a23_3 := addSlope K a13_3.1 a13_3.2 s23
          if !(a23_3.2 ≤ 5) then true else
          let b23 := addSlope K b13.1 b13.2 s23
          if !okGap useNo2Gap K b23.2 (a03.2 + a13_1.2 + a23_2.2 + a23_3.2) then true else
          forallRange d03 (M - d03) fun d04 =>
            let s04 := slopeOf K d04
            let a04 := addSlope K a03.1 a03.2 s04
            if !(a04.2 ≤ 5) then true else
            let b04 := addSlope K b23.1 b23.2 s04
            if !okGap useNo2Gap K b04.2 (a04.2 + a13_1.2 + a23_2.2 + a23_3.2 + 2) then true else
            let d40 := oppDir K d04
            forallRange 0 M fun d14 =>
              if !validTriB K M d01 d14 d40 then true else
              let s14 := slopeOf K d14
              let a14_1 := addSlope K a13_1.1 a13_1.2 s14
              if !(a14_1.2 ≤ 5) then true else
              let a14_4 := addSlope K [s04] 2 s14
              if !(a14_4.2 ≤ 5) then true else
              let b14 := addSlope K b04.1 b04.2 s14
              if !okGap useNo2Gap K b14.2 (a04.2 + a14_1.2 + a23_2.2 + a23_3.2 + a14_4.2) then true else
              let d41 := oppDir K d14
              forallRange 0 M fun d24 =>
                if !validTriB K M d02 d24 d40 then true else
                if !validTriB K M d12 d24 d41 then true else
                let s24 := slopeOf K d24
                let a24_2 := addSlope K a23_2.1 a23_2.2 s24
                if !(a24_2.2 ≤ 5) then true else
                let a24_4 := addSlope K a14_4.1 a14_4.2 s24
                if !(a24_4.2 ≤ 5) then true else
                let b24 := addSlope K b14.1 b14.2 s24
                if !okGap useNo2Gap K b24.2 (a04.2 + a14_1.2 + a24_2.2 + a23_3.2 + a24_4.2) then true else
                let d42 := oppDir K d24
                forallRange 0 M fun d34 =>
                  if !validTriB K M d03 d34 d40 then true else
                  if !validTriB K M d13 d34 d41 then true else
                  if !validTriB K M d23 d34 d42 then true else
                  let s34 := slopeOf K d34
                  let a34_3 := addSlope K a23_3.1 a23_3.2 s34
                  if !(a34_3.2 ≤ 5) then true else
                  let a34_4 := addSlope K a24_4.1 a24_4.2 s34
                  if !(a34_4.2 ≤ 5) then true else
                  let b34 := addSlope K b24.1 b24.2 s34
                  if !okGap useNo2Gap K b34.2 (a04.2 + a14_1.2 + a24_2.2 + a34_3.2 + a34_4.2) then true else
                  forallRange 0 M fun d05 =>
                    let s05 := slopeOf K d05
                    let a05 := addSlope K a04.1 a04.2 s05
                    if !(a05.2 ≤ 5) then true else
                    let b05 := addSlope K b34.1 b34.2 s05
                    if !okGap useNo2Gap K b05.2 (a05.2 + a14_1.2 + a24_2.2 + a34_3.2 + a34_4.2) then true else
                    let d50 := oppDir K d05
                    forallRange 0 M fun d15 =>
                      if !validTriB K M d01 d15 d50 then true else
                      let s15 := slopeOf K d15
                      let a15 := addSlope K a14_1.1 a14_1.2 s15
                      if !(a15.2 ≤ 5) then true else
                      let b15 := addSlope K b05.1 b05.2 s15
                      if !okGap useNo2Gap K b15.2 (a05.2 + a15.2 + a24_2.2 + a34_3.2 + a34_4.2) then true else
                      let d51 := oppDir K d15
                      forallRange 0 M fun d25 =>
                        if !validTriB K M d02 d25 d50 then true else
                        if !validTriB K M d12 d25 d51 then true else
                        let s25 := slopeOf K d25
                        let a25 := addSlope K a24_2.1 a24_2.2 s25
                        if !(a25.2 ≤ 5) then true else
                        let b25 := addSlope K b15.1 b15.2 s25
                        if !okGap useNo2Gap K b25.2 (a05.2 + a15.2 + a25.2 + a34_3.2 + a34_4.2) then true else
                        let d52 := oppDir K d25
                        forallRange 0 M fun d35 =>
                          if !validTriB K M d03 d35 d50 then true else
                          if !validTriB K M d13 d35 d51 then true else
                          if !validTriB K M d23 d35 d52 then true else
                          let s35 := slopeOf K d35
                          let a35 := addSlope K a34_3.1 a34_3.2 s35
                          if !(a35.2 ≤ 5) then true else
                          let b35 := addSlope K b25.1 b25.2 s35
                          if !okGap useNo2Gap K b35.2 (a05.2 + a15.2 + a25.2 + a35.2 + a34_4.2) then true else
                          let d53 := oppDir K d35
                          forallRange 0 M fun d45 =>
                            if !validTriB K M d04 d45 d50 then true else
                            if !validTriB K M d14 d45 d51 then true else
                            if !validTriB K M d24 d45 d52 then true else
                            if !validTriB K M d34 d45 d53 then true else
                            let s45 := slopeOf K d45
                            let a45 := addSlope K a34_4.1 a34_4.2 s45
                            if !(a45.2 ≤ 5) then true else
                            false

private def checkCase2 (K : ℕ) : Bool :=
  let M := 2 * K
  let d01 := 0
  let d02 := 1; let d20 := K + 1
  let d03 := 2; let d30 := K + 2
  let d04 := 3; let d40 := K + 3
  let l1 := [0]; let l2 := [1]; let l3 := [2]; let l4 := [3]
  forallRange 0 M fun d12 =>
    if !validTriB K M d01 d12 d20 then true else
    let s12 := slopeOf K d12
    if memL s12 l1 || memL s12 l2 then true else
    let (l1_2, u1_2) := addSlope K l1 2 s12
    let (l2_1, u2_1) := addSlope K l2 2 s12
    if !(u1_2 ≤ 5 && u2_1 ≤ 5) then true else
    forallRange 0 M fun d13 =>
      if !validTriB K M d01 d13 d30 then true else
      let s13 := slopeOf K d13
      if memL s13 l1_2 || memL s13 l3 then true else
      let (l1_3, u1_3) := addSlope K l1_2 u1_2 s13
      let (l3_1, u3_1) := addSlope K l3 2 s13
      if !(u1_3 ≤ 5 && u3_1 ≤ 5) then true else
      let d31 := oppDir K d13
      forallRange 0 M fun d23 =>
        if !validTriB K M d02 d23 d30 then true else
        if !validTriB K M d12 d23 d31 then true else
        let s23 := slopeOf K d23
        if memL s23 l2_1 || memL s23 l3_1 then true else
        let (l2_3, u2_3) := addSlope K l2_1 u2_1 s23
        let (l3_2, u3_2) := addSlope K l3_1 u3_1 s23
        if !(u2_3 ≤ 5 && u3_2 ≤ 5) then true else
        forallRange 0 M fun d14 =>
          if !validTriB K M d01 d14 d40 then true else
          let s14 := slopeOf K d14
          if memL s14 l1_3 || memL s14 l4 then true else
          let (_, u1_4) := addSlope K l1_3 u1_3 s14
          let (l4_1, u4_1) := addSlope K l4 2 s14
          if !(u1_4 ≤ 5 && u4_1 ≤ 5) then true else
          let d41 := oppDir K d14
          forallRange 0 M fun d24 =>
            if !validTriB K M d02 d24 d40 then true else
            if !validTriB K M d12 d24 d41 then true else
            let s24 := slopeOf K d24
            if memL s24 l2_3 || memL s24 l4_1 then true else
            let (_, u2_4) := addSlope K l2_3 u2_3 s24
            let (l4_2, u4_2) := addSlope K l4_1 u4_1 s24
            if !(u2_4 ≤ 5 && u4_2 ≤ 5) then true else
            let d42 := oppDir K d24
            forallRange 0 M fun d34 =>
              if !validTriB K M d03 d34 d40 then true else
              if !validTriB K M d13 d34 d41 then true else
              if !validTriB K M d23 d34 d42 then true else
              let s34 := slopeOf K d34
              if memL s34 l3_2 || memL s34 l4_2 then true else
              let (_, u3_4) := addSlope K l3_2 u3_2 s34
              let (_, u4_3) := addSlope K l4_2 u4_2 s34
              if !(u3_4 ≤ 5 && u4_3 ≤ 5) then true else
              if K > 5 then false else
              forallRange 0 M fun d05 =>
                let d50 := oppDir K d05
                forallRange 0 M fun d15 =>
                  if !validTriB K M d01 d15 d50 then true else
                  let d51 := oppDir K d15
                  forallRange 0 M fun d25 =>
                    if !validTriB K M d02 d25 d50 then true else
                    if !validTriB K M d12 d25 d51 then true else
                    let d52 := oppDir K d25
                    forallRange 0 M fun d35 =>
                      if !validTriB K M d03 d35 d50 then true else
                      if !validTriB K M d13 d35 d51 then true else
                      if !validTriB K M d23 d35 d52 then true else
                      let d53 := oppDir K d35
                      forallRange 0 M fun d45 =>
                        if !validTriB K M d04 d45 d50 then true else
                        if !validTriB K M d14 d45 d51 then true else
                        if !validTriB K M d24 d45 d52 then true else
                        if !validTriB K M d34 d45 d53 then true else
                        false

private lemma mem_slopes6 {K : ℕ} {D : Fin 6 → Fin 6 → ℕ} {i j : Fin 6} (hij : i ≠ j) :
    D i j % K ∈ slopes6 K D i :=
  Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩

private lemma mem_slopes6_symm {K : ℕ} {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    {i j : Fin 6} (hij : i ≠ j) : D j i % K ∈ slopes6 K D i := by
  rw [mod_K_symm hc hij.symm]; exact mem_slopes6 hij

private lemma okGap_true {K : ℕ} (hK : 2 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) {useNo2Gap : Bool} (hng : useNo2Gap = true → no2gap K D)
    {L0 L1 L2 L3 L4 S_all : Finset ℕ}
    (h0s : L0 ⊆ slopes6 K D 0) (h1s : L1 ⊆ slopes6 K D 1)
    (h2s : L2 ⊆ slopes6 K D 2) (h3s : L3 ⊆ slopes6 K D 3) (h4s : L4 ⊆ slopes6 K D 4)
    (h0a : L0 ⊆ S_all) (h1a : L1 ⊆ S_all)
    (h2a : L2 ⊆ S_all) (h3a : L3 ⊆ S_all) (h4a : L4 ⊆ S_all)
    {allU uSum : ℕ} (hallU : allU = (U K S_all).card)
    (huSum : uSum = (U K L0).card + (U K L1).card + (U K L2).card + (U K L3).card + (U K L4).card) :
    okGap useNo2Gap K allU uSum = true := by
  unfold okGap
  cases useNo2Gap
  · rfl
  · simp only [ite_true, decide_eq_true_eq, hallU, huSum]
    exact okGap_bound hK hc (hng rfl) h0s h1s h2s h3s h4s h0a h1a h2a h3a h4a

private lemma uCard_le_five_of_sub {K : ℕ} {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    {i : Fin 6} (hi : i.val < 5) {L : Finset ℕ} (hsub : L ⊆ slopes6 K D i) :
    (U K L).card ≤ 5 :=
  le_trans (Finset.card_le_card (U_mono hsub)) (hc.u5 i hi)

private lemma skip_guard {b c : Bool} (hb : b = true)
    (h : (if (!b) = true then true else c) = true) : c = true := by
  rw [hb] at h; exact h

private lemma skip_or_guard {a b c : Bool} (ha : a = false) (hb : b = false)
    (h : (if (a || b) = true then true else c) = true) : c = true := by
  rw [ha, hb] at h; exact h

private lemma addSlope_let {K : ℕ} (hK : 3 ≤ K) {l : List ℕ} {u s : ℕ}
    (hl : ∀ x ∈ l, x < K) (hu : u = (U K l.toFinset).card) (hs : s < K)
    (p : List ℕ × ℕ) (hp : p = addSlope K l u s) :
    p.1.toFinset = insert s l.toFinset ∧
    (∀ x ∈ p.1, x < K) ∧
    p.2 = (U K p.1.toFinset).card := by
  obtain ⟨h1, h2, h3⟩ := addSlope_spec hK hl hu hs
  rw [← hp] at h1 h2 h3
  exact ⟨h1, h2, by rw [h3, h1]⟩

private lemma checkCase1_sound {K : ℕ} (hK : 5 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) {useNo2Gap : Bool} (hng : useNo2Gap = true → no2gap K D)
    (hd01 : D 0 1 = 0) (hd02 : D 0 2 = 0)
    (h12_lo : 2 ≤ D 1 2) (h12_hi : D 1 2 ≤ K / 2) (h0304 : D 0 3 ≤ D 0 4)
    (hchk : checkCase1 K useNo2Gap = true) : False := by
  have hK3 : 3 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hd20 : D 2 0 = K := by
    have := oppDir_eq (hc.bd 0 2 (by decide)) (hc.bd 2 0 (by decide)) (hc.opp 0 2 (by decide))
    rw [hd02] at this; unfold oppDir at this; simpa [show 0 < K by omega] using this.symm
  have h0_in_0 : 0 ∈ slopes6 K D 0 := by
    simpa [hd01] using mem_slopes6 (K := K) (D := D) (i := 0) (j := 1) (by decide)
  have h0_in_1 : 0 ∈ slopes6 K D 1 := by
    simpa [hd01] using mem_slopes6_symm hc (i := 1) (j := 0) (by decide)
  have h0_in_2 : 0 ∈ slopes6 K D 2 := by
    simpa [hd02] using mem_slopes6_symm hc (i := 2) (j := 0) (by decide)
  have hU0_card : (2 : ℕ) = (U K ([0] : List ℕ).toFinset).card := by
    simpa using (U_singleton_card hK2 (show 0 < K by omega)).symm
  have hL0_lt : ∀ x ∈ ([0] : List ℕ), x < K := by intro x hx; simp at hx; omega
  have h0_sub0 : ([0] : List ℕ).toFinset ⊆ slopes6 K D 0 := by
    intro x hx; simp at hx; subst hx; exact h0_in_0
  have h0_sub1 : ([0] : List ℕ).toFinset ⊆ slopes6 K D 1 := by
    intro x hx; simp at hx; subst hx; exact h0_in_1
  have h0_sub2 : ([0] : List ℕ).toFinset ⊆ slopes6 K D 2 := by
    intro x hx; simp at hx; subst hx; exact h0_in_2
  have hUempty : (U K (∅ : Finset ℕ)).card = 0 := by simp [U]
  -- d12
  have p12 := forallRange_spec (by unfold checkCase1 at hchk; exact hchk) (D 1 2) h12_lo (by omega)
  have vt012 : validTriB K (2 * K) 0 (D 1 2) K = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 2 (by decide))
      (hc.bd 2 0 (by decide)) (hc.tri 0 1 2 (by decide) (by decide) (by decide))
    rwa [hd01, hd20] at h
  replace p12 := skip_guard vt012 p12
  let s12 := slopeOf K (D 1 2)
  have hs12 : s12 = D 1 2 % K := slopeOf_eq (hc.bd 1 2 (by decide))
  have hs12_lt : s12 < K := by rw [hs12]; exact Nat.mod_lt _ (by omega)
  let a12 := addSlope K [0] 2 s12
  obtain ⟨hl1_set, hl1_lt, hu1_eq⟩ := addSlope_let hK3 hL0_lt hU0_card hs12_lt a12 rfl
  have hl1_sub1 : a12.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_set, hs12]; exact Finset.insert_subset (mem_slopes6 (by decide)) h0_sub1
  have hl1_sub2 : a12.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl1_set, hs12]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) h0_sub2
  have hu1_le : a12.2 ≤ 5 := by
    rw [hu1_eq]; exact uCard_le_five_of_sub hc (by decide) hl1_sub1
  replace p12 := skip_guard (decide_eq_true hu1_le) p12
  -- d03
  have p03 := forallRange_spec p12 (D 0 3) (Nat.zero_le _) (by simpa using hc.bd 0 3 (by decide))
  clear p12
  let s03 := slopeOf K (D 0 3)
  have hs03 : s03 = D 0 3 % K := slopeOf_eq (hc.bd 0 3 (by decide))
  have hs03_lt : s03 < K := by rw [hs03]; exact Nat.mod_lt _ (by omega)
  let a03 := addSlope K [0] 2 s03
  obtain ⟨hl0_3_set, hl0_3_lt, hu0_3_eq⟩ := addSlope_let hK3 hL0_lt hU0_card hs03_lt a03 rfl
  have hl0_3_sub0 : a03.1.toFinset ⊆ slopes6 K D 0 := by
    rw [hl0_3_set, hs03]; exact Finset.insert_subset (mem_slopes6 (by decide)) h0_sub0
  have hu0_3_le : a03.2 ≤ 5 := by
    rw [hu0_3_eq]; exact uCard_le_five_of_sub hc (by decide) hl0_3_sub0
  replace p03 := skip_guard (decide_eq_true hu0_3_le) p03
  let b03 := addSlope K a12.1 a12.2 s03
  obtain ⟨hall03_set, hall03_lt, hallU03_eq⟩ := addSlope_let hK3 hl1_lt hu1_eq hs03_lt b03 rfl
  have hl3_0_sub3 : ([s03] : List ℕ).toFinset ⊆ slopes6 K D 3 := by
    intro x hx; simp at hx; subst hx; rw [hs03]; exact mem_slopes6_symm hc (by decide)
  have hl3_0_lt : ∀ x ∈ ([s03] : List ℕ), x < K := by intro x hx; simp at hx; subst hx; exact hs03_lt
  have hU3_0 : (2 : ℕ) = (U K ([s03] : List ℕ).toFinset).card := by
    simpa using (U_singleton_card hK2 hs03_lt).symm
  have hsub_all_0_03 : a03.1.toFinset ⊆ b03.1.toFinset := by
    rw [hl0_3_set, hall03_set, hl1_set]; intro x hx; simp at hx ⊢; tauto
  have hsub_all_1_03 : a12.1.toFinset ⊆ b03.1.toFinset := by
    rw [hall03_set]; exact Finset.subset_insert _ _
  have hsub_all_3_03 : ([s03] : List ℕ).toFinset ⊆ b03.1.toFinset := by
    rw [hall03_set]; intro x hx; simp at hx ⊢; exact Or.inl hx
  have hgap03 : okGap useNo2Gap K b03.2 (a03.2 + a12.2 + a12.2 + 2) = true :=
    okGap_true hK2 hc hng (S_all := b03.1.toFinset)
      hl0_3_sub0 hl1_sub1 hl1_sub2 hl3_0_sub3 (Finset.empty_subset _)
      hsub_all_0_03 hsub_all_1_03 hsub_all_1_03 hsub_all_3_03 (Finset.empty_subset _)
      hallU03_eq (by rw [hu0_3_eq, hu1_eq, ← hU3_0, hUempty, Nat.add_zero])
  replace p03 := skip_guard hgap03 p03
  let d30 := oppDir K (D 0 3)
  have hd30 : d30 = D 3 0 := oppDir_eq (hc.bd 0 3 (by decide)) (hc.bd 3 0 (by decide)) (hc.opp 0 3 (by decide))
  -- d13
  have p13 := forallRange_spec p03 (D 1 3) (Nat.zero_le _) (by simpa using hc.bd 1 3 (by decide))
  clear p03
  have vt013 : validTriB K (2 * K) 0 (D 1 3) d30 = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 3 (by decide))
      (hc.bd 3 0 (by decide)) (hc.tri 0 1 3 (by decide) (by decide) (by decide))
    rwa [hd01, ← hd30] at h
  replace p13 := skip_guard vt013 p13
  let s13 := slopeOf K (D 1 3)
  have hs13 : s13 = D 1 3 % K := slopeOf_eq (hc.bd 1 3 (by decide))
  have hs13_lt : s13 < K := by rw [hs13]; exact Nat.mod_lt _ (by omega)
  let a13_1 := addSlope K a12.1 a12.2 s13
  obtain ⟨hl1_3_set, hl1_3_lt, hu1_3_eq⟩ := addSlope_let hK3 hl1_lt hu1_eq hs13_lt a13_1 rfl
  have hl1_3_sub1 : a13_1.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_3_set, hs13]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_sub1
  have hu1_3_le : a13_1.2 ≤ 5 := by
    rw [hu1_3_eq]; exact uCard_le_five_of_sub hc (by decide) hl1_3_sub1
  replace p13 := skip_guard (decide_eq_true hu1_3_le) p13
  let a13_3 := addSlope K [s03] 2 s13
  obtain ⟨hl3_1_set, hl3_1_lt, hu3_1_eq⟩ := addSlope_let hK3 hl3_0_lt hU3_0 hs13_lt a13_3 rfl
  have hl3_1_sub3 : a13_3.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_1_set, hs13]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl3_0_sub3
  have hu3_1_le : a13_3.2 ≤ 5 := by
    rw [hu3_1_eq]; exact uCard_le_five_of_sub hc (by decide) hl3_1_sub3
  replace p13 := skip_guard (decide_eq_true hu3_1_le) p13
  let b13 := addSlope K b03.1 b03.2 s13
  obtain ⟨hall13_set, hall13_lt, hallU13_eq⟩ := addSlope_let hK3 hall03_lt hallU03_eq hs13_lt b13 rfl
  have hsub_all_0_13 : a03.1.toFinset ⊆ b13.1.toFinset :=
    Finset.Subset.trans hsub_all_0_03 (by rw [hall13_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_13 : a13_1.1.toFinset ⊆ b13.1.toFinset := by
    rw [hl1_3_set, hall13_set]; exact Finset.insert_subset_insert _ hsub_all_1_03
  have hsub_all_2_13 : a12.1.toFinset ⊆ b13.1.toFinset :=
    Finset.Subset.trans hsub_all_1_03 (by rw [hall13_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_13 : a13_3.1.toFinset ⊆ b13.1.toFinset := by
    rw [hl3_1_set, hall13_set]; exact Finset.insert_subset_insert _ hsub_all_3_03
  have hgap13 : okGap useNo2Gap K b13.2 (a03.2 + a13_1.2 + a12.2 + a13_3.2) = true :=
    okGap_true hK2 hc hng (S_all := b13.1.toFinset)
      hl0_3_sub0 hl1_3_sub1 hl1_sub2 hl3_1_sub3 (Finset.empty_subset _)
      hsub_all_0_13 hsub_all_1_13 hsub_all_2_13 hsub_all_3_13 (Finset.empty_subset _)
      hallU13_eq (by rw [hu0_3_eq, hu1_3_eq, hu1_eq, hu3_1_eq, hUempty, Nat.add_zero])
  replace p13 := skip_guard hgap13 p13
  let d31 := oppDir K (D 1 3)
  have hd31 : d31 = D 3 1 := oppDir_eq (hc.bd 1 3 (by decide)) (hc.bd 3 1 (by decide)) (hc.opp 1 3 (by decide))
  -- d23
  have p23 := forallRange_spec p13 (D 2 3) (Nat.zero_le _) (by simpa using hc.bd 2 3 (by decide))
  clear p13
  have vt023 : validTriB K (2 * K) 0 (D 2 3) d30 = true := by
    have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 3 (by decide))
      (hc.bd 3 0 (by decide)) (hc.tri 0 2 3 (by decide) (by decide) (by decide))
    rwa [hd02, ← hd30] at h
  have vt123 : validTriB K (2 * K) (D 1 2) (D 2 3) d31 = true := by
    have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 3 (by decide))
      (hc.bd 3 1 (by decide)) (hc.tri 1 2 3 (by decide) (by decide) (by decide))
    rwa [← hd31] at h
  replace p23 := skip_guard vt123 (skip_guard vt023 p23)
  let s23 := slopeOf K (D 2 3)
  have hs23 : s23 = D 2 3 % K := slopeOf_eq (hc.bd 2 3 (by decide))
  have hs23_lt : s23 < K := by rw [hs23]; exact Nat.mod_lt _ (by omega)
  let a23_2 := addSlope K a12.1 a12.2 s23
  obtain ⟨hl2_3_set, hl2_3_lt, hu2_3_eq⟩ := addSlope_let hK3 hl1_lt hu1_eq hs23_lt a23_2 rfl
  have hl2_3_sub2 : a23_2.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_3_set, hs23]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_sub2
  have hu2_3_le : a23_2.2 ≤ 5 := by
    rw [hu2_3_eq]; exact uCard_le_five_of_sub hc (by decide) hl2_3_sub2
  replace p23 := skip_guard (decide_eq_true hu2_3_le) p23
  let a23_3 := addSlope K a13_3.1 a13_3.2 s23
  obtain ⟨hl3_2_set, hl3_2_lt, hu3_2_eq⟩ := addSlope_let hK3 hl3_1_lt hu3_1_eq hs23_lt a23_3 rfl
  have hl3_2_sub3 : a23_3.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_2_set, hs23]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl3_1_sub3
  have hu3_2_le : a23_3.2 ≤ 5 := by
    rw [hu3_2_eq]; exact uCard_le_five_of_sub hc (by decide) hl3_2_sub3
  replace p23 := skip_guard (decide_eq_true hu3_2_le) p23
  let b23 := addSlope K b13.1 b13.2 s23
  obtain ⟨hall23_set, hall23_lt, hallU23_eq⟩ := addSlope_let hK3 hall13_lt hallU13_eq hs23_lt b23 rfl
  have hsub_all_0_23 : a03.1.toFinset ⊆ b23.1.toFinset :=
    Finset.Subset.trans hsub_all_0_13 (by rw [hall23_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_23 : a13_1.1.toFinset ⊆ b23.1.toFinset :=
    Finset.Subset.trans hsub_all_1_13 (by rw [hall23_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_23 : a23_2.1.toFinset ⊆ b23.1.toFinset := by
    rw [hl2_3_set, hall23_set]; exact Finset.insert_subset_insert _ hsub_all_2_13
  have hsub_all_3_23 : a23_3.1.toFinset ⊆ b23.1.toFinset := by
    rw [hl3_2_set, hall23_set]; exact Finset.insert_subset_insert _ hsub_all_3_13
  have hgap23 : okGap useNo2Gap K b23.2 (a03.2 + a13_1.2 + a23_2.2 + a23_3.2) = true :=
    okGap_true hK2 hc hng (S_all := b23.1.toFinset)
      hl0_3_sub0 hl1_3_sub1 hl2_3_sub2 hl3_2_sub3 (Finset.empty_subset _)
      hsub_all_0_23 hsub_all_1_23 hsub_all_2_23 hsub_all_3_23 (Finset.empty_subset _)
      hallU23_eq (by rw [hu0_3_eq, hu1_3_eq, hu2_3_eq, hu3_2_eq, hUempty, Nat.add_zero])
  replace p23 := skip_guard hgap23 p23
  -- d04
  have p04 := forallRange_spec p23 (D 0 4) h0304 (by have := hc.bd 0 4 (by decide); omega)
  clear p23
  let s04 := slopeOf K (D 0 4)
  have hs04 : s04 = D 0 4 % K := slopeOf_eq (hc.bd 0 4 (by decide))
  have hs04_lt : s04 < K := by rw [hs04]; exact Nat.mod_lt _ (by omega)
  let a04 := addSlope K a03.1 a03.2 s04
  obtain ⟨hl0_4_set, hl0_4_lt, hu0_4_eq⟩ := addSlope_let hK3 hl0_3_lt hu0_3_eq hs04_lt a04 rfl
  have hl0_4_sub0 : a04.1.toFinset ⊆ slopes6 K D 0 := by
    rw [hl0_4_set, hs04]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl0_3_sub0
  have hu0_4_le : a04.2 ≤ 5 := by
    rw [hu0_4_eq]; exact uCard_le_five_of_sub hc (by decide) hl0_4_sub0
  replace p04 := skip_guard (decide_eq_true hu0_4_le) p04
  let b04 := addSlope K b23.1 b23.2 s04
  obtain ⟨hall04_set, hall04_lt, hallU04_eq⟩ := addSlope_let hK3 hall23_lt hallU23_eq hs04_lt b04 rfl
  have hl4_0_sub4 : ([s04] : List ℕ).toFinset ⊆ slopes6 K D 4 := by
    intro x hx; simp at hx; subst hx; rw [hs04]; exact mem_slopes6_symm hc (by decide)
  have hl4_0_lt : ∀ x ∈ ([s04] : List ℕ), x < K := by intro x hx; simp at hx; subst hx; exact hs04_lt
  have hU4_0 : (2 : ℕ) = (U K ([s04] : List ℕ).toFinset).card := by
    simpa using (U_singleton_card hK2 hs04_lt).symm
  have hsub_all_0_04 : a04.1.toFinset ⊆ b04.1.toFinset := by
    rw [hl0_4_set, hall04_set]; exact Finset.insert_subset_insert _ hsub_all_0_23
  have hsub_all_1_04 : a13_1.1.toFinset ⊆ b04.1.toFinset :=
    Finset.Subset.trans hsub_all_1_23 (by rw [hall04_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_04 : a23_2.1.toFinset ⊆ b04.1.toFinset :=
    Finset.Subset.trans hsub_all_2_23 (by rw [hall04_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_04 : a23_3.1.toFinset ⊆ b04.1.toFinset :=
    Finset.Subset.trans hsub_all_3_23 (by rw [hall04_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_04 : ([s04] : List ℕ).toFinset ⊆ b04.1.toFinset := by
    rw [hall04_set]; intro x hx; simp at hx ⊢; exact Or.inl hx
  have hgap04 : okGap useNo2Gap K b04.2 (a04.2 + a13_1.2 + a23_2.2 + a23_3.2 + 2) = true :=
    okGap_true hK2 hc hng (S_all := b04.1.toFinset)
      hl0_4_sub0 hl1_3_sub1 hl2_3_sub2 hl3_2_sub3 hl4_0_sub4
      hsub_all_0_04 hsub_all_1_04 hsub_all_2_04 hsub_all_3_04 hsub_all_4_04
      hallU04_eq (by rw [hu0_4_eq, hu1_3_eq, hu2_3_eq, hu3_2_eq, ← hU4_0])
  replace p04 := skip_guard hgap04 p04
  let d40 := oppDir K (D 0 4)
  have hd40 : d40 = D 4 0 := oppDir_eq (hc.bd 0 4 (by decide)) (hc.bd 4 0 (by decide)) (hc.opp 0 4 (by decide))
  -- d14
  have p14 := forallRange_spec p04 (D 1 4) (Nat.zero_le _) (by simpa using hc.bd 1 4 (by decide))
  clear p04
  have vt014 : validTriB K (2 * K) 0 (D 1 4) d40 = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 1 4 (by decide) (by decide) (by decide))
    rwa [hd01, ← hd40] at h
  replace p14 := skip_guard vt014 p14
  let s14 := slopeOf K (D 1 4)
  have hs14 : s14 = D 1 4 % K := slopeOf_eq (hc.bd 1 4 (by decide))
  have hs14_lt : s14 < K := by rw [hs14]; exact Nat.mod_lt _ (by omega)
  let a14_1 := addSlope K a13_1.1 a13_1.2 s14
  obtain ⟨hl1_4_set, hl1_4_lt, hu1_4_eq⟩ := addSlope_let hK3 hl1_3_lt hu1_3_eq hs14_lt a14_1 rfl
  have hl1_4_sub1 : a14_1.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_4_set, hs14]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_3_sub1
  have hu1_4_le : a14_1.2 ≤ 5 := by
    rw [hu1_4_eq]; exact uCard_le_five_of_sub hc (by decide) hl1_4_sub1
  replace p14 := skip_guard (decide_eq_true hu1_4_le) p14
  let a14_4 := addSlope K [s04] 2 s14
  obtain ⟨hl4_1_set, hl4_1_lt, hu4_1_eq⟩ := addSlope_let hK3 hl4_0_lt hU4_0 hs14_lt a14_4 rfl
  have hl4_1_sub4 : a14_4.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_1_set, hs14]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl4_0_sub4
  have hu4_1_le : a14_4.2 ≤ 5 := by
    rw [hu4_1_eq]; exact uCard_le_five_of_sub hc (by decide) hl4_1_sub4
  replace p14 := skip_guard (decide_eq_true hu4_1_le) p14
  let b14 := addSlope K b04.1 b04.2 s14
  obtain ⟨hall14_set, hall14_lt, hallU14_eq⟩ := addSlope_let hK3 hall04_lt hallU04_eq hs14_lt b14 rfl
  have hsub_all_0_14 : a04.1.toFinset ⊆ b14.1.toFinset :=
    Finset.Subset.trans hsub_all_0_04 (by rw [hall14_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_14 : a14_1.1.toFinset ⊆ b14.1.toFinset := by
    rw [hl1_4_set, hall14_set]; exact Finset.insert_subset_insert _ hsub_all_1_04
  have hsub_all_2_14 : a23_2.1.toFinset ⊆ b14.1.toFinset :=
    Finset.Subset.trans hsub_all_2_04 (by rw [hall14_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_14 : a23_3.1.toFinset ⊆ b14.1.toFinset :=
    Finset.Subset.trans hsub_all_3_04 (by rw [hall14_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_14 : a14_4.1.toFinset ⊆ b14.1.toFinset := by
    rw [hl4_1_set, hall14_set]; exact Finset.insert_subset_insert _ hsub_all_4_04
  have hgap14 : okGap useNo2Gap K b14.2 (a04.2 + a14_1.2 + a23_2.2 + a23_3.2 + a14_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b14.1.toFinset)
      hl0_4_sub0 hl1_4_sub1 hl2_3_sub2 hl3_2_sub3 hl4_1_sub4
      hsub_all_0_14 hsub_all_1_14 hsub_all_2_14 hsub_all_3_14 hsub_all_4_14
      hallU14_eq (by rw [hu0_4_eq, hu1_4_eq, hu2_3_eq, hu3_2_eq, hu4_1_eq])
  replace p14 := skip_guard hgap14 p14
  let d41 := oppDir K (D 1 4)
  have hd41 : d41 = D 4 1 := oppDir_eq (hc.bd 1 4 (by decide)) (hc.bd 4 1 (by decide)) (hc.opp 1 4 (by decide))
  -- d24
  have p24 := forallRange_spec p14 (D 2 4) (Nat.zero_le _) (by simpa using hc.bd 2 4 (by decide))
  clear p14
  have vt024 : validTriB K (2 * K) 0 (D 2 4) d40 = true := by
    have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 2 4 (by decide) (by decide) (by decide))
    rwa [hd02, ← hd40] at h
  have vt124 : validTriB K (2 * K) (D 1 2) (D 2 4) d41 = true := by
    have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 4 (by decide))
      (hc.bd 4 1 (by decide)) (hc.tri 1 2 4 (by decide) (by decide) (by decide))
    rwa [← hd41] at h
  replace p24 := skip_guard vt124 (skip_guard vt024 p24)
  let s24 := slopeOf K (D 2 4)
  have hs24 : s24 = D 2 4 % K := slopeOf_eq (hc.bd 2 4 (by decide))
  have hs24_lt : s24 < K := by rw [hs24]; exact Nat.mod_lt _ (by omega)
  let a24_2 := addSlope K a23_2.1 a23_2.2 s24
  obtain ⟨hl2_4_set, hl2_4_lt, hu2_4_eq⟩ := addSlope_let hK3 hl2_3_lt hu2_3_eq hs24_lt a24_2 rfl
  have hl2_4_sub2 : a24_2.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_4_set, hs24]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl2_3_sub2
  have hu2_4_le : a24_2.2 ≤ 5 := by
    rw [hu2_4_eq]; exact uCard_le_five_of_sub hc (by decide) hl2_4_sub2
  replace p24 := skip_guard (decide_eq_true hu2_4_le) p24
  let a24_4 := addSlope K a14_4.1 a14_4.2 s24
  obtain ⟨hl4_2_set, hl4_2_lt, hu4_2_eq⟩ := addSlope_let hK3 hl4_1_lt hu4_1_eq hs24_lt a24_4 rfl
  have hl4_2_sub4 : a24_4.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_2_set, hs24]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl4_1_sub4
  have hu4_2_le : a24_4.2 ≤ 5 := by
    rw [hu4_2_eq]; exact uCard_le_five_of_sub hc (by decide) hl4_2_sub4
  replace p24 := skip_guard (decide_eq_true hu4_2_le) p24
  let b24 := addSlope K b14.1 b14.2 s24
  obtain ⟨hall24_set, hall24_lt, hallU24_eq⟩ := addSlope_let hK3 hall14_lt hallU14_eq hs24_lt b24 rfl
  have hsub_all_0_24 : a04.1.toFinset ⊆ b24.1.toFinset :=
    Finset.Subset.trans hsub_all_0_14 (by rw [hall24_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_24 : a14_1.1.toFinset ⊆ b24.1.toFinset :=
    Finset.Subset.trans hsub_all_1_14 (by rw [hall24_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_24 : a24_2.1.toFinset ⊆ b24.1.toFinset := by
    rw [hl2_4_set, hall24_set]; exact Finset.insert_subset_insert _ hsub_all_2_14
  have hsub_all_3_24 : a23_3.1.toFinset ⊆ b24.1.toFinset :=
    Finset.Subset.trans hsub_all_3_14 (by rw [hall24_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_24 : a24_4.1.toFinset ⊆ b24.1.toFinset := by
    rw [hl4_2_set, hall24_set]; exact Finset.insert_subset_insert _ hsub_all_4_14
  have hgap24 : okGap useNo2Gap K b24.2 (a04.2 + a14_1.2 + a24_2.2 + a23_3.2 + a24_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b24.1.toFinset)
      hl0_4_sub0 hl1_4_sub1 hl2_4_sub2 hl3_2_sub3 hl4_2_sub4
      hsub_all_0_24 hsub_all_1_24 hsub_all_2_24 hsub_all_3_24 hsub_all_4_24
      hallU24_eq (by rw [hu0_4_eq, hu1_4_eq, hu2_4_eq, hu3_2_eq, hu4_2_eq])
  replace p24 := skip_guard hgap24 p24
  let d42 := oppDir K (D 2 4)
  have hd42 : d42 = D 4 2 := oppDir_eq (hc.bd 2 4 (by decide)) (hc.bd 4 2 (by decide)) (hc.opp 2 4 (by decide))
  -- d34
  have p34 := forallRange_spec p24 (D 3 4) (Nat.zero_le _) (by simpa using hc.bd 3 4 (by decide))
  clear p24
  have vt034 : validTriB K (2 * K) (D 0 3) (D 3 4) d40 = true := by
    have h := validTriB_of_validTri (hc.bd 0 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 3 4 (by decide) (by decide) (by decide))
    rwa [← hd40] at h
  have vt134 : validTriB K (2 * K) (D 1 3) (D 3 4) d41 = true := by
    have h := validTriB_of_validTri (hc.bd 1 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 1 (by decide)) (hc.tri 1 3 4 (by decide) (by decide) (by decide))
    rwa [← hd41] at h
  have vt234 : validTriB K (2 * K) (D 2 3) (D 3 4) d42 = true := by
    have h := validTriB_of_validTri (hc.bd 2 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 2 (by decide)) (hc.tri 2 3 4 (by decide) (by decide) (by decide))
    rwa [← hd42] at h
  replace p34 := skip_guard vt234 (skip_guard vt134 (skip_guard vt034 p34))
  let s34 := slopeOf K (D 3 4)
  have hs34 : s34 = D 3 4 % K := slopeOf_eq (hc.bd 3 4 (by decide))
  have hs34_lt : s34 < K := by rw [hs34]; exact Nat.mod_lt _ (by omega)
  let a34_3 := addSlope K a23_3.1 a23_3.2 s34
  obtain ⟨hl3_4_set, hl3_4_lt, hu3_4_eq⟩ := addSlope_let hK3 hl3_2_lt hu3_2_eq hs34_lt a34_3 rfl
  have hl3_4_sub3 : a34_3.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_4_set, hs34]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl3_2_sub3
  have hu3_4_le : a34_3.2 ≤ 5 := by
    rw [hu3_4_eq]; exact uCard_le_five_of_sub hc (by decide) hl3_4_sub3
  replace p34 := skip_guard (decide_eq_true hu3_4_le) p34
  let a34_4 := addSlope K a24_4.1 a24_4.2 s34
  obtain ⟨hl4_3_set, hl4_3_lt, hu4_3_eq⟩ := addSlope_let hK3 hl4_2_lt hu4_2_eq hs34_lt a34_4 rfl
  have hl4_3_sub4 : a34_4.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_3_set, hs34]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl4_2_sub4
  have hu4_3_le : a34_4.2 ≤ 5 := by
    rw [hu4_3_eq]; exact uCard_le_five_of_sub hc (by decide) hl4_3_sub4
  replace p34 := skip_guard (decide_eq_true hu4_3_le) p34
  let b34 := addSlope K b24.1 b24.2 s34
  obtain ⟨hall34_set, hall34_lt, hallU34_eq⟩ := addSlope_let hK3 hall24_lt hallU24_eq hs34_lt b34 rfl
  have hsub_all_0_34 : a04.1.toFinset ⊆ b34.1.toFinset :=
    Finset.Subset.trans hsub_all_0_24 (by rw [hall34_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_34 : a14_1.1.toFinset ⊆ b34.1.toFinset :=
    Finset.Subset.trans hsub_all_1_24 (by rw [hall34_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_34 : a24_2.1.toFinset ⊆ b34.1.toFinset :=
    Finset.Subset.trans hsub_all_2_24 (by rw [hall34_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_34 : a34_3.1.toFinset ⊆ b34.1.toFinset := by
    rw [hl3_4_set, hall34_set]; exact Finset.insert_subset_insert _ hsub_all_3_24
  have hsub_all_4_34 : a34_4.1.toFinset ⊆ b34.1.toFinset := by
    rw [hl4_3_set, hall34_set]; exact Finset.insert_subset_insert _ hsub_all_4_24
  have hgap34 : okGap useNo2Gap K b34.2 (a04.2 + a14_1.2 + a24_2.2 + a34_3.2 + a34_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b34.1.toFinset)
      hl0_4_sub0 hl1_4_sub1 hl2_4_sub2 hl3_4_sub3 hl4_3_sub4
      hsub_all_0_34 hsub_all_1_34 hsub_all_2_34 hsub_all_3_34 hsub_all_4_34
      hallU34_eq (by rw [hu0_4_eq, hu1_4_eq, hu2_4_eq, hu3_4_eq, hu4_3_eq])
  replace p34 := skip_guard hgap34 p34
  -- d05
  have p05 := forallRange_spec p34 (D 0 5) (Nat.zero_le _) (by simpa using hc.bd 0 5 (by decide))
  clear p34
  let s05 := slopeOf K (D 0 5)
  have hs05 : s05 = D 0 5 % K := slopeOf_eq (hc.bd 0 5 (by decide))
  have hs05_lt : s05 < K := by rw [hs05]; exact Nat.mod_lt _ (by omega)
  let a05 := addSlope K a04.1 a04.2 s05
  obtain ⟨hl0_5_set, _, hu0_5_eq⟩ := addSlope_let hK3 hl0_4_lt hu0_4_eq hs05_lt a05 rfl
  have hl0_5_sub0 : a05.1.toFinset ⊆ slopes6 K D 0 := by
    rw [hl0_5_set, hs05]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl0_4_sub0
  have hu0_5_le : a05.2 ≤ 5 := by
    rw [hu0_5_eq]; exact uCard_le_five_of_sub hc (by decide) hl0_5_sub0
  replace p05 := skip_guard (decide_eq_true hu0_5_le) p05
  let b05 := addSlope K b34.1 b34.2 s05
  obtain ⟨hall05_set, hall05_lt, hallU05_eq⟩ := addSlope_let hK3 hall34_lt hallU34_eq hs05_lt b05 rfl
  have hsub_all_0_05 : a05.1.toFinset ⊆ b05.1.toFinset := by
    rw [hl0_5_set, hall05_set]; exact Finset.insert_subset_insert _ hsub_all_0_34
  have hsub_all_1_05 : a14_1.1.toFinset ⊆ b05.1.toFinset :=
    Finset.Subset.trans hsub_all_1_34 (by rw [hall05_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_05 : a24_2.1.toFinset ⊆ b05.1.toFinset :=
    Finset.Subset.trans hsub_all_2_34 (by rw [hall05_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_05 : a34_3.1.toFinset ⊆ b05.1.toFinset :=
    Finset.Subset.trans hsub_all_3_34 (by rw [hall05_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_05 : a34_4.1.toFinset ⊆ b05.1.toFinset :=
    Finset.Subset.trans hsub_all_4_34 (by rw [hall05_set]; exact Finset.subset_insert _ _)
  have hgap05 : okGap useNo2Gap K b05.2 (a05.2 + a14_1.2 + a24_2.2 + a34_3.2 + a34_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b05.1.toFinset)
      hl0_5_sub0 hl1_4_sub1 hl2_4_sub2 hl3_4_sub3 hl4_3_sub4
      hsub_all_0_05 hsub_all_1_05 hsub_all_2_05 hsub_all_3_05 hsub_all_4_05
      hallU05_eq (by rw [hu0_5_eq, hu1_4_eq, hu2_4_eq, hu3_4_eq, hu4_3_eq])
  replace p05 := skip_guard hgap05 p05
  let d50 := oppDir K (D 0 5)
  have hd50 : d50 = D 5 0 := oppDir_eq (hc.bd 0 5 (by decide)) (hc.bd 5 0 (by decide)) (hc.opp 0 5 (by decide))
  -- d15
  have p15 := forallRange_spec p05 (D 1 5) (Nat.zero_le _) (by simpa using hc.bd 1 5 (by decide))
  clear p05
  have vt015 : validTriB K (2 * K) 0 (D 1 5) d50 = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 5 (by decide))
      (hc.bd 5 0 (by decide)) (hc.tri 0 1 5 (by decide) (by decide) (by decide))
    rwa [hd01, ← hd50] at h
  replace p15 := skip_guard vt015 p15
  let s15 := slopeOf K (D 1 5)
  have hs15 : s15 = D 1 5 % K := slopeOf_eq (hc.bd 1 5 (by decide))
  have hs15_lt : s15 < K := by rw [hs15]; exact Nat.mod_lt _ (by omega)
  let a15 := addSlope K a14_1.1 a14_1.2 s15
  obtain ⟨hl1_5_set, _, hu1_5_eq⟩ := addSlope_let hK3 hl1_4_lt hu1_4_eq hs15_lt a15 rfl
  have hl1_5_sub1 : a15.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_5_set, hs15]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_4_sub1
  have hu1_5_le : a15.2 ≤ 5 := by
    rw [hu1_5_eq]; exact uCard_le_five_of_sub hc (by decide) hl1_5_sub1
  replace p15 := skip_guard (decide_eq_true hu1_5_le) p15
  let b15 := addSlope K b05.1 b05.2 s15
  obtain ⟨hall15_set, hall15_lt, hallU15_eq⟩ := addSlope_let hK3 hall05_lt hallU05_eq hs15_lt b15 rfl
  have hsub_all_0_15 : a05.1.toFinset ⊆ b15.1.toFinset :=
    Finset.Subset.trans hsub_all_0_05 (by rw [hall15_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_15 : a15.1.toFinset ⊆ b15.1.toFinset := by
    rw [hl1_5_set, hall15_set]; exact Finset.insert_subset_insert _ hsub_all_1_05
  have hsub_all_2_15 : a24_2.1.toFinset ⊆ b15.1.toFinset :=
    Finset.Subset.trans hsub_all_2_05 (by rw [hall15_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_15 : a34_3.1.toFinset ⊆ b15.1.toFinset :=
    Finset.Subset.trans hsub_all_3_05 (by rw [hall15_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_15 : a34_4.1.toFinset ⊆ b15.1.toFinset :=
    Finset.Subset.trans hsub_all_4_05 (by rw [hall15_set]; exact Finset.subset_insert _ _)
  have hgap15 : okGap useNo2Gap K b15.2 (a05.2 + a15.2 + a24_2.2 + a34_3.2 + a34_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b15.1.toFinset)
      hl0_5_sub0 hl1_5_sub1 hl2_4_sub2 hl3_4_sub3 hl4_3_sub4
      hsub_all_0_15 hsub_all_1_15 hsub_all_2_15 hsub_all_3_15 hsub_all_4_15
      hallU15_eq (by rw [hu0_5_eq, hu1_5_eq, hu2_4_eq, hu3_4_eq, hu4_3_eq])
  replace p15 := skip_guard hgap15 p15
  let d51 := oppDir K (D 1 5)
  have hd51 : d51 = D 5 1 := oppDir_eq (hc.bd 1 5 (by decide)) (hc.bd 5 1 (by decide)) (hc.opp 1 5 (by decide))
  -- d25
  have p25 := forallRange_spec p15 (D 2 5) (Nat.zero_le _) (by simpa using hc.bd 2 5 (by decide))
  clear p15
  have vt025 : validTriB K (2 * K) 0 (D 2 5) d50 = true := by
    have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 5 (by decide))
      (hc.bd 5 0 (by decide)) (hc.tri 0 2 5 (by decide) (by decide) (by decide))
    rwa [hd02, ← hd50] at h
  have vt125 : validTriB K (2 * K) (D 1 2) (D 2 5) d51 = true := by
    have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 5 (by decide))
      (hc.bd 5 1 (by decide)) (hc.tri 1 2 5 (by decide) (by decide) (by decide))
    rwa [← hd51] at h
  replace p25 := skip_guard vt125 (skip_guard vt025 p25)
  let s25 := slopeOf K (D 2 5)
  have hs25 : s25 = D 2 5 % K := slopeOf_eq (hc.bd 2 5 (by decide))
  have hs25_lt : s25 < K := by rw [hs25]; exact Nat.mod_lt _ (by omega)
  let a25 := addSlope K a24_2.1 a24_2.2 s25
  obtain ⟨hl2_5_set, _, hu2_5_eq⟩ := addSlope_let hK3 hl2_4_lt hu2_4_eq hs25_lt a25 rfl
  have hl2_5_sub2 : a25.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_5_set, hs25]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl2_4_sub2
  have hu2_5_le : a25.2 ≤ 5 := by
    rw [hu2_5_eq]; exact uCard_le_five_of_sub hc (by decide) hl2_5_sub2
  replace p25 := skip_guard (decide_eq_true hu2_5_le) p25
  let b25 := addSlope K b15.1 b15.2 s25
  obtain ⟨hall25_set, hall25_lt, hallU25_eq⟩ := addSlope_let hK3 hall15_lt hallU15_eq hs25_lt b25 rfl
  have hsub_all_0_25 : a05.1.toFinset ⊆ b25.1.toFinset :=
    Finset.Subset.trans hsub_all_0_15 (by rw [hall25_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_25 : a15.1.toFinset ⊆ b25.1.toFinset :=
    Finset.Subset.trans hsub_all_1_15 (by rw [hall25_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_25 : a25.1.toFinset ⊆ b25.1.toFinset := by
    rw [hl2_5_set, hall25_set]; exact Finset.insert_subset_insert _ hsub_all_2_15
  have hsub_all_3_25 : a34_3.1.toFinset ⊆ b25.1.toFinset :=
    Finset.Subset.trans hsub_all_3_15 (by rw [hall25_set]; exact Finset.subset_insert _ _)
  have hsub_all_4_25 : a34_4.1.toFinset ⊆ b25.1.toFinset :=
    Finset.Subset.trans hsub_all_4_15 (by rw [hall25_set]; exact Finset.subset_insert _ _)
  have hgap25 : okGap useNo2Gap K b25.2 (a05.2 + a15.2 + a25.2 + a34_3.2 + a34_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b25.1.toFinset)
      hl0_5_sub0 hl1_5_sub1 hl2_5_sub2 hl3_4_sub3 hl4_3_sub4
      hsub_all_0_25 hsub_all_1_25 hsub_all_2_25 hsub_all_3_25 hsub_all_4_25
      hallU25_eq (by rw [hu0_5_eq, hu1_5_eq, hu2_5_eq, hu3_4_eq, hu4_3_eq])
  replace p25 := skip_guard hgap25 p25
  let d52 := oppDir K (D 2 5)
  have hd52 : d52 = D 5 2 := oppDir_eq (hc.bd 2 5 (by decide)) (hc.bd 5 2 (by decide)) (hc.opp 2 5 (by decide))
  -- d35
  have p35 := forallRange_spec p25 (D 3 5) (Nat.zero_le _) (by simpa using hc.bd 3 5 (by decide))
  clear p25
  have vt035 : validTriB K (2 * K) (D 0 3) (D 3 5) d50 = true := by
    have h := validTriB_of_validTri (hc.bd 0 3 (by decide)) (hc.bd 3 5 (by decide))
      (hc.bd 5 0 (by decide)) (hc.tri 0 3 5 (by decide) (by decide) (by decide))
    rwa [← hd50] at h
  have vt135 : validTriB K (2 * K) (D 1 3) (D 3 5) d51 = true := by
    have h := validTriB_of_validTri (hc.bd 1 3 (by decide)) (hc.bd 3 5 (by decide))
      (hc.bd 5 1 (by decide)) (hc.tri 1 3 5 (by decide) (by decide) (by decide))
    rwa [← hd51] at h
  have vt235 : validTriB K (2 * K) (D 2 3) (D 3 5) d52 = true := by
    have h := validTriB_of_validTri (hc.bd 2 3 (by decide)) (hc.bd 3 5 (by decide))
      (hc.bd 5 2 (by decide)) (hc.tri 2 3 5 (by decide) (by decide) (by decide))
    rwa [← hd52] at h
  replace p35 := skip_guard vt235 (skip_guard vt135 (skip_guard vt035 p35))
  let s35 := slopeOf K (D 3 5)
  have hs35 : s35 = D 3 5 % K := slopeOf_eq (hc.bd 3 5 (by decide))
  have hs35_lt : s35 < K := by rw [hs35]; exact Nat.mod_lt _ (by omega)
  let a35 := addSlope K a34_3.1 a34_3.2 s35
  obtain ⟨hl3_5_set, _, hu3_5_eq⟩ := addSlope_let hK3 hl3_4_lt hu3_4_eq hs35_lt a35 rfl
  have hl3_5_sub3 : a35.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_5_set, hs35]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl3_4_sub3
  have hu3_5_le : a35.2 ≤ 5 := by
    rw [hu3_5_eq]; exact uCard_le_five_of_sub hc (by decide) hl3_5_sub3
  replace p35 := skip_guard (decide_eq_true hu3_5_le) p35
  let b35 := addSlope K b25.1 b25.2 s35
  obtain ⟨hall35_set, _, hallU35_eq⟩ := addSlope_let hK3 hall25_lt hallU25_eq hs35_lt b35 rfl
  have hsub_all_0_35 : a05.1.toFinset ⊆ b35.1.toFinset :=
    Finset.Subset.trans hsub_all_0_25 (by rw [hall35_set]; exact Finset.subset_insert _ _)
  have hsub_all_1_35 : a15.1.toFinset ⊆ b35.1.toFinset :=
    Finset.Subset.trans hsub_all_1_25 (by rw [hall35_set]; exact Finset.subset_insert _ _)
  have hsub_all_2_35 : a25.1.toFinset ⊆ b35.1.toFinset :=
    Finset.Subset.trans hsub_all_2_25 (by rw [hall35_set]; exact Finset.subset_insert _ _)
  have hsub_all_3_35 : a35.1.toFinset ⊆ b35.1.toFinset := by
    rw [hl3_5_set, hall35_set]; exact Finset.insert_subset_insert _ hsub_all_3_25
  have hsub_all_4_35 : a34_4.1.toFinset ⊆ b35.1.toFinset :=
    Finset.Subset.trans hsub_all_4_25 (by rw [hall35_set]; exact Finset.subset_insert _ _)
  have hgap35 : okGap useNo2Gap K b35.2 (a05.2 + a15.2 + a25.2 + a35.2 + a34_4.2) = true :=
    okGap_true hK2 hc hng (S_all := b35.1.toFinset)
      hl0_5_sub0 hl1_5_sub1 hl2_5_sub2 hl3_5_sub3 hl4_3_sub4
      hsub_all_0_35 hsub_all_1_35 hsub_all_2_35 hsub_all_3_35 hsub_all_4_35
      hallU35_eq (by rw [hu0_5_eq, hu1_5_eq, hu2_5_eq, hu3_5_eq, hu4_3_eq])
  replace p35 := skip_guard hgap35 p35
  let d53 := oppDir K (D 3 5)
  have hd53 : d53 = D 5 3 := oppDir_eq (hc.bd 3 5 (by decide)) (hc.bd 5 3 (by decide)) (hc.opp 3 5 (by decide))
  -- d45
  have p45 := forallRange_spec p35 (D 4 5) (Nat.zero_le _) (by simpa using hc.bd 4 5 (by decide))
  clear p35
  have vt045 : validTriB K (2 * K) (D 0 4) (D 4 5) d50 = true := by
    have h := validTriB_of_validTri (hc.bd 0 4 (by decide)) (hc.bd 4 5 (by decide))
      (hc.bd 5 0 (by decide)) (hc.tri 0 4 5 (by decide) (by decide) (by decide))
    rwa [← hd50] at h
  have vt145 : validTriB K (2 * K) (D 1 4) (D 4 5) d51 = true := by
    have h := validTriB_of_validTri (hc.bd 1 4 (by decide)) (hc.bd 4 5 (by decide))
      (hc.bd 5 1 (by decide)) (hc.tri 1 4 5 (by decide) (by decide) (by decide))
    rwa [← hd51] at h
  have vt245 : validTriB K (2 * K) (D 2 4) (D 4 5) d52 = true := by
    have h := validTriB_of_validTri (hc.bd 2 4 (by decide)) (hc.bd 4 5 (by decide))
      (hc.bd 5 2 (by decide)) (hc.tri 2 4 5 (by decide) (by decide) (by decide))
    rwa [← hd52] at h
  have vt345 : validTriB K (2 * K) (D 3 4) (D 4 5) d53 = true := by
    have h := validTriB_of_validTri (hc.bd 3 4 (by decide)) (hc.bd 4 5 (by decide))
      (hc.bd 5 3 (by decide)) (hc.tri 3 4 5 (by decide) (by decide) (by decide))
    rwa [← hd53] at h
  replace p45 := skip_guard vt345 (skip_guard vt245 (skip_guard vt145 (skip_guard vt045 p45)))
  let s45 := slopeOf K (D 4 5)
  have hs45 : s45 = D 4 5 % K := slopeOf_eq (hc.bd 4 5 (by decide))
  have hs45_lt : s45 < K := by rw [hs45]; exact Nat.mod_lt _ (by omega)
  let a45 := addSlope K a34_4.1 a34_4.2 s45
  obtain ⟨hl4_5_set, _, hu4_5_eq⟩ := addSlope_let hK3 hl4_3_lt hu4_3_eq hs45_lt a45 rfl
  have hl4_5_sub4 : a45.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_5_set, hs45]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl4_3_sub4
  have hu4_5_le : a45.2 ≤ 5 := by
    rw [hu4_5_eq]; exact uCard_le_five_of_sub hc (by decide) hl4_5_sub4
  replace p45 := skip_guard (decide_eq_true hu4_5_le) p45
  exact Bool.noConfusion p45

private lemma checkCase2_sound {K : ℕ} (hK : 5 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D)
    (hd01 : D 0 1 = 0) (hd02 : D 0 2 = 1) (hd03 : D 0 3 = 2) (hd04 : D 0 4 = 3)
    (hdist : ∀ a b c : Fin 6, a.val < 5 → b.val < 5 → c.val < 5 →
      a ≠ b → a ≠ c → b ≠ c → D a b % K ≠ D a c % K)
    (hchk : checkCase2 K = true) : False := by
  have hK3 : 3 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have opp0 : ∀ j : Fin 6, j ≠ 0 → D 0 j < K → D j 0 = D 0 j + K := by
    intro j hj hlt
    have := oppDir_eq (hc.bd 0 j hj.symm) (hc.bd j 0 hj) (hc.opp 0 j hj.symm)
    unfold oppDir at this; rw [if_pos hlt] at this; exact this.symm
  have hd20 : D 2 0 = K + 1 := by
    have := opp0 2 (by decide) (by rw [hd02]; omega); rw [hd02] at this; omega
  have hd30 : D 3 0 = K + 2 := by
    have := opp0 3 (by decide) (by rw [hd03]; omega); rw [hd03] at this; omega
  have hd40 : D 4 0 = K + 3 := by
    have := opp0 4 (by decide) (by rw [hd04]; omega); rw [hd04] at this; omega
  have h10m : D 1 0 % K = 0 := by rw [mod_K_symm hc (by decide), hd01]; exact Nat.mod_eq_of_lt (by omega)
  have h20m : D 2 0 % K = 1 := by rw [mod_K_symm hc (by decide), hd02]; exact Nat.mod_eq_of_lt (by omega)
  have h30m : D 3 0 % K = 2 := by rw [mod_K_symm hc (by decide), hd03]; exact Nat.mod_eq_of_lt (by omega)
  have h40m : D 4 0 % K = 3 := by rw [mod_K_symm hc (by decide), hd04]; exact Nat.mod_eq_of_lt (by omega)
  have h1_sub : ([0] : List ℕ).toFinset ⊆ slopes6 K D 1 := by
    intro x hx; simp at hx; subst hx; rw [← h10m]; exact mem_slopes6 (by decide)
  have h2_sub : ([1] : List ℕ).toFinset ⊆ slopes6 K D 2 := by
    intro x hx; simp at hx; subst hx; rw [← h20m]; exact mem_slopes6 (by decide)
  have h3_sub : ([2] : List ℕ).toFinset ⊆ slopes6 K D 3 := by
    intro x hx; simp at hx; subst hx; rw [← h30m]; exact mem_slopes6 (by decide)
  have h4_sub : ([3] : List ℕ).toFinset ⊆ slopes6 K D 4 := by
    intro x hx; simp at hx; subst hx; rw [← h40m]; exact mem_slopes6 (by decide)
  have h1_lt : ∀ x ∈ ([0] : List ℕ), x < K := by intro x hx; simp at hx; omega
  have h2_lt : ∀ x ∈ ([1] : List ℕ), x < K := by intro x hx; simp at hx; omega
  have h3_lt : ∀ x ∈ ([2] : List ℕ), x < K := by intro x hx; simp at hx; omega
  have h4_lt : ∀ x ∈ ([3] : List ℕ), x < K := by intro x hx; simp at hx; omega
  have hU1 : (2 : ℕ) = (U K ([0] : List ℕ).toFinset).card := by simpa using (U_singleton_card hK2 (by omega)).symm
  have hU2 : (2 : ℕ) = (U K ([1] : List ℕ).toFinset).card := by simpa using (U_singleton_card hK2 (by omega)).symm
  have hU3 : (2 : ℕ) = (U K ([2] : List ℕ).toFinset).card := by simpa using (U_singleton_card hK2 (by omega)).symm
  have hU4 : (2 : ℕ) = (U K ([3] : List ℕ).toFinset).card := by simpa using (U_singleton_card hK2 (by omega)).symm
  have notMem : ∀ (x : ℕ) (l : List ℕ), x ∉ l.toFinset → memL x l = false := by
    intro x l hx
    exact Bool.eq_false_iff.mpr fun h => hx (List.mem_toFinset.mpr ((memL_iff x l).mp h))
  -- d12
  have p12 := forallRange_spec (by unfold checkCase2 at hchk; exact hchk) (D 1 2) (Nat.zero_le _) (by simpa using hc.bd 1 2 (by decide))
  have vt012 : validTriB K (2 * K) 0 (D 1 2) (K + 1) = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 2 (by decide))
      (hc.bd 2 0 (by decide)) (hc.tri 0 1 2 (by decide) (by decide) (by decide))
    rwa [hd01, hd20] at h
  have p12 := skip_guard vt012 p12
  let s12 := slopeOf K (D 1 2)
  have hs12 : s12 = D 1 2 % K := slopeOf_eq (hc.bd 1 2 (by decide))
  have hs12_lt : s12 < K := by rw [hs12]; exact Nat.mod_lt _ (by omega)
  have nm12_1 : memL s12 [0] = false := notMem _ _ (by
    rw [hs12]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    rw [← h10m]; exact hdist 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have nm12_2 : memL s12 [1] = false := notMem _ _ (by
    rw [hs12]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    rw [← h20m, mod_K_symm hc (i := 1) (j := 2) (by decide)]
    exact hdist 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p12 := skip_or_guard nm12_1 nm12_2 p12
  let a1_2 := addSlope K [0] 2 s12
  let a2_1 := addSlope K [1] 2 s12
  obtain ⟨hl1_2_set, hl1_2_lt, hu1_2_eq⟩ := addSlope_spec hK3 h1_lt hU1 hs12_lt
  obtain ⟨hl2_1_set, hl2_1_lt, hu2_1_eq⟩ := addSlope_spec hK3 h2_lt hU2 hs12_lt
  have hl1_2_sub : a1_2.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_2_set, hs12]; exact Finset.insert_subset (mem_slopes6 (by decide)) h1_sub
  have hl2_1_sub : a2_1.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_1_set, hs12]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) h2_sub
  have hu1_2_le : a1_2.2 ≤ 5 := by rw [hu1_2_eq, ← hl1_2_set]; exact uCard_le_five_of_sub hc (by decide) hl1_2_sub
  have hu2_1_le : a2_1.2 ≤ 5 := by rw [hu2_1_eq, ← hl2_1_set]; exact uCard_le_five_of_sub hc (by decide) hl2_1_sub
  have p12 := skip_guard (show (decide (a1_2.2 ≤ 5) && decide (a2_1.2 ≤ 5)) = true by simp [hu1_2_le, hu2_1_le]) p12
  -- d13
  have p13 := forallRange_spec p12 (D 1 3) (Nat.zero_le _) (by simpa using hc.bd 1 3 (by decide))
  have vt013 : validTriB K (2 * K) 0 (D 1 3) (K + 2) = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 3 (by decide))
      (hc.bd 3 0 (by decide)) (hc.tri 0 1 3 (by decide) (by decide) (by decide))
    rwa [hd01, hd30] at h
  have p13 := skip_guard vt013 p13
  let s13 := slopeOf K (D 1 3)
  have hs13 : s13 = D 1 3 % K := slopeOf_eq (hc.bd 1 3 (by decide))
  have hs13_lt : s13 < K := by rw [hs13]; exact Nat.mod_lt _ (by omega)
  have nm13_1 : memL s13 a1_2.1 = false := notMem _ _ (by
    rw [hs13, hl1_2_set, hs12]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or]
    exact ⟨hdist 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h10m]; exact hdist 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have nm13_3 : memL s13 [2] = false := notMem _ _ (by
    rw [hs13]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    rw [← h30m, mod_K_symm hc (i := 1) (j := 3) (by decide)]
    exact hdist 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p13 := skip_or_guard nm13_1 nm13_3 p13
  let a1_3 := addSlope K a1_2.1 a1_2.2 s13
  let a3_1 := addSlope K [2] 2 s13
  obtain ⟨hl1_3_set, hl1_3_lt, hu1_3_eq⟩ :=
    addSlope_spec hK3 hl1_2_lt (u := a1_2.2) (by rw [hu1_2_eq, hl1_2_set]) hs13_lt
  obtain ⟨hl3_1_set, hl3_1_lt, hu3_1_eq⟩ := addSlope_spec hK3 h3_lt hU3 hs13_lt
  have hl1_3_sub : a1_3.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_3_set, hs13]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_2_sub
  have hl3_1_sub : a3_1.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_1_set, hs13]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) h3_sub
  have hu1_3_le : a1_3.2 ≤ 5 := by rw [hu1_3_eq, ← hl1_3_set]; exact uCard_le_five_of_sub hc (by decide) hl1_3_sub
  have hu3_1_le : a3_1.2 ≤ 5 := by rw [hu3_1_eq, ← hl3_1_set]; exact uCard_le_five_of_sub hc (by decide) hl3_1_sub
  have p13 := skip_guard (show (decide (a1_3.2 ≤ 5) && decide (a3_1.2 ≤ 5)) = true by simp [hu1_3_le, hu3_1_le]) p13
  let d31 := oppDir K (D 1 3)
  have hd31 : d31 = D 3 1 := oppDir_eq (hc.bd 1 3 (by decide)) (hc.bd 3 1 (by decide)) (hc.opp 1 3 (by decide))
  -- d23
  have p23 := forallRange_spec p13 (D 2 3) (Nat.zero_le _) (by simpa using hc.bd 2 3 (by decide))
  have vt023 : validTriB K (2 * K) 1 (D 2 3) (K + 2) = true := by
    have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 3 (by decide))
      (hc.bd 3 0 (by decide)) (hc.tri 0 2 3 (by decide) (by decide) (by decide))
    rwa [hd02, hd30] at h
  have vt123 : validTriB K (2 * K) (D 1 2) (D 2 3) d31 = true := by
    have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 3 (by decide))
      (hc.bd 3 1 (by decide)) (hc.tri 1 2 3 (by decide) (by decide) (by decide))
    rwa [← hd31] at h
  have p23 := skip_guard vt123 (skip_guard vt023 p23)
  let s23 := slopeOf K (D 2 3)
  have hs23 : s23 = D 2 3 % K := slopeOf_eq (hc.bd 2 3 (by decide))
  have hs23_lt : s23 < K := by rw [hs23]; exact Nat.mod_lt _ (by omega)
  have nm23_2 : memL s23 a2_1.1 = false := notMem _ _ (by
    rw [hs23, hl2_1_set, hs12]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or]
    exact ⟨by rw [mod_K_symm hc (i := 1) (j := 2) (by decide)]
              exact hdist 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h20m]; exact hdist 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have nm23_3 : memL s23 a3_1.1 = false := notMem _ _ (by
    rw [hs23, hl3_1_set, hs13]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, not_or]
    exact ⟨by rw [mod_K_symm hc (i := 2) (j := 3) (by decide), mod_K_symm hc (i := 1) (j := 3) (by decide)]
              exact hdist 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h30m, mod_K_symm hc (i := 2) (j := 3) (by decide)]
         exact hdist 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have p23 := skip_or_guard nm23_2 nm23_3 p23
  let a2_3 := addSlope K a2_1.1 a2_1.2 s23
  let a3_2 := addSlope K a3_1.1 a3_1.2 s23
  obtain ⟨hl2_3_set, hl2_3_lt, hu2_3_eq⟩ :=
    addSlope_spec hK3 hl2_1_lt (u := a2_1.2) (by rw [hu2_1_eq, hl2_1_set]) hs23_lt
  obtain ⟨hl3_2_set, hl3_2_lt, hu3_2_eq⟩ :=
    addSlope_spec hK3 hl3_1_lt (u := a3_1.2) (by rw [hu3_1_eq, hl3_1_set]) hs23_lt
  have hl2_3_sub : a2_3.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_3_set, hs23]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl2_1_sub
  have hl3_2_sub : a3_2.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_2_set, hs23]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl3_1_sub
  have hu2_3_le : a2_3.2 ≤ 5 := by rw [hu2_3_eq, ← hl2_3_set]; exact uCard_le_five_of_sub hc (by decide) hl2_3_sub
  have hu3_2_le : a3_2.2 ≤ 5 := by rw [hu3_2_eq, ← hl3_2_set]; exact uCard_le_five_of_sub hc (by decide) hl3_2_sub
  have p23 := skip_guard (show (decide (a2_3.2 ≤ 5) && decide (a3_2.2 ≤ 5)) = true by simp [hu2_3_le, hu3_2_le]) p23
  -- d14
  have p14 := forallRange_spec p23 (D 1 4) (Nat.zero_le _) (by simpa using hc.bd 1 4 (by decide))
  have vt014 : validTriB K (2 * K) 0 (D 1 4) (K + 3) = true := by
    have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 1 4 (by decide) (by decide) (by decide))
    rwa [hd01, hd40] at h
  have p14 := skip_guard vt014 p14
  let s14 := slopeOf K (D 1 4)
  have hs14 : s14 = D 1 4 % K := slopeOf_eq (hc.bd 1 4 (by decide))
  have hs14_lt : s14 < K := by rw [hs14]; exact Nat.mod_lt _ (by omega)
  have nm14_1 : memL s14 a1_3.1 = false := notMem _ _ (by
    rw [hs14, hl1_3_set, hl1_2_set, hs13, hs12]; simp only [List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨hdist 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdist 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h10m]; exact hdist 1 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have nm14_4 : memL s14 [3] = false := notMem _ _ (by
    rw [hs14]; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    rw [← h40m, mod_K_symm hc (i := 1) (j := 4) (by decide)]
    exact hdist 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p14 := skip_or_guard nm14_1 nm14_4 p14
  let a1_4 := addSlope K a1_3.1 a1_3.2 s14
  let a4_1 := addSlope K [3] 2 s14
  obtain ⟨hl1_4_set, _, hu1_4_eq⟩ :=
    addSlope_spec hK3 hl1_3_lt (u := a1_3.2) (by rw [hu1_3_eq, hl1_3_set]) hs14_lt
  obtain ⟨hl4_1_set, hl4_1_lt, hu4_1_eq⟩ := addSlope_spec hK3 h4_lt hU4 hs14_lt
  have hl1_4_sub : a1_4.1.toFinset ⊆ slopes6 K D 1 := by
    rw [hl1_4_set, hs14]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl1_3_sub
  have hl4_1_sub : a4_1.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_1_set, hs14]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) h4_sub
  have hu1_4_le : a1_4.2 ≤ 5 := by rw [hu1_4_eq, ← hl1_4_set]; exact uCard_le_five_of_sub hc (by decide) hl1_4_sub
  have hu4_1_le : a4_1.2 ≤ 5 := by rw [hu4_1_eq, ← hl4_1_set]; exact uCard_le_five_of_sub hc (by decide) hl4_1_sub
  have p14 := skip_guard (show (decide (a1_4.2 ≤ 5) && decide (a4_1.2 ≤ 5)) = true by simp [hu1_4_le, hu4_1_le]) p14
  let d41 := oppDir K (D 1 4)
  have hd41 : d41 = D 4 1 := oppDir_eq (hc.bd 1 4 (by decide)) (hc.bd 4 1 (by decide)) (hc.opp 1 4 (by decide))
  -- d24
  have p24 := forallRange_spec p14 (D 2 4) (Nat.zero_le _) (by simpa using hc.bd 2 4 (by decide))
  have vt024 : validTriB K (2 * K) 1 (D 2 4) (K + 3) = true := by
    have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 2 4 (by decide) (by decide) (by decide))
    rwa [hd02, hd40] at h
  have vt124 : validTriB K (2 * K) (D 1 2) (D 2 4) d41 = true := by
    have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 4 (by decide))
      (hc.bd 4 1 (by decide)) (hc.tri 1 2 4 (by decide) (by decide) (by decide))
    rwa [← hd41] at h
  have p24 := skip_guard vt124 (skip_guard vt024 p24)
  let s24 := slopeOf K (D 2 4)
  have hs24 : s24 = D 2 4 % K := slopeOf_eq (hc.bd 2 4 (by decide))
  have hs24_lt : s24 < K := by rw [hs24]; exact Nat.mod_lt _ (by omega)
  have nm24_2 : memL s24 a2_3.1 = false := notMem _ _ (by
    rw [hs24, hl2_3_set, hl2_1_set, hs23, hs12]; simp only [List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨hdist 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [mod_K_symm hc (i := 1) (j := 2) (by decide)]
         exact hdist 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h20m]; exact hdist 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have nm24_4 : memL s24 a4_1.1 = false := notMem _ _ (by
    rw [hs24, hl4_1_set, hs14]; simp only [List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨by rw [mod_K_symm hc (i := 2) (j := 4) (by decide), mod_K_symm hc (i := 1) (j := 4) (by decide)]
              exact hdist 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h40m, mod_K_symm hc (i := 2) (j := 4) (by decide)]
         exact hdist 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have p24 := skip_or_guard nm24_2 nm24_4 p24
  let a2_4 := addSlope K a2_3.1 a2_3.2 s24
  let a4_2 := addSlope K a4_1.1 a4_1.2 s24
  obtain ⟨hl2_4_set, _, hu2_4_eq⟩ :=
    addSlope_spec hK3 hl2_3_lt (u := a2_3.2) (by rw [hu2_3_eq, hl2_3_set]) hs24_lt
  obtain ⟨hl4_2_set, hl4_2_lt, hu4_2_eq⟩ :=
    addSlope_spec hK3 hl4_1_lt (u := a4_1.2) (by rw [hu4_1_eq, hl4_1_set]) hs24_lt
  have hl2_4_sub : a2_4.1.toFinset ⊆ slopes6 K D 2 := by
    rw [hl2_4_set, hs24]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl2_3_sub
  have hl4_2_sub : a4_2.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_2_set, hs24]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl4_1_sub
  have hu2_4_le : a2_4.2 ≤ 5 := by rw [hu2_4_eq, ← hl2_4_set]; exact uCard_le_five_of_sub hc (by decide) hl2_4_sub
  have hu4_2_le : a4_2.2 ≤ 5 := by rw [hu4_2_eq, ← hl4_2_set]; exact uCard_le_five_of_sub hc (by decide) hl4_2_sub
  have p24 := skip_guard (show (decide (a2_4.2 ≤ 5) && decide (a4_2.2 ≤ 5)) = true by simp [hu2_4_le, hu4_2_le]) p24
  let d42 := oppDir K (D 2 4)
  have hd42 : d42 = D 4 2 := oppDir_eq (hc.bd 2 4 (by decide)) (hc.bd 4 2 (by decide)) (hc.opp 2 4 (by decide))
  -- d34
  have p34 := forallRange_spec p24 (D 3 4) (Nat.zero_le _) (by simpa using hc.bd 3 4 (by decide))
  have vt034 : validTriB K (2 * K) 2 (D 3 4) (K + 3) = true := by
    have h := validTriB_of_validTri (hc.bd 0 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 0 (by decide)) (hc.tri 0 3 4 (by decide) (by decide) (by decide))
    rwa [hd03, hd40] at h
  have vt134 : validTriB K (2 * K) (D 1 3) (D 3 4) d41 = true := by
    have h := validTriB_of_validTri (hc.bd 1 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 1 (by decide)) (hc.tri 1 3 4 (by decide) (by decide) (by decide))
    rwa [← hd41] at h
  have vt234 : validTriB K (2 * K) (D 2 3) (D 3 4) d42 = true := by
    have h := validTriB_of_validTri (hc.bd 2 3 (by decide)) (hc.bd 3 4 (by decide))
      (hc.bd 4 2 (by decide)) (hc.tri 2 3 4 (by decide) (by decide) (by decide))
    rwa [← hd42] at h
  have p34 := skip_guard vt234 (skip_guard vt134 (skip_guard vt034 p34))
  let s34 := slopeOf K (D 3 4)
  have hs34 : s34 = D 3 4 % K := slopeOf_eq (hc.bd 3 4 (by decide))
  have hs34_lt : s34 < K := by rw [hs34]; exact Nat.mod_lt _ (by omega)
  have nm34_3 : memL s34 a3_2.1 = false := notMem _ _ (by
    rw [hs34, hl3_2_set, hl3_1_set, hs23, hs13]; simp only [List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨by rw [mod_K_symm hc (i := 2) (j := 3) (by decide)]
              exact hdist 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [mod_K_symm hc (i := 1) (j := 3) (by decide)]
         exact hdist 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h30m]; exact hdist 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have nm34_4 : memL s34 a4_2.1 = false := notMem _ _ (by
    rw [hs34, hl4_2_set, hl4_1_set, hs24, hs14]; simp only [List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨by rw [mod_K_symm hc (i := 3) (j := 4) (by decide), mod_K_symm hc (i := 2) (j := 4) (by decide)]
              exact hdist 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [mod_K_symm hc (i := 3) (j := 4) (by decide), mod_K_symm hc (i := 1) (j := 4) (by decide)]
         exact hdist 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [← h40m, mod_K_symm hc (i := 3) (j := 4) (by decide)]
         exact hdist 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
  have p34 := skip_or_guard nm34_3 nm34_4 p34
  let a3_4 := addSlope K a3_2.1 a3_2.2 s34
  let a4_3 := addSlope K a4_2.1 a4_2.2 s34
  obtain ⟨hl3_4_set, _, hu3_4_eq⟩ :=
    addSlope_spec hK3 hl3_2_lt (u := a3_2.2) (by rw [hu3_2_eq, hl3_2_set]) hs34_lt
  obtain ⟨hl4_3_set, _, hu4_3_eq⟩ :=
    addSlope_spec hK3 hl4_2_lt (u := a4_2.2) (by rw [hu4_2_eq, hl4_2_set]) hs34_lt
  have hl3_4_sub : a3_4.1.toFinset ⊆ slopes6 K D 3 := by
    rw [hl3_4_set, hs34]; exact Finset.insert_subset (mem_slopes6 (by decide)) hl3_2_sub
  have hl4_3_sub : a4_3.1.toFinset ⊆ slopes6 K D 4 := by
    rw [hl4_3_set, hs34]; exact Finset.insert_subset (mem_slopes6_symm hc (by decide)) hl4_2_sub
  have hu3_4_le : a3_4.2 ≤ 5 := by rw [hu3_4_eq, ← hl3_4_set]; exact uCard_le_five_of_sub hc (by decide) hl3_4_sub
  have hu4_3_le : a4_3.2 ≤ 5 := by rw [hu4_3_eq, ← hl4_3_set]; exact uCard_le_five_of_sub hc (by decide) hl4_3_sub
  have p34 := skip_guard (show (decide (a3_4.2 ≤ 5) && decide (a4_3.2 ≤ 5)) = true by simp [hu3_4_le, hu4_3_le]) p34
  by_cases hgt : K > 5
  · rw [if_pos hgt] at p34; exact Bool.noConfusion p34
  · rw [if_neg hgt] at p34
    have p05 := forallRange_spec p34 (D 0 5) (Nat.zero_le _) (by simpa using hc.bd 0 5 (by decide))
    let d50 := oppDir K (D 0 5)
    have hd50 : d50 = D 5 0 := oppDir_eq (hc.bd 0 5 (by decide)) (hc.bd 5 0 (by decide)) (hc.opp 0 5 (by decide))
    have p15 := forallRange_spec p05 (D 1 5) (Nat.zero_le _) (by simpa using hc.bd 1 5 (by decide))
    have vt015 : validTriB K (2 * K) 0 (D 1 5) d50 = true := by
      have h := validTriB_of_validTri (hc.bd 0 1 (by decide)) (hc.bd 1 5 (by decide))
        (hc.bd 5 0 (by decide)) (hc.tri 0 1 5 (by decide) (by decide) (by decide))
      rwa [hd01, ← hd50] at h
    have p15 := skip_guard vt015 p15
    let d51 := oppDir K (D 1 5)
    have hd51 : d51 = D 5 1 := oppDir_eq (hc.bd 1 5 (by decide)) (hc.bd 5 1 (by decide)) (hc.opp 1 5 (by decide))
    have p25 := forallRange_spec p15 (D 2 5) (Nat.zero_le _) (by simpa using hc.bd 2 5 (by decide))
    have vt025 : validTriB K (2 * K) 1 (D 2 5) d50 = true := by
      have h := validTriB_of_validTri (hc.bd 0 2 (by decide)) (hc.bd 2 5 (by decide))
        (hc.bd 5 0 (by decide)) (hc.tri 0 2 5 (by decide) (by decide) (by decide))
      rwa [hd02, ← hd50] at h
    have vt125 : validTriB K (2 * K) (D 1 2) (D 2 5) d51 = true := by
      have h := validTriB_of_validTri (hc.bd 1 2 (by decide)) (hc.bd 2 5 (by decide))
        (hc.bd 5 1 (by decide)) (hc.tri 1 2 5 (by decide) (by decide) (by decide))
      rwa [← hd51] at h
    have p25 := skip_guard vt125 (skip_guard vt025 p25)
    let d52 := oppDir K (D 2 5)
    have hd52 : d52 = D 5 2 := oppDir_eq (hc.bd 2 5 (by decide)) (hc.bd 5 2 (by decide)) (hc.opp 2 5 (by decide))
    have p35 := forallRange_spec p25 (D 3 5) (Nat.zero_le _) (by simpa using hc.bd 3 5 (by decide))
    have vt035 : validTriB K (2 * K) 2 (D 3 5) d50 = true := by
      have h := validTriB_of_validTri (hc.bd 0 3 (by decide)) (hc.bd 3 5 (by decide))
        (hc.bd 5 0 (by decide)) (hc.tri 0 3 5 (by decide) (by decide) (by decide))
      rwa [hd03, ← hd50] at h
    have vt135 : validTriB K (2 * K) (D 1 3) (D 3 5) d51 = true := by
      have h := validTriB_of_validTri (hc.bd 1 3 (by decide)) (hc.bd 3 5 (by decide))
        (hc.bd 5 1 (by decide)) (hc.tri 1 3 5 (by decide) (by decide) (by decide))
      rwa [← hd51] at h
    have vt235 : validTriB K (2 * K) (D 2 3) (D 3 5) d52 = true := by
      have h := validTriB_of_validTri (hc.bd 2 3 (by decide)) (hc.bd 3 5 (by decide))
        (hc.bd 5 2 (by decide)) (hc.tri 2 3 5 (by decide) (by decide) (by decide))
      rwa [← hd52] at h
    have p35 := skip_guard vt235 (skip_guard vt135 (skip_guard vt035 p35))
    let d53 := oppDir K (D 3 5)
    have hd53 : d53 = D 5 3 := oppDir_eq (hc.bd 3 5 (by decide)) (hc.bd 5 3 (by decide)) (hc.opp 3 5 (by decide))
    have p45 := forallRange_spec p35 (D 4 5) (Nat.zero_le _) (by simpa using hc.bd 4 5 (by decide))
    have vt045 : validTriB K (2 * K) 3 (D 4 5) d50 = true := by
      have h := validTriB_of_validTri (hc.bd 0 4 (by decide)) (hc.bd 4 5 (by decide))
        (hc.bd 5 0 (by decide)) (hc.tri 0 4 5 (by decide) (by decide) (by decide))
      rwa [hd04, ← hd50] at h
    have vt145 : validTriB K (2 * K) (D 1 4) (D 4 5) d51 = true := by
      have h := validTriB_of_validTri (hc.bd 1 4 (by decide)) (hc.bd 4 5 (by decide))
        (hc.bd 5 1 (by decide)) (hc.tri 1 4 5 (by decide) (by decide) (by decide))
      rwa [← hd51] at h
    have vt245 : validTriB K (2 * K) (D 2 4) (D 4 5) d52 = true := by
      have h := validTriB_of_validTri (hc.bd 2 4 (by decide)) (hc.bd 4 5 (by decide))
        (hc.bd 5 2 (by decide)) (hc.tri 2 4 5 (by decide) (by decide) (by decide))
      rwa [← hd52] at h
    have vt345 : validTriB K (2 * K) (D 3 4) (D 4 5) d53 = true := by
      have h := validTriB_of_validTri (hc.bd 3 4 (by decide)) (hc.bd 4 5 (by decide))
        (hc.bd 5 3 (by decide)) (hc.tri 3 4 5 (by decide) (by decide) (by decide))
      rwa [← hd53] at h
    have p45 := skip_guard vt345 (skip_guard vt245 (skip_guard vt145 (skip_guard vt045 p45)))
    exact Bool.noConfusion p45

-- Pure kernel finite checks for K = 5..17

private theorem c2_all : forallRange 5 13 (fun K => checkCase2 K) = true := by rfl

set_option maxHeartbeats 2000000 in
private theorem c1_5 : checkCase1 5 false = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_6 : checkCase1 6 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_7 : checkCase1 7 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_8 : checkCase1 8 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_9 : checkCase1 9 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_10 : checkCase1 10 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_11 : checkCase1 11 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_12 : checkCase1 12 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_13 : checkCase1 13 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_14 : checkCase1 14 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_15 : checkCase1 15 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_16 : checkCase1 16 true = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_17 : checkCase1 17 true = true := by rfl

private lemma checkCase1_true {K : ℕ} (h5 : 5 ≤ K) (h17 : K ≤ 17) :
    checkCase1 K (decide (6 ≤ K)) = true := by
  interval_cases K
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11
  · exact c1_12
  · exact c1_13
  · exact c1_14
  · exact c1_15
  · exact c1_16
  · exact c1_17

private lemma checkCase2_true {K : ℕ} (h5 : 5 ≤ K) (h17 : K ≤ 17) :
    checkCase2 K = true :=
  forallRange_spec c2_all K h5 (by omega)

-- Symmetry reduction to Case 1 or Case 2

private lemma same_slope_imp_same_dir {K : ℕ} (hK : 3 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmod : D a b % K = D a c % K) : D a b = D a c := by
  have ht := hc.tri b a c hab.symm hac hbc
  unfold validTri at ht
  have hba := hc.bd b a hab.symm
  have hac_lt := hc.bd a c hac
  have hab_lt := hc.bd a b hab
  have h1 : 2 ≤ (D a c + 2 * K - D b a) % (2 * K) ∧
      (D a c + 2 * K - D b a) % (2 * K) + 2 ≤ 2 * K := by
    rcases ht with h | h <;> omega
  rw [residue hac_lt hba] at h1
  rw [rem_cases hab_lt, rem_cases hac_lt] at hmod
  rcases hc.opp a b hab with ho | ho <;> split_ifs at h1 hmod <;> omega

private lemma adj_slope_same_sign {K : ℕ} (hK : 5 ≤ K) {D : Fin 6 → Fin 6 → ℕ}
    (hc : Config6 K D) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj : D a c % K = (D a b % K + 1) % K) :
    D a c = (D a b + 1) % (2 * K) := by
  have ht := hc.tri b a c hab.symm hac hbc
  unfold validTri at ht
  have hba := hc.bd b a hab.symm
  have hac_lt := hc.bd a c hac
  have hab_lt := hc.bd a b hab
  have h1 : 2 ≤ (D a c + 2 * K - D b a) % (2 * K) ∧
      (D a c + 2 * K - D b a) % (2 * K) + 2 ≤ 2 * K := by
    rcases ht with h | h <;> omega
  rw [residue hac_lt hba] at h1
  rw [rem_cases hab_lt, rem_cases hac_lt] at hadj
  rw [rem_cases (by omega : D a b + 1 < 2 * (2 * K))]
  rcases hc.opp a b hab with ho | ho
  · by_cases hlt : D a b < K
    · omega
    · rw [if_neg hlt] at hadj
      rw [rem_cases (by omega : D a b - K + 1 < 2 * K)] at hadj
      split_ifs at h1 hadj ⊢ <;> omega
  · by_cases hlt : D a b < K
    · rw [if_pos hlt] at hadj
      rw [rem_cases (by omega : D a b + 1 < 2 * K)] at hadj
      split_ifs at h1 hadj ⊢ <;> omega
    · omega

private lemma closed_succ_range {K : ℕ} (_hK : 1 ≤ K) {T : Finset ℕ}
    (hT_lt : ∀ x ∈ T, x < K) (hne : T.Nonempty)
    (hclosed : ∀ x ∈ T, (x + 1) % K ∈ T) : Finset.range K ⊆ T := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hstep : ∀ m : ℕ, (x₀ + m) % K ∈ T := by
    intro m
    induction m with
    | zero => simpa [Nat.mod_eq_of_lt (hT_lt x₀ hx₀)] using hx₀
    | succ m ih =>
      have h1 := hclosed _ ih
      rwa [show ((x₀ + m) % K + 1) % K = (x₀ + (m + 1)) % K by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]] at h1
  intro y hy
  have hy_lt := Finset.mem_range.mp hy
  have hx₀_lt := hT_lt x₀ hx₀
  let m := (y + K - x₀) % K
  have hm_eq : (x₀ + m) % K = y := by
    dsimp only [m]
    rw [residue hy_lt hx₀_lt]
    split_ifs with hle
    · rw [show x₀ + (y - x₀) = y by omega, Nat.mod_eq_of_lt hy_lt]
    · rw [show x₀ + (y + K - x₀) = y + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
  rw [← hm_eq]
  exact hstep m

private lemma exists_arc4 {K : ℕ} (hK : 5 ≤ K) {S : Finset ℕ}
    (hS_lt : ∀ x ∈ S, x < K) (hcard : S.card = 4) (hU : (U K S).card ≤ 5) :
    ∃ c < K, c ∈ S ∧ (c + 1) % K ∈ S ∧ (c + 2) % K ∈ S ∧ (c + 3) % K ∈ S := by
  let B := S.filter (fun s => (s + 1) % K ∉ S)
  have hU_eq : U K S = S ∪ B.image (fun s => (s + 1) % K) := by
    ext t
    simp only [U, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (h | ⟨s, hs, rfl⟩)
      · exact Or.inl h
      · by_cases h1 : (s + 1) % K ∈ S
        · exact Or.inl h1
        · exact Or.inr ⟨s, ⟨hs, h1⟩, rfl⟩
    · rintro (h | ⟨s, ⟨hs, _⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, hs, rfl⟩
  have hdisj : Disjoint S (B.image (fun s => (s + 1) % K)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hmem
    obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_filter.mp hsB).2 ht
  have hB_img : (B.image (fun s => (s + 1) % K)).card = B.card :=
    Finset.card_image_of_injOn (fun a ha b hb heq =>
      succMod_inj (by omega) (hS_lt a (Finset.mem_filter.mp ha).1)
        (hS_lt b (Finset.mem_filter.mp hb).1) heq)
  rw [hU_eq, Finset.card_union_of_disjoint hdisj, hB_img, hcard] at hU
  have hB_le1 : B.card ≤ 1 := by omega
  have hB_ne : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    have hcl : ∀ x ∈ S, (x + 1) % K ∈ S := by
      intro x hx
      by_contra hnot
      have : x ∈ B := Finset.mem_filter.mpr ⟨hx, hnot⟩
      rw [hBempty] at this; exact Finset.notMem_empty x this
    have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsub := closed_succ_range (by omega) hS_lt hneS hcl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at hle; omega
  obtain ⟨b, hbB⟩ := hB_ne
  have hB_eq : B = {b} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hbB, fun x hx => by
    by_contra hne
    have h2 : 2 ≤ B.card := by
      calc 2 = ({x, b} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ B.card := Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hbB))
    omega⟩
  have hbS : b ∈ S := (Finset.mem_filter.mp hbB).1
  have hb_lt : b < K := hS_lt b hbS
  -- Walk backwards 3 steps from b: every x in S \ {b} has (x+1)%K in S
  let p (x : ℕ) : ℕ := (x + K - 1) % K
  have hp_lt : ∀ x, p x < K := fun x => Nat.mod_lt _ (by omega)
  have hp_succ : ∀ x < K, (p x + 1) % K = x := by
    intro x hx; dsimp only [p]
    rw [residue hx (by omega)]
    split_ifs with h1
    · rw [show x - 1 + 1 = x by omega, Nat.mod_eq_of_lt hx]
    · have hx0 : x = 0 := by omega
      subst hx0; rw [show 0 + K - 1 + 1 = K by omega, Nat.mod_self]
  have has_pred : ∀ T : Finset ℕ, T ⊆ S → T.Nonempty → T.card < 4 → b ∈ T →
      (∀ x ∈ T, x ≠ b → (x + 1) % K ∈ T) → ∃ y ∈ S \ T, (y + 1) % K ∈ T := by
    intro T hTS _ hTlt _ _
    have hST_ne : (S \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS]; omega
    by_contra hnone
    push Not at hnone
    have hcl : ∀ x ∈ S \ T, (x + 1) % K ∈ S \ T := by
      intro x hx
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hxT := (Finset.mem_sdiff.mp hx).2
      have hxb : x ≠ b := fun h => hxT (h ▸ ‹b ∈ T›)
      have hsuccS : (x + 1) % K ∈ S := by
        by_contra hnot
        have : x ∈ B := Finset.mem_filter.mpr ⟨hxS, hnot⟩
        rw [hB_eq, Finset.mem_singleton] at this; exact hxb this
      exact Finset.mem_sdiff.mpr ⟨hsuccS, hnone x hx⟩
    have hsub := closed_succ_range (by omega) (fun x hx => hS_lt x (Finset.mem_sdiff.mp hx).1) hST_ne hcl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, Finset.card_sdiff_of_subset hTS, hcard] at hle; omega
  have h1_mem : p b ∈ S := by
    obtain ⟨y, hy, hyt⟩ := has_pred {b} (Finset.singleton_subset_iff.mpr hbS)
      (Finset.singleton_nonempty b) (by simp) (Finset.mem_singleton_self b)
      (fun x hx hne => (hne (Finset.mem_singleton.mp hx)).elim)
    have hyb : (y + 1) % K = b := Finset.mem_singleton.mp hyt
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hyp : y = p b := succMod_inj (by omega) (hS_lt y hyS) (hp_lt b) (hyb.trans (hp_succ b hb_lt).symm)
    rwa [← hyp]
  have h1_ne : p b ≠ b := by
    dsimp only [p]; rw [residue hb_lt (by omega)]; split_ifs <;> omega
  have h2_mem : p (p b) ∈ S := by
    obtain ⟨y, hy, hyt⟩ := has_pred {p b, b}
      (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr hbS))
      (Finset.insert_nonempty _ _) (by rw [Finset.card_pair h1_ne]; omega)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (fun x hx hne => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [hp_succ b hb_lt]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · exact (hne (Finset.mem_singleton.mp hx')).elim)
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hyT : y ∉ ({p b, b} : Finset ℕ) := (Finset.mem_sdiff.mp hy).2
    rcases Finset.mem_insert.mp hyt with heq | heq
    · have hyp : y = p (p b) := succMod_inj (by omega) (hS_lt y hyS) (hp_lt _)
        (heq.trans (hp_succ _ (hp_lt b)).symm)
      rwa [← hyp]
    · have hyb : (y + 1) % K = b := Finset.mem_singleton.mp heq
      have hyp : y = p b := succMod_inj (by omega) (hS_lt y hyS) (hp_lt b)
        (hyb.trans (hp_succ b hb_lt).symm)
      exact (hyT (hyp ▸ Finset.mem_insert_self _ _)).elim
  have h2_ne1 : p (p b) ≠ p b := by
    have hpb : p b < K := hp_lt b
    generalize p b = x at hpb
    dsimp only [p]; rw [residue hpb (by omega)]; split_ifs <;> omega
  have h2_ne0 : p (p b) ≠ b := by
    intro h
    have h1 : (p (p b) + 1) % K = (b + 1) % K := congrArg (fun x => (x + 1) % K) h
    rw [hp_succ _ (hp_lt b)] at h1
    dsimp only [p] at h1
    rw [residue hb_lt (by omega), rem_cases (by omega : b + 1 < 2 * K)] at h1
    split_ifs at h1 <;> omega
  have h3_mem : p (p (p b)) ∈ S := by
    let T3 : Finset ℕ := {p (p b), p b, b}
    have hT3_card : T3.card = 3 := by
      dsimp only [T3]
      rw [Finset.card_insert_of_notMem (by simp [h2_ne1, h2_ne0]), Finset.card_pair h1_ne]
    obtain ⟨y, hy, hyt⟩ := has_pred T3
      (Finset.insert_subset h2_mem (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr hbS)))
      (Finset.insert_nonempty _ _) (by rw [hT3_card]; omega)
      (by simp [T3])
      (fun x hx hne => by
        simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inl (hp_succ _ (hp_lt b)))
        · exact Or.inr (Or.inr (hp_succ b hb_lt))
        · exact (hne rfl).elim)
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hyT : y ∉ T3 := (Finset.mem_sdiff.mp hy).2
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hyt
    rcases hyt with heq | heq | heq
    · have hyp : y = p (p (p b)) := succMod_inj (by omega) (hS_lt y hyS) (hp_lt _)
        (heq.trans (hp_succ _ (hp_lt _)).symm)
      rwa [← hyp]
    · have hyp : y = p (p b) := succMod_inj (by omega) (hS_lt y hyS) (hp_lt _)
        (heq.trans (hp_succ _ (hp_lt b)).symm)
      exact (hyT (by simp [T3, hyp])).elim
    · have hyp : y = p b := succMod_inj (by omega) (hS_lt y hyS) (hp_lt b)
        (heq.trans (hp_succ b hb_lt).symm)
      exact (hyT (by simp [T3, hyp])).elim
  let c := p (p (p b))
  refine ⟨c, hp_lt _, h3_mem, ?_, ?_, ?_⟩
  · have : (c + 1) % K = p (p b) := hp_succ _ (hp_lt _)
    rw [this]; exact h2_mem
  · have h1 : (c + 2) % K = ((c + 1) % K + 1) % K := by
      rw [show c + 2 = c + 1 + 1 by omega]; simp [Nat.add_mod]
    rw [h1]; dsimp only [c]; rw [hp_succ _ (hp_lt _), hp_succ _ (hp_lt b)]
    exact h1_mem
  · have h2 : (c + 3) % K = (((c + 1) % K + 1) % K + 1) % K := by
      rw [show c + 3 = c + 1 + 1 + 1 by omega]; simp [Nat.add_mod]
    rw [h2]; dsimp only [c]; rw [hp_succ _ (hp_lt _), hp_succ _ (hp_lt b), hp_succ b hb_lt]
    exact hbS

private lemma perm_fin6_fix5_triple {a b c : Fin 6}
    (ha : a.val < 5) (hb : b.val < 5) (hc : c.val < 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 6), σ 5 = 5 ∧ σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  let R : Finset (Fin 6) := ({0, 1, 2, 3, 4} : Finset (Fin 6)) \ {a, b, c}
  have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ {0, 1, 2, 3, 4} := by
    intro x hx
    have hx5 : x.val < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    fin_cases x <;> simp_all
  have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hRcard : R.card = 2 := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset hsub, hcard3]; decide
  obtain ⟨d, e, hde, hR_eq⟩ := Finset.card_eq_two.mp hRcard
  have hd_mem : d ∈ R := hR_eq ▸ Finset.mem_insert_self d {e}
  have he_mem : e ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
  have hd5 : d ≠ 5 := by
    have h1 := (Finset.mem_sdiff.mp hd_mem).1; fin_cases d <;> simp at h1 ⊢
  have he5 : e ≠ 5 := by
    have h1 := (Finset.mem_sdiff.mp he_mem).1; fin_cases e <;> simp at h1 ⊢
  have ha5 : a ≠ 5 := fun h => by subst h; omega
  have hb5 : b ≠ 5 := fun h => by subst h; omega
  have hc5 : c ≠ 5 := fun h => by subst h; omega
  have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
  have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
  have hdc : d ≠ c := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
  have hea : e ≠ a := fun h => (Finset.mem_sdiff.mp he_mem).2 (by simp [h])
  have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp he_mem).2 (by simp [h])
  have hec : e ≠ c := fun h => (Finset.mem_sdiff.mp he_mem).2 (by simp [h])
  let f : Fin 6 → Fin 6 := ![a, b, c, d, e, 5]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim |
        exact (hac hij).elim | exact (hac hij.symm).elim |
        exact (hbc hij).elim | exact (hbc hij.symm).elim |
        exact (hda hij).elim | exact (hda hij.symm).elim |
        exact (hdb hij).elim | exact (hdb hij.symm).elim |
        exact (hdc hij).elim | exact (hdc hij.symm).elim |
        exact (hea hij).elim | exact (hea hij.symm).elim |
        exact (heb hij).elim | exact (heb hij.symm).elim |
        exact (hec hij).elim | exact (hec hij.symm).elim |
        exact (hde hij).elim | exact (hde hij.symm).elim |
        exact (ha5 hij).elim | exact (ha5 hij.symm).elim |
        exact (hb5 hij).elim | exact (hb5 hij.symm).elim |
        exact (hc5 hij).elim | exact (hc5 hij.symm).elim |
        exact (hd5 hij).elim | exact (hd5 hij.symm).elim |
        exact (he5 hij).elim | exact (he5 hij.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

private lemma perm_fin6_fix05 {x1 x2 x3 x4 : Fin 6}
    (hx1 : x1 ≠ 0 ∧ x1 ≠ 5) (hx2 : x2 ≠ 0 ∧ x2 ≠ 5)
    (hx3 : x3 ≠ 0 ∧ x3 ≠ 5) (hx4 : x4 ≠ 0 ∧ x4 ≠ 5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    ∃ σ : Equiv.Perm (Fin 6), σ 5 = 5 ∧ σ 0 = 0 ∧ σ 1 = x1 ∧ σ 2 = x2 ∧ σ 3 = x3 ∧ σ 4 = x4 := by
  let f : Fin 6 → Fin 6 := ![0, x1, x2, x3, x4, 5]
  have h05 : (0 : Fin 6) ≠ 5 := by decide
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact (h05 hij).elim | exact (h05 hij.symm).elim |
        exact (hx1.1 hij).elim | exact (hx1.1 hij.symm).elim |
        exact (hx1.2 hij).elim | exact (hx1.2 hij.symm).elim |
        exact (hx2.1 hij).elim | exact (hx2.1 hij.symm).elim |
        exact (hx2.2 hij).elim | exact (hx2.2 hij.symm).elim |
        exact (hx3.1 hij).elim | exact (hx3.1 hij.symm).elim |
        exact (hx3.2 hij).elim | exact (hx3.2 hij.symm).elim |
        exact (hx4.1 hij).elim | exact (hx4.1 hij.symm).elim |
        exact (hx4.2 hij).elim | exact (hx4.2 hij.symm).elim |
        exact (h12 hij).elim | exact (h12 hij.symm).elim |
        exact (h13 hij).elim | exact (h13 hij.symm).elim |
        exact (h14 hij).elim | exact (h14 hij.symm).elim |
        exact (h23 hij).elim | exact (h23 hij.symm).elim |
        exact (h24 hij).elim | exact (h24 hij.symm).elim |
        exact (h34 hij).elim | exact (h34 hij.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma no_six_small {K : ℕ} (h5 : 5 ≤ K) (h17 : K ≤ 17)
    {D : Fin 6 → Fin 6 → ℕ} (hc : Config6 K D)
    (hng : 6 ≤ K → no2gap K D) : False := by
  by_cases hcone : ∃ a b c : Fin 6, a.val < 5 ∧ b.val < 5 ∧ c.val < 5 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D a b = D a c
  · obtain ⟨a, b, c, ha, hb, hcv, hab, hac, hbc, hdeq⟩ := hcone
    obtain ⟨σ, hσ5, hσ0, hσ1, hσ2⟩ := perm_fin6_fix5_triple ha hb hcv hab hac hbc
    obtain ⟨hc1, hng1⟩ := perm_config6 hc σ hσ5
    let D1 : Fin 6 → Fin 6 → ℕ := fun i j => D (σ i) (σ j)
    change Config6 K D1 at hc1
    change no2gap K D → no2gap K D1 at hng1
    have hD1_eq : D1 0 1 = D1 0 2 := by dsimp only [D1]; rw [hσ0, hσ1, hσ2]; exact hdeq
    obtain ⟨hc2, hng2⟩ := rot_config6 (by omega) hc1 (D1 0 1) (hc1.bd 0 1 (by decide))
    let D2 : Fin 6 → Fin 6 → ℕ := fun i j => (D1 i j + 2 * K - D1 0 1) % (2 * K)
    change Config6 K D2 at hc2
    change no2gap K D1 → no2gap K D2 at hng2
    have hD2_01 : D2 0 1 = 0 := by
      dsimp only [D2]; rw [residue (hc1.bd 0 1 (by decide)) (hc1.bd 0 1 (by decide)), if_pos le_rfl, Nat.sub_self]
    have hD2_02 : D2 0 2 = 0 := by
      dsimp only [D2]; rw [← hD1_eq, residue (hc1.bd 0 1 (by decide)) (hc1.bd 0 1 (by decide)), if_pos le_rfl, Nat.sub_self]
    have hD2_12_range : (2 ≤ D2 1 2 ∧ D2 1 2 ≤ K - 2) ∨ (K + 2 ≤ D2 1 2 ∧ D2 1 2 ≤ 2 * K - 2) := by
      have ht := hc2.tri 0 1 2 (by decide) (by decide) (by decide)
      unfold validTri at ht
      have hd20 : D2 2 0 = K := by
        have := oppDir_eq (hc2.bd 0 2 (by decide)) (hc2.bd 2 0 (by decide)) (hc2.opp 0 2 (by decide))
        rw [hD2_02] at this; unfold oppDir at this; simpa [show 0 < K by omega] using this.symm
      rw [hD2_01, hd20, residue (hc2.bd 1 2 (by decide)) (by omega),
          residue (by omega) (hc2.bd 1 2 (by decide)), residue (by omega) (by omega)] at ht
      rcases ht with h | h <;> split_ifs at h <;> omega
    have hex3 : ∃ D3 : Fin 6 → Fin 6 → ℕ, Config6 K D3 ∧ (6 ≤ K → no2gap K D3) ∧
        D3 0 1 = 0 ∧ D3 0 2 = 0 ∧ 2 ≤ D3 1 2 ∧ D3 1 2 ≤ K - 2 := by
      rcases hD2_12_range with hlo | hhi
      · exact ⟨D2, hc2, fun h => hng2 (hng1 (hng h)), hD2_01, hD2_02, hlo.1, hlo.2⟩
      · obtain ⟨hc3, hng3⟩ := perm_config6 hc2 (Equiv.swap 1 2) (by decide)
        refine ⟨fun i j => D2 (Equiv.swap 1 2 i) (Equiv.swap 1 2 j), hc3,
          fun h => hng3 (hng2 (hng1 (hng h))), ?_, ?_, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using hD2_02
        · simpa [Equiv.swap_apply_def] using hD2_01
        · have hop := hc2.opp 1 2 (by decide)
          have hbd := hc2.bd 2 1 (by decide)
          have h21 : D2 2 1 = D2 1 2 - K := by rcases hop with h | h <;> omega
          simpa [Equiv.swap_apply_def, h21] using (show 2 ≤ D2 1 2 - K by omega)
        · have hop := hc2.opp 1 2 (by decide)
          have hbd := hc2.bd 2 1 (by decide)
          have h21 : D2 2 1 = D2 1 2 - K := by rcases hop with h | h <;> omega
          simpa [Equiv.swap_apply_def, h21] using (show D2 1 2 - K ≤ K - 2 by omega)
    obtain ⟨D3, hc3, hng3, h3_01, h3_02, h3_lo, h3_hi⟩ := hex3
    have hex4 : ∃ D4 : Fin 6 → Fin 6 → ℕ, Config6 K D4 ∧ (6 ≤ K → no2gap K D4) ∧
        D4 0 1 = 0 ∧ D4 0 2 = 0 ∧ 2 ≤ D4 1 2 ∧ D4 1 2 ≤ K / 2 := by
      by_cases hhalf : D3 1 2 ≤ K / 2
      · exact ⟨D3, hc3, hng3, h3_01, h3_02, h3_lo, hhalf⟩
      · obtain ⟨hc3r, hng3r⟩ := refl_config6 (by omega) hc3
        let D3r : Fin 6 → Fin 6 → ℕ := fun i j => (2 * K - D3 i j) % (2 * K)
        change Config6 K D3r at hc3r
        change no2gap K D3 → no2gap K D3r at hng3r
        obtain ⟨hc4, hng4⟩ := perm_config6 hc3r (Equiv.swap 1 2) (by decide)
        refine ⟨fun i j => D3r (Equiv.swap 1 2 i) (Equiv.swap 1 2 j), hc4,
          fun h => hng4 (hng3r (hng3 h)), ?_, ?_, ?_, ?_⟩
        · simp [D3r, Equiv.swap_apply_def, h3_02]
        · simp [D3r, Equiv.swap_apply_def, h3_01]
        · have h21 : D3 2 1 = D3 1 2 + K := by
            rcases hc3.opp 1 2 (by decide) with h | h <;> have := hc3.bd 2 1 (by decide) <;> omega
          have h21r : D3r 2 1 = K - D3 1 2 := by
            dsimp only [D3r]; rw [h21, show 2 * K - (D3 1 2 + K) = K - D3 1 2 by omega,
              Nat.mod_eq_of_lt (by omega)]
          simpa [Equiv.swap_apply_def, h21r] using (show 2 ≤ K - D3 1 2 by omega)
        · have h21 : D3 2 1 = D3 1 2 + K := by
            rcases hc3.opp 1 2 (by decide) with h | h <;> have := hc3.bd 2 1 (by decide) <;> omega
          have h21r : D3r 2 1 = K - D3 1 2 := by
            dsimp only [D3r]; rw [h21, show 2 * K - (D3 1 2 + K) = K - D3 1 2 by omega,
              Nat.mod_eq_of_lt (by omega)]
          simpa [Equiv.swap_apply_def, h21r] using (show K - D3 1 2 ≤ K / 2 by omega)
    obtain ⟨D4, hc4, hng4, h4_01, h4_02, h4_lo, h4_hi⟩ := hex4
    have hex5 : ∃ D5 : Fin 6 → Fin 6 → ℕ, Config6 K D5 ∧ (6 ≤ K → no2gap K D5) ∧
        D5 0 1 = 0 ∧ D5 0 2 = 0 ∧ 2 ≤ D5 1 2 ∧ D5 1 2 ≤ K / 2 ∧ D5 0 3 ≤ D5 0 4 := by
      by_cases h34 : D4 0 3 ≤ D4 0 4
      · exact ⟨D4, hc4, hng4, h4_01, h4_02, h4_lo, h4_hi, h34⟩
      · obtain ⟨hc5, hng5⟩ := perm_config6 hc4 (Equiv.swap 3 4) (by decide)
        refine ⟨fun i j => D4 (Equiv.swap 3 4 i) (Equiv.swap 3 4 j), hc5,
          fun h => hng5 (hng4 h), ?_, ?_, ?_, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h4_01
        · simpa [Equiv.swap_apply_def] using h4_02
        · simpa [Equiv.swap_apply_def] using h4_lo
        · simpa [Equiv.swap_apply_def] using h4_hi
        · simpa [Equiv.swap_apply_def] using (show D4 0 4 ≤ D4 0 3 by omega)
    obtain ⟨D5, hc5, hng5, h5_01, h5_02, h5_lo, h5_hi, h5_34⟩ := hex5
    exact checkCase1_sound h5 hc5 (fun h => hng5 (of_decide_eq_true h))
      h5_01 h5_02 h5_lo h5_hi h5_34 (checkCase1_true h5 h17)
  · -- Case 2: No cone inside {0..4}
    push Not at hcone
    have hdist : ∀ a b c : Fin 6, a.val < 5 → b.val < 5 → c.val < 5 →
        a ≠ b → a ≠ c → b ≠ c → D a b % K ≠ D a c % K := by
      intro a b c ha hb hcv hab hac hbc hmod
      exact hcone a b c ha hb hcv hab hac hbc (same_slope_imp_same_dir (by omega) hc hab hac hbc hmod)
    let Q : Finset (Fin 6) := {1, 2, 3, 4}
    have hQ_lt5 : ∀ x ∈ Q, x.val < 5 := by intro x hx; fin_cases x <;> simp [Q] at hx ⊢
    have hQ_ne0 : ∀ x ∈ Q, (0 : Fin 6) ≠ x := by intro x hx; fin_cases x <;> simp [Q] at hx ⊢
    have hQ05 : ∀ x ∈ Q, x ≠ 0 ∧ x ≠ 5 := by intro x hx; fin_cases x <;> simp [Q] at hx ⊢
    let S0 := Q.image (fun j => D 0 j % K)
    have hS0_card : S0.card = 4 := by
      have hinj : Set.InjOn (fun j => D 0 j % K) Q := by
        intro x hx y hy hxy
        by_contra hne
        exact hdist 0 x y (by decide) (hQ_lt5 x hx) (hQ_lt5 y hy) (hQ_ne0 x hx) (hQ_ne0 y hy) hne hxy
      rw [Finset.card_image_of_injOn hinj]; decide
    have hS0_sub : S0 ⊆ slopes6 K D 0 := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨(hQ_ne0 j hj).symm, Finset.mem_univ j⟩, rfl⟩
    have hS0_lt : ∀ s ∈ S0, s < K := by
      intro s hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact Nat.mod_lt _ (by omega)
    have hS0_U : (U K S0).card ≤ 5 := uCard_le_five_of_sub hc (by decide) hS0_sub
    obtain ⟨c, hc_lt, hc0, hc1, hc2, hc3⟩ := exists_arc4 h5 hS0_lt hS0_card hS0_U
    obtain ⟨x1, hx1Q, hx1⟩ := Finset.mem_image.mp hc0
    obtain ⟨x2, hx2Q, hx2⟩ := Finset.mem_image.mp hc1
    obtain ⟨x3, hx3Q, hx3⟩ := Finset.mem_image.mp hc2
    obtain ⟨x4, hx4Q, hx4⟩ := Finset.mem_image.mp hc3
    have hne_c : ∀ a b : ℕ, a < 4 → b < 4 → a ≠ b → (c + a) % K ≠ (c + b) % K := by
      intro a b ha hb hab
      rw [rem_cases (by omega : c + a < 2 * K), rem_cases (by omega : c + b < 2 * K)]
      split_ifs <;> omega
    have h12 : x1 ≠ x2 := fun h => hne_c 0 1 (by omega) (by omega) (by omega) (by
      calc (c + 0) % K = c := by rw [Nat.add_zero, Nat.mod_eq_of_lt hc_lt]
        _ = D 0 x1 % K := hx1.symm
        _ = D 0 x2 % K := by rw [h]
        _ = (c + 1) % K := hx2)
    have h13 : x1 ≠ x3 := fun h => hne_c 0 2 (by omega) (by omega) (by omega) (by
      calc (c + 0) % K = c := by rw [Nat.add_zero, Nat.mod_eq_of_lt hc_lt]
        _ = D 0 x1 % K := hx1.symm
        _ = D 0 x3 % K := by rw [h]
        _ = (c + 2) % K := hx3)
    have h14 : x1 ≠ x4 := fun h => hne_c 0 3 (by omega) (by omega) (by omega) (by
      calc (c + 0) % K = c := by rw [Nat.add_zero, Nat.mod_eq_of_lt hc_lt]
        _ = D 0 x1 % K := hx1.symm
        _ = D 0 x4 % K := by rw [h]
        _ = (c + 3) % K := hx4)
    have h23 : x2 ≠ x3 := fun h => by
      have : (c + 1) % K = (c + 2) % K := by rw [← hx2, h, hx3]
      exact hne_c 1 2 (by omega) (by omega) (by omega) this
    have h24 : x2 ≠ x4 := fun h => by
      have : (c + 1) % K = (c + 3) % K := by rw [← hx2, h, hx4]
      exact hne_c 1 3 (by omega) (by omega) (by omega) this
    have h34 : x3 ≠ x4 := fun h => by
      have : (c + 2) % K = (c + 3) % K := by rw [← hx3, h, hx4]
      exact hne_c 2 3 (by omega) (by omega) (by omega) this
    obtain ⟨σ, hσ5, hσ0, hσ1, hσ2, hσ3, hσ4⟩ :=
      perm_fin6_fix05 (hQ05 x1 hx1Q) (hQ05 x2 hx2Q) (hQ05 x3 hx3Q) (hQ05 x4 hx4Q)
        h12 h13 h14 h23 h24 h34
    obtain ⟨hc1, _⟩ := perm_config6 hc σ hσ5
    let D1 : Fin 6 → Fin 6 → ℕ := fun i j => D (σ i) (σ j)
    change Config6 K D1 at hc1
    have hD1_m1 : D1 0 1 % K = c := by dsimp only [D1]; rw [hσ0, hσ1]; exact hx1
    have hD1_m2 : D1 0 2 % K = (c + 1) % K := by dsimp only [D1]; rw [hσ0, hσ2]; exact hx2
    have hD1_m3 : D1 0 3 % K = (c + 2) % K := by dsimp only [D1]; rw [hσ0, hσ3]; exact hx3
    have hD1_m4 : D1 0 4 % K = (c + 3) % K := by dsimp only [D1]; rw [hσ0, hσ4]; exact hx4
    have hD1_12 : D1 0 2 = (D1 0 1 + 1) % (2 * K) :=
      adj_slope_same_sign h5 hc1 (by decide) (by decide) (by decide) (by rw [hD1_m1, hD1_m2])
    have hD1_23 : D1 0 3 = (D1 0 2 + 1) % (2 * K) :=
      adj_slope_same_sign h5 hc1 (by decide) (by decide) (by decide) (by
        rw [hD1_m2, hD1_m3, show c + 2 = c + 1 + 1 by omega]; simp [Nat.add_mod])
    have hD1_34 : D1 0 4 = (D1 0 3 + 1) % (2 * K) :=
      adj_slope_same_sign h5 hc1 (by decide) (by decide) (by decide) (by
        rw [hD1_m3, hD1_m4, show c + 3 = c + 2 + 1 by omega]; simp [Nat.add_mod])
    obtain ⟨hc2, _⟩ := rot_config6 (by omega) hc1 (D1 0 1) (hc1.bd 0 1 (by decide))
    let D2 : Fin 6 → Fin 6 → ℕ := fun i j => (D1 i j + 2 * K - D1 0 1) % (2 * K)
    change Config6 K D2 at hc2
    have hstep_rot : ∀ x, x < 2 * K →
        ((x + 1) % (2 * K) + 2 * K - D1 0 1) % (2 * K) =
        ((x + 2 * K - D1 0 1) % (2 * K) + 1) % (2 * K) := by
      intro x hx
      have h01 := hc1.bd 0 1 (by decide)
      rw [rem_cases (by omega : x + 1 < 2 * (2 * K)),
          residue (by split_ifs <;> omega) h01,
          residue hx h01,
          rem_cases (by split_ifs <;> omega)]
      split_ifs <;> omega
    have hD2_01 : D2 0 1 = 0 := by
      dsimp only [D2]; rw [residue (hc1.bd 0 1 (by decide)) (hc1.bd 0 1 (by decide)), if_pos le_rfl, Nat.sub_self]
    have hD2_02 : D2 0 2 = 1 := by
      dsimp only [D2]; rw [hD1_12, hstep_rot _ (hc1.bd 0 1 (by decide))]
      change (D2 0 1 + 1) % (2 * K) = 1
      rw [hD2_01, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hD2_03 : D2 0 3 = 2 := by
      dsimp only [D2]; rw [hD1_23, hstep_rot _ (hc1.bd 0 2 (by decide))]
      change (D2 0 2 + 1) % (2 * K) = 2
      rw [hD2_02, Nat.mod_eq_of_lt (by omega)]
    have hD2_04 : D2 0 4 = 3 := by
      dsimp only [D2]; rw [hD1_34, hstep_rot _ (hc1.bd 0 3 (by decide))]
      change (D2 0 3 + 1) % (2 * K) = 3
      rw [hD2_03, Nat.mod_eq_of_lt (by omega)]
    have hdist2 : ∀ a b c : Fin 6, a.val < 5 → b.val < 5 → c.val < 5 →
        a ≠ b → a ≠ c → b ≠ c → D2 a b % K ≠ D2 a c % K := by
      intro a b c ha hb hcv hab hac hbc hmod
      have heq := same_slope_imp_same_dir (by omega) hc2 hab hac hbc hmod
      dsimp only [D2] at heq
      have h01 := hc1.bd 0 1 (by decide)
      have hab_lt := hc1.bd a b hab
      have hac_lt := hc1.bd a c hac
      rw [residue hab_lt h01, residue hac_lt h01] at heq
      have hD1eq : D1 a b = D1 a c := by split_ifs at heq <;> omega
      have hσ_lt : ∀ i : Fin 6, i.val < 5 → (σ i).val < 5 := by
        intro i hi
        have hne5 : σ i ≠ 5 := fun h => by
          have : i = 5 := σ.injective (h.trans hσ5.symm)
          have hv5 : i.val = 5 := congrArg Fin.val this
          omega
        have hlt := (σ i).isLt
        have hv : (σ i).val ≠ 5 := fun hv => hne5 (Fin.ext hv)
        omega
      exact hcone (σ a) (σ b) (σ c) (hσ_lt a ha) (hσ_lt b hb) (hσ_lt c hcv)
        (fun h => hab (σ.injective h)) (fun h => hac (σ.injective h))
        (fun h => hbc (σ.injective h)) hD1eq
    exact checkCase2_sound h5 hc2 hD2_01 hD2_02 hD2_03 hD2_04 hdist2 (checkCase2_true h5 h17)

private lemma no_six_config : ∀ K : ℕ, 5 ≤ K → ∀ D : Fin 6 → Fin 6 → ℕ, Config6 K D → False := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro hK5 D hc
    by_cases hK6 : 6 ≤ K
    · by_cases hng : no2gap K D
      · have h17 := no2gap_imp_K_le_17 hK6 hc hng
        exact no_six_small hK5 h17 hc (fun _ => hng)
      · unfold no2gap at hng
        push Not at hng
        obtain ⟨c, hc_lt, hgap⟩ := hng
        obtain ⟨D', hc'⟩ := shrink_2gap hK6 hc c hc_lt hgap
        exact ih (K - 1) (by omega) (by omega) D' hc'
    · exact no_six_small hK5 (by omega) hc (fun h => by omega)

end SendovH1

theorem OMA.solution :
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1_H3_R1.H1
  intro n N K hk hn d P hcard bd opp tri _prime _gap r hle3
  let Hi := P.filter (fun v => r v = n - 3)
  let Lo := P.filter (fun v => r v ≤ n - 4)
  have hHi_le : Hi.card ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ Hi.card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge5
    have hAP : A ⊆ P := Finset.Subset.trans hAsub (Finset.filter_subset _ _)
    have hPA_card : (P \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hAP, hcard, hAcard]
    obtain ⟨v5, hv5_eq⟩ := Finset.card_eq_one.mp hPA_card
    have hv5_mem : v5 ∈ P \ A := hv5_eq ▸ Finset.mem_singleton_self v5
    have hv5P : v5 ∈ P := (Finset.mem_sdiff.mp hv5_mem).1
    have hv5A : v5 ∉ A := (Finset.mem_sdiff.mp hv5_mem).2
    have hAequiv := (Fintype.equivFinOfCardEq (by simpa using hAcard : Fintype.card A = 5)).symm
    let e : Fin 6 → Fin N := fun i =>
      if h : i.val < 5 then (hAequiv ⟨i.val, h⟩).1 else v5
    have he_mem : ∀ i : Fin 6, e i ∈ P := by
      intro i; dsimp only [e]
      split_ifs with h
      · exact hAP (hAequiv ⟨i.val, h⟩).2
      · exact hv5P
    have he_inj : Function.Injective e := by
      intro i j hij
      dsimp only [e] at hij
      by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
      · rw [dif_pos hi, dif_pos hj] at hij
        have hsubeq : hAequiv ⟨i.val, hi⟩ = hAequiv ⟨j.val, hj⟩ := Subtype.ext hij
        have := hAequiv.injective hsubeq
        exact Fin.ext (Fin.mk.inj this)
      · rw [dif_pos hi, dif_neg hj] at hij
        exact (hv5A (hij ▸ (hAequiv ⟨i.val, hi⟩).2)).elim
      · rw [dif_neg hi, dif_pos hj] at hij
        exact (hv5A (hij.symm ▸ (hAequiv ⟨j.val, hj⟩).2)).elim
      · exact Fin.ext (by omega)
    let D : Fin 6 → Fin 6 → ℕ := fun i j => d (e i) (e j)
    have hc6 : SendovH1.Config6 K D := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j _; exact bd (e i) (he_mem i) (e j) (he_mem j)
      · intro i j hij; exact opp (e i) (he_mem i) (e j) (he_mem j) (fun h => hij (he_inj h))
      · intro i j l hij hjl hil
        exact tri (e i) (he_mem i) (e j) (he_mem j) (e l) (he_mem l)
          (fun h => hij (he_inj h)) (fun h => hjl (he_inj h)) (fun h => hil (he_inj h))
      · intro i hi5
        have hmemA : e i ∈ A := by dsimp only [e]; rw [dif_pos hi5]; exact (hAequiv ⟨i.val, hi5⟩).2
        have hmemHi : e i ∈ Hi := hAsub hmemA
        have hreq : r (e i) = n - 3 := (Finset.mem_filter.mp hmemHi).2
        have huP := SendovH1.uSize_le_five_of_rank_ge hk (by omega) d P (e i) (he_mem i)
          (by change n - 3 ≤ r (e i); omega)
        have hsubS : SendovH1.slopes6 K D i ⊆ (P.erase (e i)).image (fun w => d (e i) w % K) := by
          intro s hs
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact Finset.mem_image.mpr ⟨e j, Finset.mem_erase.mpr
            ⟨fun h => hji (he_inj h), he_mem j⟩, rfl⟩
        exact le_trans (Finset.card_le_card (SendovH1.U_mono hsubS)) huP
    exact SendovH1.no_six_config K (by omega) D hc6
  have hpart : P = Hi ∪ Lo := by
    ext v
    simp only [Hi, Lo, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hle := hle3 v hv
      by_cases heq : r v = n - 3
      · exact Or.inl ⟨hv, heq⟩
      · exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint Hi Lo := by
    apply Finset.disjoint_left.mpr
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    omega
  have hsum_card : Hi.card + Lo.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hcard]
  have hsum_Hi : ∑ v ∈ Hi, 2 ^ r v = Hi.card * 2 ^ (n - 3) := by
    calc ∑ v ∈ Hi, 2 ^ r v
        = ∑ _v ∈ Hi, 2 ^ (n - 3) := Finset.sum_congr rfl (fun v hv => by
            rw [(Finset.mem_filter.mp hv).2])
      _ = Hi.card * 2 ^ (n - 3) := by simp
  have hsum_Lo : ∑ v ∈ Lo, 2 ^ r v ≤ Lo.card * 2 ^ (n - 4) := by
    calc ∑ v ∈ Lo, 2 ^ r v
        ≤ ∑ _v ∈ Lo, 2 ^ (n - 4) := Finset.sum_le_sum (fun v hv =>
            Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hv).2)
      _ = Lo.card * 2 ^ (n - 4) := by simp
  have hpow3 : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]; ring
  have hpow1 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have hsplit : ∑ v ∈ P, 2 ^ r v = (∑ v ∈ Hi, 2 ^ r v) + ∑ v ∈ Lo, 2 ^ r v := by
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have h1 : Hi.card * 2 ^ (n - 3) + Lo.card * 2 ^ (n - 4) ≤ 5 * 2 ^ (n - 3) := by
    rw [hpow3]
    have hcoeff : Hi.card * 2 + Lo.card ≤ 10 := by omega
    calc Hi.card * (2 * 2 ^ (n - 4)) + Lo.card * 2 ^ (n - 4)
        = (Hi.card * 2 + Lo.card) * 2 ^ (n - 4) := by ring
      _ ≤ 10 * 2 ^ (n - 4) := Nat.mul_le_mul_right _ hcoeff
      _ = 5 * (2 * 2 ^ (n - 4)) := by ring
  omega
