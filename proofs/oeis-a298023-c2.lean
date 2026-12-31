import OMAStatements.S_oeis_a298023_c2
import Mathlib

open OMA.S_oeis_a298023_c2
open OMA.S_oeis_a298023_c2.Face
open Finset

namespace OeisA298023C2Proof

/-- Exact graph distance from `up 0 0` in the dual elongated triangular tiling. -/
private def distZ : Face → ℤ
  | square j i =>
    if j = 0 then (if 0 ≤ i then i else -i) + 1
    else if 0 < j then
      if 0 ≤ i then 3 * j + i - 1
      else if -j ≤ i then 3 * j - 1
      else 2 * j - i - 1
    else
      if i ≤ 0 then -3 * j - i + 1
      else if i ≤ -j then -3 * j + 1
      else -2 * j + i + 1
  | up j i =>
    if j = 0 then
      if i = 0 then 0
      else if i = 1 ∨ i = -1 then 2
      else (if 0 ≤ i then i else -i) + 2
    else if 0 < j then
      if 0 ≤ i then 3 * j + i
      else if -j ≤ i then 3 * j
      else 2 * j - i
    else
      if i ≤ 0 then -3 * j - i
      else if i ≤ -j then -3 * j
      else -2 * j + i
  | down j i =>
    if j = 0 then
      if i = 0 ∨ i = -1 then 1
      else if i = 1 ∨ i = -2 then 3
      else if 2 ≤ i then i + 3
      else -i + 2
    else if 0 < j then
      if 0 ≤ i then 3 * j + i + 1
      else if -j - 1 ≤ i then 3 * j + 1
      else 2 * j - i
    else
      if i ≤ 0 then -3 * j - 1 - i
      else if i ≤ -j - 1 then -3 * j - 1
      else -2 * j + i

private lemma distZ_nonneg (f : Face) : 0 ≤ distZ f := by
  cases f <;> dsimp [distZ] <;> split_ifs <;> omega

private lemma distZ_zero_iff (f : Face) : distZ f = 0 ↔ f = up 0 0 := by
  cases f <;> dsimp [distZ] <;> split_ifs <;> simp_all <;> omega

private lemma distZ_step (f g : Face) (hg : g ∈ neighbors f) : distZ g ≤ distZ f + 1 := by
  cases f with
  | square j i =>
    simp only [neighbors, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> dsimp [distZ] <;> split_ifs <;> omega
  | up j i =>
    simp only [neighbors, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> dsimp [distZ] <;> split_ifs <;> omega
  | down j i =>
    simp only [neighbors, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> dsimp [distZ] <;> split_ifs <;> omega

private lemma distZ_pred (f : Face) (hf : f ≠ up 0 0) :
    ∃ g ∈ neighbors f, distZ g = distZ f - 1 := by
  cases f with
  | square j i =>
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨up 0 0, by simp [neighbors], by decide⟩
      · by_cases hip : 0 < i
        · exact ⟨square 0 (i - 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
        · exact ⟨square 0 (i + 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
    · by_cases hjp : 0 < j
      · by_cases hip : 0 < i
        · exact ⟨square j (i - 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
        · by_cases him : -j ≤ i
          · exact ⟨down (j - 1) i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
          · exact ⟨square j (i + 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
      · by_cases hin : i < 0
        · exact ⟨square j (i + 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
        · by_cases him : i ≤ -j
          · exact ⟨up j i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
          · exact ⟨square j (i - 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
  | up j i =>
    by_cases hj0 : j = 0
    · subst hj0
      have hi0 : i ≠ 0 := fun h => hf (by rw [h])
      by_cases h1 : i = 1
      · subst h1; exact ⟨down 0 0, by simp [neighbors], by decide⟩
      · by_cases hm1 : i = -1
        · subst hm1; exact ⟨down 0 (-1), by simp [neighbors], by decide⟩
        · exact ⟨square 0 i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
    · by_cases hjp : 0 < j
      · exact ⟨square j i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
      · by_cases hin : i ≤ 0
        · exact ⟨down j i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
        · exact ⟨down j (i - 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
  | down j i =>
    by_cases hj0 : j = 0
    · subst hj0
      by_cases h0 : i = 0 ∨ i = -1
      · exact ⟨up 0 0, by rcases h0 with rfl | rfl <;> simp [neighbors],
          by rcases h0 with rfl | rfl <;> dsimp [distZ]⟩
      · by_cases h1 : i = 1
        · subst h1; exact ⟨up 0 1, by simp [neighbors], by decide⟩
        · by_cases hm2 : i = -2
          · subst hm2; exact ⟨up 0 (-1), by simp [neighbors], by decide⟩
          · exact ⟨square 1 i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
    · by_cases hjp : 0 < j
      · by_cases hip : 0 ≤ i
        · exact ⟨up j i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
        · exact ⟨up j (i + 1), by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩
      · exact ⟨square (j + 1) i, by simp [neighbors], by dsimp [distZ]; split_ifs <;> omega⟩

private lemma mem_ball_iff (n : ℕ) (f : Face) : f ∈ ball n ↔ distZ f ≤ (n : ℤ) := by
  induction n generalizing f with
  | zero =>
    simp only [ball, mem_singleton, Nat.cast_zero]
    constructor
    · rintro rfl; simp [distZ]
    · intro h; exact (distZ_zero_iff f).mp (le_antisymm h (distZ_nonneg f))
  | succ n ih =>
    simp only [ball, mem_union, mem_biUnion, ih]
    constructor
    · rintro (hf | ⟨g, hg, hfg⟩)
      · omega
      · have := distZ_step g f hfg; omega
    · intro hf
      by_cases hle : distZ f ≤ (n : ℤ)
      · exact Or.inl hle
      · have hne : f ≠ up 0 0 := fun h => by subst h; simp [distZ] at hle
        obtain ⟨g, hg, hdg⟩ := distZ_pred f hne
        have hsym : f ∈ neighbors g := by
          cases f <;> simp only [neighbors, mem_insert, mem_singleton] at hg ⊢
          · rcases hg with rfl | rfl | rfl | rfl <;> simp
          · rcases hg with rfl | rfl | rfl <;> simp
          · rcases hg with rfl | rfl | rfl <;> simp
        exact Or.inr ⟨g, by omega, hsym⟩

/-- Exact cardinality of the sphere `{f | distZ f = k}` for every `k ≥ 6`. -/
private noncomputable def sqSph (k : ℤ) : Finset Face :=
  let q := k / 3
  ({square 0 (k - 1), square 0 (1 - k)} : Finset Face) ∪
  (Icc 1 (k / 3)).biUnion (fun j => ({square j (k - 3 * j + 1), square j (2 * j - k - 1)} : Finset Face)) ∪
  (if k % 3 = 2 then (Icc (-(q + 1)) 0).image (square (q + 1)) else ∅) ∪
  (Icc 1 ((k - 2) / 3)).biUnion (fun m => ({square (-m) (3 * m + 1 - k), square (-m) (k - 2 * m - 1)} : Finset Face)) ∪
  (if k % 3 = 1 then (Icc 0 q).image (square (-q)) else ∅)

private noncomputable def upSph (k : ℤ) : Finset Face :=
  let q := k / 3
  ({up 0 (k - 2), up 0 (2 - k)} : Finset Face) ∪
  (Icc 1 ((k - 1) / 3)).biUnion (fun j => ({up j (k - 3 * j), up j (2 * j - k)} : Finset Face)) ∪
  (if k % 3 = 0 then (Icc (-q) 0).image (up q) else ∅) ∪
  (Icc 1 ((k - 1) / 3)).biUnion (fun m => ({up (-m) (3 * m - k), up (-m) (k - 2 * m)} : Finset Face)) ∪
  (if k % 3 = 0 then (Icc 0 q).image (up (-q)) else ∅)

private noncomputable def dnSph (k : ℤ) : Finset Face :=
  let q := k / 3
  ({down 0 (k - 3), down 0 (2 - k)} : Finset Face) ∪
  (Icc 1 ((k - 2) / 3)).biUnion (fun j => ({down j (k - 3 * j - 1), down j (2 * j - k)} : Finset Face)) ∪
  (if k % 3 = 1 then (Icc (-(q + 1)) 0).image (down q) else ∅) ∪
  (Icc 1 (k / 3)).biUnion (fun m => ({down (-m) (3 * m - 1 - k), down (-m) (k - 2 * m)} : Finset Face)) ∪
  (if k % 3 = 2 then (Icc 0 q).image (down (-(q + 1))) else ∅)

private noncomputable def sph (k : ℤ) : Finset Face := sqSph k ∪ upSph k ∪ dnSph k

private lemma mem_sqSph_iff {k : ℤ} (hk : 6 ≤ k) (f : Face) :
    f ∈ sqSph k ↔ (∃ j i, f = square j i) ∧ distZ f = k := by
  constructor
  · intro hf
    unfold sqSph at hf
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hf
    rcases hf with ((((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl | rfl⟩) | h3) | ⟨m, ⟨hm1, hm2⟩, rfl | rfl⟩) | h5
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h3 with hr
      · simp only [mem_image, mem_Icc] at h3
        rcases h3 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h3
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h5 with hr
      · simp only [mem_image, mem_Icc] at h5
        rcases h5 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h5
  · rintro ⟨⟨j, i, rfl⟩, hd⟩
    unfold sqSph
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton]
    dsimp [distZ] at hd
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte] at hd
      have : i = k - 1 ∨ i = 1 - k := by omega
      rcases this with rfl | rfl <;> simp
    · by_cases hjp : 0 < j
      · simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · left; left; right
            have hr : k % 3 = 2 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1; omega⟩
          · left; left; left; right
            exact ⟨j, by omega, Or.inl (by congr 1; omega)⟩
        · left; left; right
          have hr : k % 3 = 2 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1; omega⟩
        · left; left; left; right
          exact ⟨j, by omega, Or.inr (by congr 1; omega)⟩
      · have hjn : j < 0 := by omega
        simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · right
            have hr : k % 3 = 1 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1 <;> omega⟩
          · left; right
            exact ⟨-j, by omega, Or.inl (by congr 1 <;> omega)⟩
        · right
          have hr : k % 3 = 1 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1 <;> omega⟩
        · left; right
          exact ⟨-j, by omega, Or.inr (by congr 1 <;> omega)⟩

private lemma mem_upSph_iff {k : ℤ} (hk : 6 ≤ k) (f : Face) :
    f ∈ upSph k ↔ (∃ j i, f = up j i) ∧ distZ f = k := by
  constructor
  · intro hf
    unfold upSph at hf
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hf
    rcases hf with ((((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl | rfl⟩) | h3) | ⟨m, ⟨hm1, hm2⟩, rfl | rfl⟩) | h5
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h3 with hr
      · simp only [mem_image, mem_Icc] at h3
        rcases h3 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h3
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h5 with hr
      · simp only [mem_image, mem_Icc] at h5
        rcases h5 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h5
  · rintro ⟨⟨j, i, rfl⟩, hd⟩
    unfold upSph
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton]
    dsimp [distZ] at hd
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte] at hd
      split_ifs at hd <;> try omega
      · have : i = k - 2 ∨ i = 2 - k := by omega
        rcases this with rfl | rfl <;> simp
      · have : i = k - 2 ∨ i = 2 - k := by omega
        rcases this with rfl | rfl <;> simp
    · by_cases hjp : 0 < j
      · simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · left; left; right
            have hr : k % 3 = 0 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1; omega⟩
          · left; left; left; right
            exact ⟨j, by omega, Or.inl (by congr 1; omega)⟩
        · left; left; right
          have hr : k % 3 = 0 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1; omega⟩
        · left; left; left; right
          exact ⟨j, by omega, Or.inr (by congr 1; omega)⟩
      · simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · right
            have hr : k % 3 = 0 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1 <;> omega⟩
          · left; right
            exact ⟨-j, by omega, Or.inl (by congr 1 <;> omega)⟩
        · right
          have hr : k % 3 = 0 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1 <;> omega⟩
        · left; right
          exact ⟨-j, by omega, Or.inr (by congr 1 <;> omega)⟩

private lemma mem_dnSph_iff {k : ℤ} (hk : 6 ≤ k) (f : Face) :
    f ∈ dnSph k ↔ (∃ j i, f = down j i) ∧ distZ f = k := by
  constructor
  · intro hf
    unfold dnSph at hf
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hf
    rcases hf with ((((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl | rfl⟩) | h3) | ⟨m, ⟨hm1, hm2⟩, rfl | rfl⟩) | h5
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h3 with hr
      · simp only [mem_image, mem_Icc] at h3
        rcases h3 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h3
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
    · split_ifs at h5 with hr
      · simp only [mem_image, mem_Icc] at h5
        rcases h5 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨⟨_, _, rfl⟩, by dsimp [distZ]; split_ifs <;> omega⟩
      · simp at h5
  · rintro ⟨⟨j, i, rfl⟩, hd⟩
    unfold dnSph
    simp only [mem_union, mem_biUnion, mem_Icc, mem_insert, mem_singleton]
    dsimp [distZ] at hd
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte] at hd
      split_ifs at hd <;> try omega
      · left; left; left; left; left; congr 1; omega
      · left; left; left; left; right; congr 1; omega
    · by_cases hjp : 0 < j
      · simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · left; left; right
            have hr : k % 3 = 1 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1; omega⟩
          · left; left; left; right
            exact ⟨j, by omega, Or.inl (by congr 1; omega)⟩
        · left; left; right
          have hr : k % 3 = 1 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1; omega⟩
        · left; left; left; right
          exact ⟨j, by omega, Or.inr (by congr 1; omega)⟩
      · simp only [hj0, hjp, ↓reduceIte] at hd
        split_ifs at hd
        · by_cases hi0 : i = 0
          · right
            have hr : k % 3 = 2 := by omega
            simp only [hr, ↓reduceIte, mem_image, mem_Icc]
            exact ⟨i, by omega, by congr 1 <;> omega⟩
          · left; right
            exact ⟨-j, by omega, Or.inl (by congr 1 <;> omega)⟩
        · right
          have hr : k % 3 = 2 := by omega
          simp only [hr, ↓reduceIte, mem_image, mem_Icc]
          exact ⟨i, by omega, by congr 1 <;> omega⟩
        · left; right
          exact ⟨-j, by omega, Or.inr (by congr 1 <;> omega)⟩

private lemma card_Icc_int_eq {a b : ℤ} : (Icc a b).card = (b + 1 - a).toNat := by
  exact Int.card_Icc a b

private lemma sqSph_card {k : ℤ} (hk : 6 ≤ k) :
    ((sqSph k).card : ℤ) =
      2 + 2 * (k / 3) + (if k % 3 = 2 then k / 3 + 2 else 0) +
      2 * ((k - 2) / 3) + (if k % 3 = 1 then k / 3 + 1 else 0) := by
  let s1 : Finset Face := {square 0 (k - 1), square 0 (1 - k)}
  let s2 : Finset Face := (Icc 1 (k / 3)).biUnion (fun j => {square j (k - 3 * j + 1), square j (2 * j - k - 1)})
  let s3 : Finset Face := if k % 3 = 2 then (Icc (-(k / 3 + 1)) 0).image (square (k / 3 + 1)) else ∅
  let s4 : Finset Face := (Icc 1 ((k - 2) / 3)).biUnion (fun m => {square (-m) (3 * m + 1 - k), square (-m) (k - 2 * m - 1)})
  let s5 : Finset Face := if k % 3 = 1 then (Icc 0 (k / 3)).image (square (-(k / 3))) else ∅
  have hc1 : (s1.card : ℤ) = 2 := by
    have hne : square 0 (k - 1) ≠ square 0 (1 - k) := by intro h; injection h with h1 h2; try omega
    simp [s1, hne]
  have hc2 : (s2.card : ℤ) = 2 * (k / 3) := by
    rw [card_biUnion]
    · have : ∑ j ∈ Icc 1 (k / 3), ({square j (k - 3 * j + 1), square j (2 * j - k - 1)} : Finset Face).card =
          ∑ _j ∈ Icc 1 (k / 3), 2 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_Icc] at hj
        have hne : square j (k - 3 * j + 1) ≠ square j (2 * j - k - 1) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]
      push_cast; try omega
    · intro x hx y hy hxy
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [mem_insert, mem_singleton] at hf1 hf2
      rcases hf1 with rfl | rfl <;> rcases hf2 with h | h <;> (injection h with hj _; first | exact hxy hj | exact hxy hj.symm)
  have hc3 : (s3.card : ℤ) = if k % 3 = 2 then k / 3 + 2 else 0 := by
    dsimp [s3]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have hc4 : (s4.card : ℤ) = 2 * ((k - 2) / 3) := by
    rw [card_biUnion]
    · have : ∑ m ∈ Icc 1 ((k - 2) / 3), ({square (-m) (3 * m + 1 - k), square (-m) (k - 2 * m - 1)} : Finset Face).card =
          ∑ _m ∈ Icc 1 ((k - 2) / 3), 2 := by
        refine sum_congr rfl fun m hm => ?_
        simp only [mem_Icc] at hm
        have hne : square (-m) (3 * m + 1 - k) ≠ square (-m) (k - 2 * m - 1) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]
      push_cast; try omega
    · intro x hx y hy hxy
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [mem_insert, mem_singleton] at hf1 hf2
      rcases hf1 with rfl | rfl <;> rcases hf2 with h | h <;> (injection h with hj _; omega)
  have hc5 : (s5.card : ℤ) = if k % 3 = 1 then k / 3 + 1 else 0 := by
    dsimp [s5]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have getJ : ∀ f, f ∈ s1 → ∀ j i, f = square j i → j = 0 := by
    intro f hf j i h; simp only [s1, mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl <;> (injection h with hj _; exact hj.symm)
  have getJ2 : ∀ f, f ∈ s2 → ∀ j i, f = square j i → 1 ≤ j ∧ j ≤ k / 3 := by
    intro f hf j i h; simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hf
    rcases hf with ⟨x, hx, rfl | rfl⟩ <;> (injection h with hj _; rw [← hj]; exact hx)
  have getJ3 : ∀ f, f ∈ s3 → ∀ j i, f = square j i → j = k / 3 + 1 := by
    intro f hf j i h; dsimp [s3] at hf; split_ifs at hf
    · simp only [mem_image] at hf; rcases hf with ⟨_, _, rfl⟩; injection h with hj _; exact hj.symm
    · simp at hf
  have getJ4 : ∀ f, f ∈ s4 → ∀ j i, f = square j i → -((k - 2) / 3) ≤ j ∧ j ≤ -1 := by
    intro f hf j i h; simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hf
    rcases hf with ⟨x, hx, rfl | rfl⟩ <;> (injection h with hj _; omega)
  have getJ5 : ∀ f, f ∈ s5 → ∀ j i, f = square j i → j = -(k / 3) ∧ k % 3 = 1 := by
    intro f hf j i h; dsimp [s5] at hf; split_ifs at hf with hr
    · simp only [mem_image] at hf; rcases hf with ⟨_, _, rfl⟩; injection h with hj _; exact ⟨hj.symm, hr⟩
    · simp at hf
  have heq : sqSph k = s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 := rfl
  rw [heq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · push_cast; try omega
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [s1, mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl <;> (have := getJ2 _ h2 _ _ rfl; omega)
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [mem_union] at h1; have hj3 := getJ3 f h2
    rcases h1 with h1 | h1
    · simp only [s1, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl <;> (have := hj3 _ _ rfl; omega)
    · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
      rcases h1 with ⟨x, hx, rfl | rfl⟩ <;> (have := hj3 _ _ rfl; omega)
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [mem_union] at h1; have hj4 := getJ4 f h2
    rcases h1 with (h1 | h1) | h1
    · simp only [s1, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl <;> (have := hj4 _ _ rfl; omega)
    · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
      rcases h1 with ⟨x, hx, rfl | rfl⟩ <;> (have := hj4 _ _ rfl; omega)
    · dsimp [s3] at h1; split_ifs at h1
      · simp only [mem_image] at h1; rcases h1 with ⟨_, _, rfl⟩; have := hj4 _ _ rfl; omega
      · simp at h1
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [mem_union] at h1; have hj5 := getJ5 f h2
    rcases h1 with ((h1 | h1) | h1) | h1
    · simp only [s1, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl <;> (have := hj5 _ _ rfl; omega)
    · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
      rcases h1 with ⟨x, hx, rfl | rfl⟩ <;> (have := hj5 _ _ rfl; omega)
    · dsimp [s3] at h1; split_ifs at h1
      · simp only [mem_image] at h1; rcases h1 with ⟨_, _, rfl⟩; have := hj5 _ _ rfl; omega
      · simp at h1
    · simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
      rcases h1 with ⟨x, hx, rfl | rfl⟩ <;> (have := hj5 _ _ rfl; omega)

private lemma upSph_card {k : ℤ} (hk : 6 ≤ k) :
    ((upSph k).card : ℤ) =
      2 + 4 * ((k - 1) / 3) + (if k % 3 = 0 then 2 * (k / 3) + 2 else 0) := by
  let s1 : Finset Face := {up 0 (k - 2), up 0 (2 - k)}
  let s2 : Finset Face := (Icc 1 ((k - 1) / 3)).biUnion (fun j => {up j (k - 3 * j), up j (2 * j - k)})
  let s3 : Finset Face := if k % 3 = 0 then (Icc (-(k / 3)) 0).image (up (k / 3)) else ∅
  let s4 : Finset Face := (Icc 1 ((k - 1) / 3)).biUnion (fun m => {up (-m) (3 * m - k), up (-m) (k - 2 * m)})
  let s5 : Finset Face := if k % 3 = 0 then (Icc 0 (k / 3)).image (up (-(k / 3))) else ∅
  have hc1 : (s1.card : ℤ) = 2 := by
    have hne : up 0 (k - 2) ≠ up 0 (2 - k) := by intro h; injection h with h1 h2; try omega
    simp [s1, hne]
  have hc2 : (s2.card : ℤ) = 2 * ((k - 1) / 3) := by
    rw [card_biUnion]
    · have : ∑ j ∈ Icc 1 ((k - 1) / 3), ({up j (k - 3 * j), up j (2 * j - k)} : Finset Face).card =
          ∑ _j ∈ Icc 1 ((k - 1) / 3), 2 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_Icc] at hj
        have hne : up j (k - 3 * j) ≠ up j (2 * j - k) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]; push_cast; try omega
    · intro x hx y hy hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (injection h with hj _; first | exact hxy hj | exact hxy hj.symm)
  have hc3 : (s3.card : ℤ) = if k % 3 = 0 then k / 3 + 1 else 0 := by
    dsimp [s3]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have hc4 : (s4.card : ℤ) = 2 * ((k - 1) / 3) := by
    rw [card_biUnion]
    · have : ∑ m ∈ Icc 1 ((k - 1) / 3), ({up (-m) (3 * m - k), up (-m) (k - 2 * m)} : Finset Face).card =
          ∑ _m ∈ Icc 1 ((k - 1) / 3), 2 := by
        refine sum_congr rfl fun m hm => ?_
        simp only [mem_Icc] at hm
        have hne : up (-m) (3 * m - k) ≠ up (-m) (k - 2 * m) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]; push_cast; try omega
    · intro x hx y hy hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (injection h with hj _; omega)
  have hc5 : (s5.card : ℤ) = if k % 3 = 0 then k / 3 + 1 else 0 := by
    dsimp [s5]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have heq : upSph k = s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 := rfl
  rw [heq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · push_cast; split_ifs at hc3 hc5 ⊢ <;> omega
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [s1, mem_insert, mem_singleton] at h1
    simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h2
    rcases h1 with rfl | rfl <;> rcases h2 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
  · rw [Finset.disjoint_left]; intro f h1 h2
    dsimp [s3] at h2; split_ifs at h2 with hr
    · simp only [mem_image] at h2; rcases h2 with ⟨_, _, rfl⟩
      simp only [mem_union] at h1
      rcases h1 with h1 | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
    · simp at h2
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h2
    rcases h2 with ⟨m, hm, rfl | rfl⟩ <;> (
      simp only [mem_union] at h1
      rcases h1 with (h1 | h1) | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
      · dsimp [s3] at h1; split_ifs at h1 with hr
        · simp only [mem_image] at h1; rcases h1 with ⟨_, _, h⟩; injection h with hj _; omega
        · simp at h1)
  · rw [Finset.disjoint_left]; intro f h1 h2
    dsimp [s5] at h2; split_ifs at h2 with hr
    · simp only [mem_image] at h2; rcases h2 with ⟨_, _, rfl⟩
      simp only [mem_union] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
      · dsimp [s3] at h1; split_ifs at h1 <;> first | (simp only [mem_image] at h1; rcases h1 with ⟨_, _, h⟩; injection h with hj _; omega) | simp at h1
      · simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
    · simp at h2

private lemma dnSph_card {k : ℤ} (hk : 6 ≤ k) :
    ((dnSph k).card : ℤ) =
      2 + 2 * ((k - 2) / 3) + (if k % 3 = 1 then k / 3 + 2 else 0) +
      2 * (k / 3) + (if k % 3 = 2 then k / 3 + 1 else 0) := by
  let s1 : Finset Face := {down 0 (k - 3), down 0 (2 - k)}
  let s2 : Finset Face := (Icc 1 ((k - 2) / 3)).biUnion (fun j => {down j (k - 3 * j - 1), down j (2 * j - k)})
  let s3 : Finset Face := if k % 3 = 1 then (Icc (-(k / 3 + 1)) 0).image (down (k / 3)) else ∅
  let s4 : Finset Face := (Icc 1 (k / 3)).biUnion (fun m => {down (-m) (3 * m - 1 - k), down (-m) (k - 2 * m)})
  let s5 : Finset Face := if k % 3 = 2 then (Icc 0 (k / 3)).image (down (-(k / 3 + 1))) else ∅
  have hc1 : (s1.card : ℤ) = 2 := by
    have hne : down 0 (k - 3) ≠ down 0 (2 - k) := by intro h; injection h with h1 h2; try omega
    simp [s1, hne]
  have hc2 : (s2.card : ℤ) = 2 * ((k - 2) / 3) := by
    rw [card_biUnion]
    · have : ∑ j ∈ Icc 1 ((k - 2) / 3), ({down j (k - 3 * j - 1), down j (2 * j - k)} : Finset Face).card =
          ∑ _j ∈ Icc 1 ((k - 2) / 3), 2 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_Icc] at hj
        have hne : down j (k - 3 * j - 1) ≠ down j (2 * j - k) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]; push_cast; try omega
    · intro x hx y hy hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (injection h with hj _; first | exact hxy hj | exact hxy hj.symm)
  have hc3 : (s3.card : ℤ) = if k % 3 = 1 then k / 3 + 2 else 0 := by
    dsimp [s3]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have hc4 : (s4.card : ℤ) = 2 * (k / 3) := by
    rw [card_biUnion]
    · have : ∑ m ∈ Icc 1 (k / 3), ({down (-m) (3 * m - 1 - k), down (-m) (k - 2 * m)} : Finset Face).card =
          ∑ _m ∈ Icc 1 (k / 3), 2 := by
        refine sum_congr rfl fun m hm => ?_
        simp only [mem_Icc] at hm
        have hne : down (-m) (3 * m - 1 - k) ≠ down (-m) (k - 2 * m) := by intro h; injection h with h1 h2; try omega
        simp [hne]
      rw [this, sum_const, smul_eq_mul, Int.card_Icc]; push_cast; try omega
    · intro x hx y hy hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (injection h with hj _; omega)
  have hc5 : (s5.card : ℤ) = if k % 3 = 2 then k / 3 + 1 else 0 := by
    dsimp [s5]; split_ifs with hr
    · rw [card_image_of_injective _ (fun _ _ h => by injection h), Int.card_Icc]; push_cast; try omega
    · simp
  have heq : dnSph k = s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 := rfl
  rw [heq, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · push_cast; try omega
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [s1, mem_insert, mem_singleton] at h1
    simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h2
    rcases h1 with rfl | rfl <;> rcases h2 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
  · rw [Finset.disjoint_left]; intro f h1 h2
    dsimp [s3] at h2; split_ifs at h2 with hr
    · simp only [mem_image] at h2; rcases h2 with ⟨_, _, rfl⟩
      simp only [mem_union] at h1
      rcases h1 with h1 | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
    · simp at h2
  · rw [Finset.disjoint_left]; intro f h1 h2
    simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h2
    rcases h2 with ⟨m, hm, rfl | rfl⟩ <;> (
      simp only [mem_union] at h1
      rcases h1 with (h1 | h1) | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
      · dsimp [s3] at h1; split_ifs at h1 with hr
        · simp only [mem_image] at h1; rcases h1 with ⟨_, _, h⟩; injection h with hj _; omega
        · simp at h1)
  · rw [Finset.disjoint_left]; intro f h1 h2
    dsimp [s5] at h2; split_ifs at h2 with hr
    · simp only [mem_image] at h2; rcases h2 with ⟨_, _, rfl⟩
      simp only [mem_union] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · simp only [s1, mem_insert, mem_singleton] at h1; rcases h1 with h | h <;> (injection h with hj _; omega)
      · simp only [s2, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
      · dsimp [s3] at h1; split_ifs at h1 <;> first | (simp only [mem_image] at h1; rcases h1 with ⟨_, _, h⟩; injection h with hj _; omega) | simp at h1
      · simp only [s4, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at h1
        rcases h1 with ⟨x, hx, h | h⟩ <;> (injection h with hj _; omega)
    · simp at h2

private lemma a_step_ge5 (n : ℕ) (hn : 5 ≤ n) :
    a (n + 1) = a n +
      (let k : ℤ := n + 1
       let q : ℤ := k / 3
       if k % 3 = 0 then 14 * q
       else if k % 3 = 1 then 14 * q + 5
       else 14 * q + 9) := by
  have hk : (6 : ℤ) ≤ (n : ℤ) + 1 := by omega
  have hdisj : Disjoint (ball n) (sph ((n : ℤ) + 1)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [mem_ball_iff] at hf1
    simp only [sph, mem_union, mem_sqSph_iff hk, mem_upSph_iff hk, mem_dnSph_iff hk] at hf2
    rcases hf2 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
  have hunion : ball (n + 1) = ball n ∪ sph ((n : ℤ) + 1) := by
    ext f
    rw [mem_union, mem_ball_iff]
    simp only [mem_ball_iff, sph, mem_union, mem_sqSph_iff hk, mem_upSph_iff hk, mem_dnSph_iff hk]
    constructor
    · intro hf
      by_cases hle : distZ f ≤ (n : ℤ)
      · exact Or.inl hle
      · right; cases f <;> simp <;> omega
    · rintro (hf | (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
  have hsph_card : ((sph ((n : ℤ) + 1)).card : ℤ) =
      (let k : ℤ := n + 1; let q : ℤ := k / 3
       if k % 3 = 0 then 14 * q else if k % 3 = 1 then 14 * q + 5 else 14 * q + 9) := by
    have hd1 : Disjoint (sqSph ((n : ℤ) + 1)) (upSph ((n : ℤ) + 1)) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rw [mem_sqSph_iff hk] at h1; rw [mem_upSph_iff hk] at h2
      rcases h1.1 with ⟨_, _, rfl⟩; rcases h2.1 with ⟨_, _, h⟩; cases h
    have hd2 : Disjoint (sqSph ((n : ℤ) + 1) ∪ upSph ((n : ℤ) + 1)) (dnSph ((n : ℤ) + 1)) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rw [mem_dnSph_iff hk] at h2; rcases h2.1 with ⟨_, _, rfl⟩
      rw [mem_union, mem_sqSph_iff hk, mem_upSph_iff hk] at h1
      rcases h1 with ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩ <;> cases h
    unfold sph
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    push_cast
    rw [sqSph_card hk, upSph_card hk, dnSph_card hk]
    split_ifs <;> omega
  change ((ball (n + 1)).card : ℤ) = ((ball n).card : ℤ) + _
  rw [hunion, card_union_of_disjoint hdisj]
  push_cast
  rw [hsph_card]

private def aFormula (n : ℕ) : ℤ :=
  match n with
  | 0 => 1 | 1 => 4 | 2 => 11 | 3 => 23 | 4 => 40 | 5 => 63
  | _ =>
    let q : ℤ := (n : ℤ) / 3
    if (n : ℤ) % 3 = 0 then 21 * q ^ 2 + 7 * q - 7
    else if (n : ℤ) % 3 = 1 then 21 * q ^ 2 + 21 * q - 2
    else 21 * q ^ 2 + 35 * q + 7

private def smallJs : List ℤ := [-2, -1, 0, 1, 2]
private def smallIs : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
private def smallList : List Face :=
  smallJs.flatMap fun j => smallIs.flatMap fun i => [square j i, up j i, down j i]

private lemma mem_smallList (f : Face) (hf : distZ f ≤ 5) : f ∈ smallList := by
  cases f with
  | square j i =>
    have hb : -2 ≤ j ∧ j ≤ 2 ∧ -4 ≤ i ∧ i ≤ 4 := by dsimp [distZ] at hf; split_ifs at hf <;> omega
    simp only [smallList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, by simp [smallJs]; omega, i, by simp [smallIs]; omega, Or.inl rfl⟩
  | up j i =>
    have hb : -2 ≤ j ∧ j ≤ 2 ∧ -4 ≤ i ∧ i ≤ 4 := by dsimp [distZ] at hf; split_ifs at hf <;> omega
    simp only [smallList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, by simp [smallJs]; omega, i, by simp [smallIs]; omega, Or.inr (Or.inl rfl)⟩
  | down j i =>
    have hb : -2 ≤ j ∧ j ≤ 2 ∧ -4 ≤ i ∧ i ≤ 4 := by dsimp [distZ] at hf; split_ifs at hf <;> omega
    simp only [smallList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, by simp [smallJs]; omega, i, by simp [smallIs]; omega, Or.inr (Or.inr rfl)⟩

private lemma smallList_nodup : smallList.Nodup := by
  have hj : smallJs.Nodup := by decide
  have hi : smallIs.Nodup := by decide
  rw [smallList, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simp [List.nodup_cons]
    · exact hi.imp fun hne f hf1 hf2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf1 hf2
        rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h | h | h <;> (cases h <;> exact hne rfl)
  · exact hj.imp fun hne f hf1 hf2 => by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf1 hf2
      rcases hf1 with ⟨i1, _, rfl | rfl | rfl⟩ <;> rcases hf2 with ⟨i2, _, h | h | h⟩ <;> (cases h <;> exact hne rfl)

private lemma ball_card_eq_list_count (n : ℕ) (hn : n ≤ 5) :
    (ball n).card = smallList.countP (fun f => decide (distZ f ≤ (n : ℤ))) := by
  have h1 : ball n = (smallList.filter (fun f => decide (distZ f ≤ (n : ℤ)))).toFinset := by
    ext f
    rw [mem_ball_iff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hf => ⟨mem_smallList f (by omega), hf⟩, And.right⟩
  rw [h1, List.toFinset_card_of_nodup (smallList_nodup.filter _), List.countP_eq_length_filter]

private lemma a_eq_small :
    a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 11 ∧ a 3 = 23 ∧ a 4 = 40 ∧ a 5 = 63 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((ball 0).card : ℤ) = 1; rw [ball_card_eq_list_count 0 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (0 : ℕ))) = 1)
  · change ((ball 1).card : ℤ) = 4; rw [ball_card_eq_list_count 1 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (1 : ℕ))) = 4)
  · change ((ball 2).card : ℤ) = 11; rw [ball_card_eq_list_count 2 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (2 : ℕ))) = 11)
  · change ((ball 3).card : ℤ) = 23; rw [ball_card_eq_list_count 3 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (3 : ℕ))) = 23)
  · change ((ball 4).card : ℤ) = 40; rw [ball_card_eq_list_count 4 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (4 : ℕ))) = 40)
  · change ((ball 5).card : ℤ) = 63; rw [ball_card_eq_list_count 5 (by omega)]; exact_mod_cast (by decide : smallList.countP (fun f => decide (distZ f ≤ (5 : ℕ))) = 63)

private lemma aFormula_ge6 (m : ℕ) :
    aFormula (m + 6) =
      let q : ℤ := ((m + 6 : ℕ) : ℤ) / 3
      if ((m + 6 : ℕ) : ℤ) % 3 = 0 then 21 * q ^ 2 + 7 * q - 7
      else if ((m + 6 : ℕ) : ℤ) % 3 = 1 then 21 * q ^ 2 + 21 * q - 2
      else 21 * q ^ 2 + 35 * q + 7 := rfl

private lemma a_eq_formula (n : ℕ) : a n = aFormula n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_eq_small
  induction n with
  | zero => exact h0
  | succ n ih =>
    rcases n with _ | _ | _ | _ | _ | m
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    ·
      rw [a_step_ge5 (m + 5) (by omega), ih]
      rcases m with _ | k
      · norm_num [aFormula]
      · rw [show k + 1 + 5 + 1 = (k + 1) + 6 by omega, show k + 1 + 5 = k + 6 by omega,
            aFormula_ge6 k, aFormula_ge6 (k + 1)]
        have hstep : (((k + 1 + 6 : ℕ) : ℤ)) = ((k + 6 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hstep]
        have hmod : ((k + 6 : ℕ) : ℤ) % 3 = 0 ∨ ((k + 6 : ℕ) : ℤ) % 3 = 1 ∨ ((k + 6 : ℕ) : ℤ) % 3 = 2 := by omega
        rcases hmod with hr | hr | hr
        · have hq1 : (((k + 6 : ℕ) : ℤ) + 1) / 3 = ((k + 6 : ℕ) : ℤ) / 3 := by omega
          have hr1 : (((k + 6 : ℕ) : ℤ) + 1) % 3 = 1 := by omega
          simp only [hr, hr1, hq1, ↓reduceIte]; norm_num; ring
        · have hq1 : (((k + 6 : ℕ) : ℤ) + 1) / 3 = ((k + 6 : ℕ) : ℤ) / 3 := by omega
          have hr1 : (((k + 6 : ℕ) : ℤ) + 1) % 3 = 2 := by omega
          simp only [hr, hr1, hq1, ↓reduceIte]; norm_num; ring
        · have hq1 : (((k + 6 : ℕ) : ℤ) + 1) / 3 = ((k + 6 : ℕ) : ℤ) / 3 + 1 := by omega
          have hr1 : (((k + 6 : ℕ) : ℤ) + 1) % 3 = 0 := by omega
          simp only [hr, hr1, hq1, ↓reduceIte]; norm_num; ring

private lemma a_rec (n : ℕ) (hn : 8 < n) :
    a n = 2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5) := by
  simp only [a_eq_formula]
  have h0 : 9 ≤ n := by omega
  by_cases hs : n ≤ 11
  · interval_cases n <;> decide
  · have hm : 6 ≤ n - 5 := by omega
    have hq : ∀ j, j ≤ 5 →
        aFormula (n - j) =
          let q : ℤ := ((n - j : ℕ) : ℤ) / 3
          if ((n - j : ℕ) : ℤ) % 3 = 0 then 21 * q ^ 2 + 7 * q - 7
          else if ((n - j : ℕ) : ℤ) % 3 = 1 then 21 * q ^ 2 + 21 * q - 2
          else 21 * q ^ 2 + 35 * q + 7 := by
      intro j hj
      have hk : 6 ≤ n - j := by omega
      match hx : n - j with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => rfl
    have he0 := hq 0 (by omega)
    have he1 := hq 1 (by omega)
    have he2 := hq 2 (by omega)
    have he3 := hq 3 (by omega)
    have he4 := hq 4 (by omega)
    have he5 := hq 5 (by omega)
    rw [show n - 0 = n by omega] at he0
    rw [he0, he1, he2, he3, he4, he5]
    have hmod : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2 := by omega
    rcases hmod with hr | hr | hr
    · have : ((n - 1 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 1 : ℕ) : ℤ) % 3 = 2 ∧
             ((n - 2 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 2 : ℕ) : ℤ) % 3 = 1 ∧
             ((n - 3 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 3 : ℕ) : ℤ) % 3 = 0 ∧
             ((n - 4 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 2 ∧ ((n - 4 : ℕ) : ℤ) % 3 = 2 ∧
             ((n - 5 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 2 ∧ ((n - 5 : ℕ) : ℤ) % 3 = 1 := by omega
      simp only [hr, this]; norm_num; ring
    · have : ((n - 1 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 ∧ ((n - 1 : ℕ) : ℤ) % 3 = 0 ∧
             ((n - 2 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 2 : ℕ) : ℤ) % 3 = 2 ∧
             ((n - 3 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 3 : ℕ) : ℤ) % 3 = 1 ∧
             ((n - 4 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 4 : ℕ) : ℤ) % 3 = 0 ∧
             ((n - 5 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 2 ∧ ((n - 5 : ℕ) : ℤ) % 3 = 2 := by omega
      simp only [hr, this]; norm_num; ring
    · have : ((n - 1 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 ∧ ((n - 1 : ℕ) : ℤ) % 3 = 1 ∧
             ((n - 2 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 ∧ ((n - 2 : ℕ) : ℤ) % 3 = 0 ∧
             ((n - 3 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 3 : ℕ) : ℤ) % 3 = 2 ∧
             ((n - 4 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 4 : ℕ) : ℤ) % 3 = 1 ∧
             ((n - 5 : ℕ) : ℤ) / 3 = (n : ℤ) / 3 - 1 ∧ ((n - 5 : ℕ) : ℤ) % 3 = 0 := by omega
      simp only [hr, this]; norm_num; ring

end OeisA298023C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298023_c2.main := by
  refine ⟨?_, OeisA298023C2Proof.a_rec⟩
  let A : PowerSeries ℤ := PowerSeries.mk a
  let X : PowerSeries ℤ := PowerSeries.X
  have hden : (1 - X) ^ 3 * (1 + X + X ^ 2) = 1 - 2 * X + X ^ 2 - X ^ 3 + 2 * X ^ 4 - X ^ 5 := by ring
  rw [hden]
  ext n
  have hlhs : PowerSeries.coeff n (A * (1 - 2 * X + X ^ 2 - X ^ 3 + 2 * X ^ 4 - X ^ 5)) =
      a n - 2 * (if 1 ≤ n then a (n - 1) else 0) + (if 2 ≤ n then a (n - 2) else 0) -
        (if 3 ≤ n then a (n - 3) else 0) + 2 * (if 4 ≤ n then a (n - 4) else 0) -
        (if 5 ≤ n then a (n - 5) else 0) := by
    have hmul : A * (1 - 2 * X + X ^ 2 - X ^ 3 + 2 * X ^ 4 - X ^ 5) =
        A - (2 : ℤ) • (X ^ 1 * A) + X ^ 2 * A - X ^ 3 * A + (2 : ℤ) • (X ^ 4 * A) - X ^ 5 * A := by
      simp only [zsmul_eq_mul, Int.cast_ofNat, pow_one]; ring
    rw [hmul]
    simp only [map_sub, map_add, map_zsmul, smul_eq_mul, A, X,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rw [hlhs]
  have hrhs_eq : (1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 8 : PowerSeries ℤ) =
      1 + (2 : ℤ) • X ^ 1 + (4 : ℤ) • X ^ 2 + (4 : ℤ) • X ^ 3 + (3 : ℤ) • X ^ 4 + (2 : ℤ) • X ^ 5 - (2 : ℤ) • X ^ 8 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat, pow_one]
  rw [hrhs_eq]
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, X, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  by_cases hlt : n ≤ 8
  · simp only [OeisA298023C2Proof.a_eq_formula]
    interval_cases n <;> norm_num [OeisA298023C2Proof.aFormula]
  · have hn : 8 < n := by omega
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show n ≠ 0 by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 8 by omega, ↓reduceIte]
    have hrec := OeisA298023C2Proof.a_rec n hn
    linarith
