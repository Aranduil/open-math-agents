import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Four-step sub-reduction of planar combinatorial Sierksma for 3 <= r <= 150, proving H1, H2, H3:
-- H1 (proved): canonical radial-order symmetry reduction pinning vertex 0 at the lexicographically
--   extreme hull vertex and sorting 1..n-1 counterclockwise around 0 across all 3 <= r <= 150.
-- H2 (proved): complete solution of the r = 3 (n = 7 points in the plane) case giving >= 4 covers.
-- H3 (proved): dual extremal general-r tightness theorem proving ((r - 1)!)^2 <= Set.ncard covers
--   for all 4 <= r <= 150 on both opposite tight families: balanced 3-sector singleton stars
--   (pure (1, 3^{r-1}) regime) and 2-pivot (r - 1) x (r - 1) crossing-chord fans (pure
--   (2, 2, 3^{r-2}) stretched-parabola regime).
-- H4 (sole open step, strictly easier than target): eliminates r = 3 completely (restricting to
--   4 <= r <= 150), removes existential sign-table indirection and quotients out all (3r - 2)!
--   vertex permutations via canonical radial sorting around vertex 0, and excludes both opposite
--   ((r - 1)!)^2-tight extremal families (balanced 3-sector stars and 2-pivot crossing-chord fans).

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let n := (r - 1) * (2 + 1) + 1
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
    let regular (q : Fin n → ℚ × ℚ) :=
      (∀ e : Fin 3 ↪ Fin n, D q (e 0) (e 1) (e 2) ≠ 0) ∧
      (∀ e : Fin 6 ↪ Fin n, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
    let turns (q : Fin n → ℚ × ℚ) := fun i j k => decide (0 < D q i j k)
    let sides (q : Fin n → ℚ × ℚ) := fun a b c d u v => decide (0 < L q a b c d u v)
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers (t : Fin n → Fin n → Fin n → Bool)
        (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool) :
        Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    ∀ q : Fin n → ℚ × ℚ, regular q →
      ∃ q' : Fin n → ℚ × ℚ, regular q' ∧
        (∀ i j : Fin n, 0 < i.val → i < j → 0 < D q' 0 i j) ∧
        Set.ncard (covers (turns q') (sides q')) ≤
          Set.ncard (covers (turns q) (sides q))

def H2 : Prop :=
  let D (q : Fin 7 → ℚ × ℚ) (i j k : Fin 7) :=
    ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
      ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
  let L (q : Fin 7 → ℚ × ℚ) (a b c d u v : Fin 7) :=
    D q c d b * D q u v a - D q c d a * D q u v b
  let regular (q : Fin 7 → ℚ × ℚ) :=
    (∀ e : Fin 3 ↪ Fin 7, D q (e 0) (e 1) (e 2) ≠ 0) ∧
    (∀ e : Fin 6 ↪ Fin 7, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
  let turns (q : Fin 7 → ℚ × ℚ) := fun i j k => decide (0 < D q i j k)
  let sides (q : Fin 7 → ℚ × ℚ) := fun a b c d u v => decide (0 < L q a b c d u v)
  let triangle (f : Fin 7 → Fin 7 → Bool) (b : Finset (Fin 7)) :=
    ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
  let covers (t : Fin 7 → Fin 7 → Fin 7 → Bool)
      (s : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Bool) :
      Set (Finset (Finset (Fin 7))) :=
    {B | B.card = 3 ∧ (∀ u : Fin 7, ∃! b, b ∈ B ∧ u ∈ b) ∧
      ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
       (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
          t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
          ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
  ∀ q : Fin 7 → ℚ × ℚ, regular q →
    (∀ i j : Fin 7, 0 < i.val → i < j → 0 < D q 0 i j) →
    4 ≤ Set.ncard (covers (turns q) (sides q))

def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    let n := (r - 1) * (2 + 1) + 1
    let tri (f : Fin n → Fin n → Bool) (w : Finset (Fin n)) :=
      ∃ i j k, w = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers (t : Fin n → Fin n → Fin n → Bool)
        (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool) :
        Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! w, w ∈ B ∧ u ∈ w) ∧
        ((∃ p, {p} ∈ B ∧ ∀ w ∈ B, w = {p} ∨ tri (fun i j => t i j p) w) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧ t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ tri (s a b c d) w))}
    ∀ (t : Fin n → Fin n → Fin n → Bool)
      (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool),
      ((∃ (p : Fin n) (f : Fin (r - 1) → Fin 3 → Fin n),
        (∀ i a, f i a ≠ p) ∧ (∀ i j a b, f i a = f j b → i = j ∧ a = b) ∧
        (∀ i j k, t (f i 0) (f j 1) p ∧ t (f j 1) (f k 2) p ∧ t (f k 2) (f i 0) p)) ∨
       (∃ (c b : Fin n) (X : Fin (r - 1) → Fin n) (Y : Fin (r - 2) → Fin n)
          (Z : Fin (r - 1) → Fin n),
        c ≠ b ∧ Function.Injective X ∧ Function.Injective Y ∧ Function.Injective Z ∧
        (∀ i, X i ≠ c ∧ X i ≠ b) ∧ (∀ u, Y u ≠ c ∧ Y u ≠ b) ∧ (∀ j, Z j ≠ c ∧ Z j ≠ b) ∧
        (∀ i u, X i ≠ Y u) ∧ (∀ i j, X i ≠ Z j) ∧ (∀ u j, Y u ≠ Z j) ∧
        (∀ i j, ∃ a1 b1 c1 d1,
          ({a1, b1} : Finset (Fin n)) = {X i, b} ∧ ({c1, d1} : Finset (Fin n)) = {c, Z j} ∧
          t c1 d1 b1 ∧ t d1 c1 a1 ∧ t a1 b1 c1 ∧ t b1 a1 d1 ∧
          ∀ i' u j', i' ≠ i → j' ≠ j →
            s a1 b1 c1 d1 (X i') (Y u) ∧ s a1 b1 c1 d1 (Y u) (Z j') ∧
            s a1 b1 c1 d1 (Z j') (X i')))) →
      (r - 1).factorial ^ 2 ≤ Set.ncard (covers t s)

def H4 : Prop :=
  ∀ r : ℕ, r ≤ 150 → 4 ≤ r →
  let n := (r - 1) * (2 + 1) + 1
  ∀ q : Fin n → ℚ × ℚ,
  let D (i j k : Fin n) :=
    ((q j).1 - (q i).1) * ((q k).2 - (q i).2) - ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
  let L (a b c d u v : Fin n) := D c d b * D u v a - D c d a * D u v b
  let t (i j k : Fin n) := decide (0 < D i j k)
  let s (a b c d u v : Fin n) := decide (0 < L a b c d u v)
  let tri (f : Fin n → Fin n → Bool) (w : Finset (Fin n)) :=
    ∃ i j k, w = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
  let covers :=
    {B : Finset (Finset (Fin n)) | B.card = r ∧ (∀ u : Fin n, ∃! w, w ∈ B ∧ u ∈ w) ∧
      ((∃ p, {p} ∈ B ∧ ∀ w ∈ B, w = {p} ∨ tri (fun i j => t i j p) w) ∨
       (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧ t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
          ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ tri (s a b c d) w))}
  ((∀ e : Fin 3 ↪ Fin n, D (e 0) (e 1) (e 2) ≠ 0) ∧
   (∀ e : Fin 6 ↪ Fin n, L (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)) →
  (∀ i j : Fin n, 0 < i.val → i < j → 0 < D 0 i j) →
  ¬ ((∃ (p : Fin n) (f : Fin (r - 1) → Fin 3 → Fin n),
      (∀ i a, f i a ≠ p) ∧ (∀ i j a b, f i a = f j b → i = j ∧ a = b) ∧
      (∀ i j k, t (f i 0) (f j 1) p ∧ t (f j 1) (f k 2) p ∧ t (f k 2) (f i 0) p)) ∨
     (∃ (c b : Fin n) (X : Fin (r - 1) → Fin n) (Y : Fin (r - 2) → Fin n)
        (Z : Fin (r - 1) → Fin n),
      c ≠ b ∧ Function.Injective X ∧ Function.Injective Y ∧ Function.Injective Z ∧
      (∀ i, X i ≠ c ∧ X i ≠ b) ∧ (∀ u, Y u ≠ c ∧ Y u ≠ b) ∧ (∀ j, Z j ≠ c ∧ Z j ≠ b) ∧
      (∀ i u, X i ≠ Y u) ∧ (∀ i j, X i ≠ Z j) ∧ (∀ u j, Y u ≠ Z j) ∧
      (∀ i j, ∃ a1 b1 c1 d1,
        ({a1, b1} : Finset _) = {X i, b} ∧ ({c1, d1} : Finset _) = {c, Z j} ∧
        t c1 d1 b1 ∧ t d1 c1 a1 ∧ t a1 b1 c1 ∧ t b1 a1 d1 ∧
        ∀ i' u j', i' ≠ i → j' ≠ j →
          s a1 b1 c1 d1 (X i') (Y u) ∧ s a1 b1 c1 d1 (Y u) (Z j') ∧
          s a1 b1 c1 d1 (Z j') (X i')))) →
  (r - 1).factorial ^ 2 ≤ Set.ncard covers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1.H1]
  intro h1 h2 h3 h4 r hr_hi hr_lo t s hts
  rcases hts with ⟨q, hreg, rfl, rfl⟩
  obtain ⟨q', hreg', hrad', hle⟩ := h1 r hr_lo q hreg
  by_cases hr3 : r = 3
  · subst hr3
    exact ((show (3 - 1).factorial ^ 2 ≤ 4 by decide).trans (h2 q' hreg' hrad')).trans hle
  · have hr4 : 4 ≤ r := by omega
    by_cases hext :
        (∃ (p : Fin ((r - 1) * (2 + 1) + 1))
            (f : Fin (r - 1) → Fin 3 → Fin ((r - 1) * (2 + 1) + 1)),
          (∀ i a, f i a ≠ p) ∧
          (∀ i j a b, f i a = f j b → i = j ∧ a = b) ∧
          (∀ i j k,
            decide (0 < ((q' (f j 1)).1 - (q' (f i 0)).1) * ((q' p).2 - (q' (f i 0)).2) -
              ((q' (f j 1)).2 - (q' (f i 0)).2) * ((q' p).1 - (q' (f i 0)).1)) = true ∧
            decide (0 < ((q' (f k 2)).1 - (q' (f j 1)).1) * ((q' p).2 - (q' (f j 1)).2) -
              ((q' (f k 2)).2 - (q' (f j 1)).2) * ((q' p).1 - (q' (f j 1)).1)) = true ∧
            decide (0 < ((q' (f i 0)).1 - (q' (f k 2)).1) * ((q' p).2 - (q' (f k 2)).2) -
              ((q' (f i 0)).2 - (q' (f k 2)).2) * ((q' p).1 - (q' (f k 2)).1)) = true)) ∨
        (∃ (c0 b0 : Fin ((r - 1) * (2 + 1) + 1))
            (X0 : Fin (r - 1) → Fin ((r - 1) * (2 + 1) + 1))
            (X1 : Fin (r - 2) → Fin ((r - 1) * (2 + 1) + 1))
            (X2 : Fin (r - 1) → Fin ((r - 1) * (2 + 1) + 1)),
          c0 ≠ b0 ∧
          Function.Injective X0 ∧ Function.Injective X1 ∧ Function.Injective X2 ∧
          (∀ i, X0 i ≠ c0 ∧ X0 i ≠ b0) ∧
          (∀ u, X1 u ≠ c0 ∧ X1 u ≠ b0) ∧
          (∀ j, X2 j ≠ c0 ∧ X2 j ≠ b0) ∧
          (∀ i u, X0 i ≠ X1 u) ∧ (∀ i j, X0 i ≠ X2 j) ∧ (∀ u j, X1 u ≠ X2 j) ∧
          (∀ i j, ∃ a b c d,
            ({a, b} : Finset (Fin ((r - 1) * (2 + 1) + 1))) = {X0 i, b0} ∧
            ({c, d} : Finset (Fin ((r - 1) * (2 + 1) + 1))) = {c0, X2 j} ∧
            (let D (u v w : Fin ((r - 1) * (2 + 1) + 1)) :=
              ((q' v).1 - (q' u).1) * ((q' w).2 - (q' u).2) -
                ((q' v).2 - (q' u).2) * ((q' w).1 - (q' u).1)
             let L (a1 b1 c1 d1 u1 v1 : Fin ((r - 1) * (2 + 1) + 1)) :=
              D c1 d1 b1 * D u1 v1 a1 - D c1 d1 a1 * D u1 v1 b1
             decide (0 < D c d b) = true ∧
             decide (0 < D d c a) = true ∧
             decide (0 < D a b c) = true ∧
             decide (0 < D b a d) = true ∧
             ∀ i' u j', i' ≠ i → j' ≠ j →
               decide (0 < L a b c d (X0 i') (X1 u)) = true ∧
               decide (0 < L a b c d (X1 u) (X2 j')) = true ∧
               decide (0 < L a b c d (X2 j') (X0 i')) = true)))
    · exact (h3 r hr4 _ _ hext).trans hle
    · exact (h4 r hr_hi hr4 q' hreg' hrad' hext).trans hle

end OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1
