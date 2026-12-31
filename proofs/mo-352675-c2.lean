import OMAStatements.S_mo_352675_c2

/-!
Proof of the recurrence for the number of self-avoiding walks from a corner of a strip with
three rows.

Plan. The strip is moved to the columns d, ..., -1 of ℤ × ℤ (`S d`), so that a strip with one
more column is the old strip plus the column d - 1 on the left.

1. `W g p A` is a weighted count of the self-avoiding walks that start at p and stay in the
   finite set A: a walk that ends at q and leaves the cells B of A unvisited has weight g q B.
   It is defined by the recursion on the first step. General facts: it depends on g only
   through admissible pairs (`W_congr`), it is additive in g (`W_add`), it commutes with the
   reflection of the rows (`W_rho`), and a walk can be cut at its first entrance into a set C
   (`W_enter`): the part before the entrance is a walk outside C, and the rest is put into the
   weight.
2. `enter1`, `enter12`, `enter02` are `W_enter` for C inside the first column, with what a walk
   can still do after it comes back to the first column worked out. `M0` and `M1` list what a
   walk can do in the first column before it leaves it, starting from row 0 or row 1.
3. Seven counts for the strip `S d`: `cA`, `cB` (all walks from row 0, from row 1 of the first
   column), `E01`, `E02`, `E10` (walks from row i to row j of the first column), `cP` (pairs of
   disjoint walks, one from row 0 to row 1 of the first column, one from row 2 of the first
   column) and `cQ` (the same with rows 0 to 2 and a walk from row 1). The lemmas `cA_step`,
   ..., `cQ_step` express each count for d through the counts for d + 1; `steps` collects them.
4. `inv` gives two linear relations between the counts, and `lin`, `lin0` deduce the recurrence
   of order 4 and the first four values by linear arithmetic.
5. `saw_eq` identifies the count of the statement with `cA`: `pathCount_eq` is the proof of
   the former edition by @marcusbuffett (walks with l steps obey the subset recursion `ways`),
   and `ways_sum` sums that recursion over l to get `W`.
-/

namespace OMA.P_mo_352675_c2
open OMA.S_mo_352675_c2

noncomputable section

abbrev V := ℤ × ℤ

/-- Weighted count of the self-avoiding walks that start at `p` and stay in `A`: a walk that
ends at `q` and leaves the cells `B` of `A` unvisited has weight `g q B`. -/
def W (g : V → Finset V → ℕ) (p : V) (A : Finset V) : ℕ :=
  if _h : p ∈ A then
    g p (A.erase p) + W g (p.1 + 1, p.2) (A.erase p) + W g (p.1 - 1, p.2) (A.erase p)
      + W g (p.1, p.2 + 1) (A.erase p) + W g (p.1, p.2 - 1) (A.erase p)
  else 0
termination_by A.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem _h

lemma W_mem {g : V → Finset V → ℕ} {p : V} {A : Finset V} (h : p ∈ A) :
    W g p A = g p (A.erase p) + W g (p.1 + 1, p.2) (A.erase p) + W g (p.1 - 1, p.2) (A.erase p)
      + W g (p.1, p.2 + 1) (A.erase p) + W g (p.1, p.2 - 1) (A.erase p) := by
  rw [W, dif_pos h]

lemma W_not_mem {g : V → Finset V → ℕ} {p : V} {A : Finset V} (h : p ∉ A) : W g p A = 0 := by
  rw [W, dif_neg h]

lemma W_congr {g₁ g₂ : V → Finset V → ℕ} (A : Finset V) :
    ∀ p : V, (∀ q B, q ∈ A → B ⊆ A → q ∉ B → g₁ q B = g₂ q B) → W g₁ p A = W g₂ p A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro p hg
    by_cases hp : p ∈ A
    · have hs := Finset.erase_ssubset hp
      have hg' : ∀ q B, q ∈ A.erase p → B ⊆ A.erase p → q ∉ B → g₁ q B = g₂ q B :=
        fun q B hq hB hqB => hg q B (Finset.mem_of_mem_erase hq)
          (hB.trans (Finset.erase_subset _ _)) hqB
      rw [W_mem hp, W_mem hp, ih _ hs _ hg', ih _ hs _ hg', ih _ hs _ hg', ih _ hs _ hg',
        hg p _ hp (Finset.erase_subset _ _) (Finset.notMem_erase _ _)]
    · rw [W_not_mem hp, W_not_mem hp]

lemma W_add (g₁ g₂ : V → Finset V → ℕ) (A : Finset V) :
    ∀ p : V, W (fun q B => g₁ q B + g₂ q B) p A = W g₁ p A + W g₂ p A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro p
    by_cases hp : p ∈ A
    · have hs := Finset.erase_ssubset hp
      rw [W_mem hp, W_mem hp, W_mem hp, ih _ hs, ih _ hs, ih _ hs, ih _ hs]
      ring
    · rw [W_not_mem hp, W_not_mem hp, W_not_mem hp]

lemma W_zero (A : Finset V) : ∀ p : V, W (fun _ _ => 0) p A = 0 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro p
    by_cases hp : p ∈ A
    · have hs := Finset.erase_ssubset hp
      rw [W_mem hp, ih _ hs, ih _ hs, ih _ hs, ih _ hs]
    · rw [W_not_mem hp]

lemma W_eq_zero {g : V → Finset V → ℕ} (A : Finset V) (p : V)
    (hg : ∀ q B, q ∈ A → B ⊆ A → q ∉ B → g q B = 0) : W g p A = 0 := by
  rw [W_congr A p hg, W_zero]

/-- Splitting a walk at its first entrance into `C`. -/
lemma W_enter (g : V → Finset V → ℕ) (C : Finset V) (A : Finset V) :
    ∀ p : V, Disjoint A C → p ∉ C →
      W g p (A ∪ C) = W (fun q B => g q (B ∪ C)
        + (if (q.1 + 1, q.2) ∈ C then W g (q.1 + 1, q.2) (B ∪ C) else 0)
        + (if (q.1 - 1, q.2) ∈ C then W g (q.1 - 1, q.2) (B ∪ C) else 0)
        + (if (q.1, q.2 + 1) ∈ C then W g (q.1, q.2 + 1) (B ∪ C) else 0)
        + (if (q.1, q.2 - 1) ∈ C then W g (q.1, q.2 - 1) (B ∪ C) else 0)) p A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro p hd hpC
    by_cases hp : p ∈ A
    · have hs := Finset.erase_ssubset hp
      have hd' : Disjoint (A.erase p) C := hd.mono_left (Finset.erase_subset _ _)
      have he : (A ∪ C).erase p = A.erase p ∪ C := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hpC]
      have key : ∀ v : V, W g v (A.erase p ∪ C)
          = (if v ∈ C then W g v (A.erase p ∪ C) else 0) + W (fun q B => g q (B ∪ C)
        + (if (q.1 + 1, q.2) ∈ C then W g (q.1 + 1, q.2) (B ∪ C) else 0)
        + (if (q.1 - 1, q.2) ∈ C then W g (q.1 - 1, q.2) (B ∪ C) else 0)
        + (if (q.1, q.2 + 1) ∈ C then W g (q.1, q.2 + 1) (B ∪ C) else 0)
        + (if (q.1, q.2 - 1) ∈ C then W g (q.1, q.2 - 1) (B ∪ C) else 0)) v (A.erase p) := by
        intro v
        by_cases hv : v ∈ C
        · rw [if_pos hv, W_not_mem (fun h => Finset.disjoint_left.mp hd' h hv), add_zero]
        · rw [if_neg hv, zero_add, ih _ hs v hd' hv]
      rw [W_mem (Finset.mem_union_left C hp), W_mem hp, he]
      have k1 := key (p.1 + 1, p.2)
      have k2 := key (p.1 - 1, p.2)
      have k3 := key (p.1, p.2 + 1)
      have k4 := key (p.1, p.2 - 1)
      omega
    · rw [W_not_mem hp, W_not_mem (by simp [hp, hpC])]

/-- Reflection of the rows. -/
def rho : V ↪ V := ⟨fun p => (p.1, 2 - p.2), fun a b h => by
  simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)⟩

lemma rho_apply (p : V) : rho p = (p.1, 2 - p.2) := rfl

lemma W_rho (g : V → Finset V → ℕ) (A : Finset V) :
    ∀ p : V, W g (rho p) (A.map rho) = W (fun q B => g (rho q) (B.map rho)) p A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro p
    by_cases hp : p ∈ A
    · have hs := Finset.erase_ssubset hp
      have e1 : ((rho p).1 + 1, (rho p).2) = rho (p.1 + 1, p.2) := rfl
      have e2 : ((rho p).1 - 1, (rho p).2) = rho (p.1 - 1, p.2) := rfl
      have e3 : ((rho p).1, (rho p).2 + 1) = rho (p.1, p.2 - 1) := by
        show (p.1, 2 - p.2 + 1) = (p.1, 2 - (p.2 - 1))
        congr 1; ring
      have e4 : ((rho p).1, (rho p).2 - 1) = rho (p.1, p.2 + 1) := by
        show (p.1, 2 - p.2 - 1) = (p.1, 2 - (p.2 + 1))
        congr 1; ring
      rw [W_mem ((Finset.mem_map' rho).mpr hp), W_mem hp, ← Finset.map_erase, e1, e2, e3, e4,
        ih _ hs, ih _ hs, ih _ hs, ih _ hs]
      ring
    · rw [W_not_mem hp, W_not_mem (by simpa using hp)]

/-- The strip with columns `d, ..., -1` and rows `0, 1, 2`. -/
def S (d : ℤ) : Finset V := Finset.Ico d 0 ×ˢ Finset.Ico 0 3

lemma mem_S {d x y : ℤ} : (x, y) ∈ S d ↔ d ≤ x ∧ x < 0 ∧ 0 ≤ y ∧ y < 3 := by
  simp [S, and_assoc]

lemma S_step {d : ℤ} (hd : d < 0) :
    S d = insert (d, 0) (insert (d, 1) (insert (d, 2) (S (d + 1)))) := by
  ext ⟨x, y⟩
  simp only [mem_S, Finset.mem_insert, Prod.mk.injEq]
  omega

lemma valid {d : ℤ} {B : Finset V} (hB : B ⊆ S (d + 1)) :
    (∀ y, (d, y) ∉ B) ∧ (∀ y, (d - 1, y) ∉ B) ∧ (∀ x, (x, (3 : ℤ)) ∉ B) ∧ (∀ x, (x, (-1 : ℤ)) ∉ B) := by
  refine ⟨fun y h => ?_, fun y h => ?_, fun x h => ?_, fun x h => ?_⟩ <;>
  · have := mem_S.mp (hB h); omega

lemma enter1 (g : V → Finset V → ℕ) (d y y0 : ℤ) :
    W g (d + 1, y) (insert (d, y0) (S (d + 1)))
      = W (fun q B => g q (insert (d, y0) B) + if q = (d + 1, y0) then g (d, y0) B else 0)
          (d + 1, y) (S (d + 1)) := by
  have h := W_enter g {(d, y0)} (S (d + 1)) (d + 1, y)
    (by rw [Finset.disjoint_left]; rintro ⟨a, b⟩ ha hb; have := mem_S.mp ha; simp at hb; omega)
    (by simp)
  rw [Finset.union_singleton] at h
  rw [h]
  apply W_congr
  rintro ⟨x, y'⟩ B hq hB hqB
  obtain ⟨h0, h1, h3, hm⟩ := valid hB
  have hx := (mem_S.mp hq).1
  have a1 : ¬ (d + 1 + 1 = d) := by omega
  have e1 : ¬ (x + 1 = d) := by omega
  have e2 : ¬ (x = d) := by omega
  by_cases hx1 : x = d + 1
  · subst hx1
    by_cases hc : y' = y0
    · subst hc
      simp [W_mem, W_not_mem, hqB, h0, h1, a1]
    · simp [hc, a1]
  · have e3 : ¬ (x - 1 = d) := by omega
    simp [hx1, e1, e2, e3]

lemma enter12 (g : V → Finset V → ℕ) (d y : ℤ) :
    W g (d + 1, y) (insert (d, 1) (insert (d, 2) (S (d + 1))))
      = W (fun q B => g q (insert (d, 1) (insert (d, 2) B))
            + (if q = (d + 1, 1) then
                g (d, 1) (insert (d, 2) B) + g (d, 2) B + W g (d + 1, 2) B else 0)
            + (if q = (d + 1, 2) then
                g (d, 2) (insert (d, 1) B) + g (d, 1) B + W g (d + 1, 1) B else 0))
          (d + 1, y) (S (d + 1)) := by
  have h := W_enter g {(d, 1), (d, 2)} (S (d + 1)) (d + 1, y)
    (by rw [Finset.disjoint_left]; rintro ⟨a, b⟩ ha hb; have := mem_S.mp ha; simp at hb; omega)
    (by simp)
  simp only [Finset.union_insert, Finset.union_singleton] at h
  rw [h]
  apply W_congr
  rintro ⟨x, y'⟩ B hq hB hqB
  obtain ⟨h0, h1, h3, hm⟩ := valid hB
  have hx := (mem_S.mp hq).1
  have a1 : ¬ (d + 1 + 1 = d) := by omega
  have e1 : ¬ (x + 1 = d) := by omega
  have e2 : ¬ (x = d) := by omega
  by_cases hx1 : x = d + 1
  · subst hx1
    by_cases hc : y' = 1
    · subst hc
      simp [W_mem, W_not_mem, hqB, h0, h1, h3, hm, a1, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
    · by_cases hc2 : y' = 2
      · subst hc2
        simp [W_mem, W_not_mem, hqB, h0, h1, h3, hm, a1, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
      · simp [hc, hc2, a1]
  · have e3 : ¬ (x - 1 = d) := by omega
    simp [hx1, e1, e2, e3]

lemma enter02 (g : V → Finset V → ℕ) (d y : ℤ) :
    W g (d + 1, y) (insert (d, 0) (insert (d, 2) (S (d + 1))))
      = W (fun q B => g q (insert (d, 0) (insert (d, 2) B))
            + (if q = (d + 1, 0) then g (d, 0) (insert (d, 2) B) else 0)
            + (if q = (d + 1, 2) then g (d, 2) (insert (d, 0) B) else 0))
          (d + 1, y) (S (d + 1)) := by
  have h := W_enter g {(d, 0), (d, 2)} (S (d + 1)) (d + 1, y)
    (by rw [Finset.disjoint_left]; rintro ⟨a, b⟩ ha hb; have := mem_S.mp ha; simp at hb; omega)
    (by simp)
  simp only [Finset.union_insert, Finset.union_singleton] at h
  rw [h]
  apply W_congr
  rintro ⟨x, y'⟩ B hq hB hqB
  obtain ⟨h0, h1, h3, hm⟩ := valid hB
  have hx := (mem_S.mp hq).1
  have a1 : ¬ (d + 1 + 1 = d) := by omega
  have e1 : ¬ (x + 1 = d) := by omega
  have e2 : ¬ (x = d) := by omega
  by_cases hx1 : x = d + 1
  · subst hx1
    by_cases hc : y' = 0
    · subst hc
      simp [W_mem, W_not_mem, hqB, h0, h1, h3, hm, a1, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
    · by_cases hc2 : y' = 2
      · subst hc2
        simp [W_mem, W_not_mem, hqB, h0, h1, h3, hm, a1, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
      · simp [hc, hc2, a1]
  · have e3 : ¬ (x - 1 = d) := by omega
    simp [hx1, e1, e2, e3]

lemma M0 (g : V → Finset V → ℕ) {d : ℤ} (hd : d < 0) :
    W g (d, 0) (S d) = g (d, 0) (insert (d, 1) (insert (d, 2) (S (d + 1))))
      + g (d, 1) (insert (d, 2) (S (d + 1))) + g (d, 2) (S (d + 1))
      + W g (d + 1, 2) (S (d + 1)) + W g (d + 1, 1) (insert (d, 2) (S (d + 1)))
      + W g (d + 1, 0) (insert (d, 1) (insert (d, 2) (S (d + 1)))) := by
  obtain ⟨h0, h1, h3, hm⟩ := valid (Finset.Subset.refl (S (d + 1)))
  rw [S_step hd]
  simp [W_mem, W_not_mem, h0, h1, h3, hm, Finset.erase_insert_of_ne, Finset.erase_insert]
  omega

lemma M1 (g : V → Finset V → ℕ) {d : ℤ} (hd : d < 0) :
    W g (d, 1) (S d) = g (d, 1) (insert (d, 0) (insert (d, 2) (S (d + 1))))
      + g (d, 0) (insert (d, 2) (S (d + 1))) + g (d, 2) (insert (d, 0) (S (d + 1)))
      + W g (d + 1, 1) (insert (d, 0) (insert (d, 2) (S (d + 1))))
      + W g (d + 1, 0) (insert (d, 2) (S (d + 1)))
      + W g (d + 1, 2) (insert (d, 0) (S (d + 1))) := by
  obtain ⟨h0, h1, h3, hm⟩ := valid (Finset.Subset.refl (S (d + 1)))
  rw [S_step hd]
  simp [W_mem, W_not_mem, h0, h1, h3, hm, Finset.erase_insert_of_ne, Finset.erase_insert]
  omega

def one : V → Finset V → ℕ := fun _ _ => 1
def zr : V → Finset V → ℕ := fun _ _ => 0
def dl (t : V) : V → Finset V → ℕ := fun q _ => if q = t then 1 else 0
def gP (d : ℤ) : V → Finset V → ℕ := fun q B => if q = (d, 1) then W one (d, 2) B else 0
def gQ (d : ℤ) : V → Finset V → ℕ := fun q B => if q = (d, 2) then W one (d, 1) B else 0

lemma W_zr (A : Finset V) (p : V) : W zr p A = 0 := W_zero A p

lemma W_split7 {g g1 g2 g3 g4 g5 g6 g7 : V → Finset V → ℕ} {A : Finset V} {p : V}
    (h : ∀ q B, q ∈ A → B ⊆ A → q ∉ B →
      g q B = g1 q B + g2 q B + g3 q B + g4 q B + g5 q B + g6 q B + g7 q B) :
    W g p A = W g1 p A + W g2 p A + W g3 p A + W g4 p A + W g5 p A + W g6 p A + W g7 p A := by
  rw [W_congr A p h, W_add, W_add, W_add, W_add, W_add, W_add]

lemma W_col_zero {g : V → Finset V → ℕ} {d : ℤ} (hg : ∀ x y B, d + 1 ≤ x → g (x, y) B = 0)
    {B : Finset V} (hB : B ⊆ S (d + 1)) (p : V) : W g p B = 0 := by
  apply W_eq_zero
  rintro ⟨x, y⟩ B' hq - -
  exact hg x y B' (mem_S.mp (hB hq)).1

lemma dl_zero (d : ℤ) {y : ℤ} {B : Finset V} (hB : B ⊆ S (d + 1)) (p : V) : W (dl (d, y)) p B = 0 :=
  W_col_zero (fun x y' B' hx => by
    have : ¬ (x = d) := by omega
    simp [dl, this]) hB p

lemma gP_zero (d : ℤ) {B : Finset V} (hB : B ⊆ S (d + 1)) (p : V) : W (gP d) p B = 0 :=
  W_col_zero (fun x y' B' hx => by
    have : ¬ (x = d) := by omega
    simp [gP, this]) hB p

lemma gQ_zero (d : ℤ) {B : Finset V} (hB : B ⊆ S (d + 1)) (p : V) : W (gQ d) p B = 0 :=
  W_col_zero (fun x y' B' hx => by
    have : ¬ (x = d) := by omega
    simp [gQ, this]) hB p

def cA (d : ℤ) : ℕ := W one (d, 0) (S d)
def cA2 (d : ℤ) : ℕ := W one (d, 2) (S d)
def cB (d : ℤ) : ℕ := W one (d, 1) (S d)
def E01 (d : ℤ) : ℕ := W (dl (d, 1)) (d, 0) (S d)
def E02 (d : ℤ) : ℕ := W (dl (d, 2)) (d, 0) (S d)
def E10 (d : ℤ) : ℕ := W (dl (d, 0)) (d, 1) (S d)
def E12 (d : ℤ) : ℕ := W (dl (d, 2)) (d, 1) (S d)
def E20 (d : ℤ) : ℕ := W (dl (d, 0)) (d, 2) (S d)
def cP (d : ℤ) : ℕ := W (gP d) (d, 0) (S d)
def cQ (d : ℤ) : ℕ := W (gQ d) (d, 0) (S d)

lemma cA_step {d : ℤ} (hd : d < 0) :
    cA d = 3 + cA2 (d + 1) + (cB (d + 1) + E12 (d + 1))
      + (cA (d + 1) + 2 * E01 (d + 1) + cP (d + 1) + 2 * E02 (d + 1) + cQ (d + 1)) := by
  rw [cA, M0 one hd, enter1, enter12,
    W_split7 (p := (d + 1, 1)) (g1 := one) (g2 := dl (d + 1, 2)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := one) (g2 := dl (d + 1, 1)) (g3 := dl (d + 1, 1))
      (g4 := gP (d + 1)) (g5 := dl (d + 1, 2)) (g6 := dl (d + 1, 2)) (g7 := gQ (d + 1))]
  · simp only [W_zr, cA, cA2, cB, E12, E01, E02, cP, cQ, one]
    omega
  · intro q B _ _ _
    simp only [one, dl, gP, gQ]
    split_ifs <;> omega
  · intro q B _ _ _
    simp only [one, dl, zr]
    split_ifs <;> omega

lemma cB_step {d : ℤ} (hd : d < 0) :
    cB d = 3 + (cB (d + 1) + E10 (d + 1) + E12 (d + 1)) + (cA (d + 1) + E02 (d + 1))
      + (cA2 (d + 1) + E20 (d + 1)) := by
  rw [cB, M1 one hd, enter02, enter1, enter1,
    W_split7 (p := (d + 1, 1)) (g1 := one) (g2 := dl (d + 1, 0)) (g3 := dl (d + 1, 2)) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := one) (g2 := dl (d + 1, 2)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 2)) (g1 := one) (g2 := dl (d + 1, 0)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp only [W_zr, cA, cA2, cB, E12, E10, E20, E02, one]
    omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma E01_step {d : ℤ} (hd : d < 0) : E01 d = 1 + E01 (d + 1) + E02 (d + 1) := by
  rw [E01, M0 (dl (d, 1)) hd, enter1, enter12, dl_zero d (Finset.Subset.refl _),
    W_split7 (p := (d + 1, 1)) (g1 := zr) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := dl (d + 1, 1)) (g2 := dl (d + 1, 2)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp [W_zr, E01, E02, dl]
    omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma E02_step {d : ℤ} (hd : d < 0) : E02 d = 1 + E12 (d + 1) + E01 (d + 1) + E02 (d + 1) := by
  rw [E02, M0 (dl (d, 2)) hd, enter1, enter12, dl_zero d (Finset.Subset.refl _),
    W_split7 (p := (d + 1, 1)) (g1 := dl (d + 1, 2)) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := dl (d + 1, 1)) (g2 := dl (d + 1, 2)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp [W_zr, E01, E02, E12, dl]
    omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma E10_step {d : ℤ} (hd : d < 0) : E10 d = 1 + E10 (d + 1) + E20 (d + 1) := by
  rw [E10, M1 (dl (d, 0)) hd, enter02, enter1, enter1,
    W_split7 (p := (d + 1, 1)) (g1 := dl (d + 1, 0)) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := zr) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 2)) (g1 := dl (d + 1, 0)) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp [W_zr, E10, E20, dl]
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma cP_step {d : ℤ} (hd : d < 0) : cP d = 1 + cA2 (d + 1) + E01 (d + 1) + cP (d + 1) := by
  obtain ⟨h0, h1, h3, hm⟩ := valid (Finset.Subset.refl (S (d + 1)))
  rw [cP, M0 (gP d) hd, enter1, enter12, gP_zero d (Finset.Subset.refl _),
    W_split7 (p := (d + 1, 1)) (g1 := zr) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := dl (d + 1, 1)) (g2 := gP (d + 1)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp [W_zr, E01, cP, cA2, gP, one, W_mem, W_not_mem, h0, h1, h3, hm, Finset.erase_insert]
    omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma cQ_step {d : ℤ} (hd : d < 0) : cQ d = E02 (d + 1) + cQ (d + 1) := by
  obtain ⟨h0, h1, h3, hm⟩ := valid (Finset.Subset.refl (S (d + 1)))
  rw [cQ, M0 (gQ d) hd, enter1, enter12, gQ_zero d (Finset.Subset.refl _),
    W_split7 (p := (d + 1, 1)) (g1 := zr) (g2 := zr) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr),
    W_split7 (p := (d + 1, 0)) (g1 := dl (d + 1, 2)) (g2 := gQ (d + 1)) (g3 := zr) (g4 := zr)
      (g5 := zr) (g6 := zr) (g7 := zr)]
  · simp [W_zr, E02, cQ, gQ, one, W_mem, W_not_mem, h0, h1, h3, hm, Finset.erase_insert]
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega
  · rintro ⟨x, y⟩ B hq hB hqB
    obtain ⟨h0, h1, h3, hm⟩ := valid hB
    have hx := (mem_S.mp hq).1
    have e : ¬ (x = d) := by omega
    have a1 : ¬ (d + 1 + 1 = d) := by omega
    have a2 : ¬ (d + 1 = d) := by omega
    simp only [one, dl, gP, gQ, zr, dl_zero d hB, gP_zero d hB, gQ_zero d hB]
    split_ifs <;>
      simp_all [W_mem, W_not_mem, one, Finset.erase_insert_of_ne, Finset.erase_insert] <;> omega

lemma S_map_rho (d : ℤ) : (S d).map rho = S d := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, mem_S]
  constructor
  · rintro ⟨⟨a, b⟩, h, he⟩
    have := mem_S.mp h
    simp only [rho_apply, Prod.mk.injEq] at he
    omega
  · intro h
    exact ⟨(x, 2 - y), mem_S.mpr (by omega), by simp [rho_apply]⟩

lemma refl_S (g : V → Finset V → ℕ) (d x y : ℤ) :
    W g (x, 2 - y) (S d) = W (fun q B => g (rho q) (B.map rho)) (x, y) (S d) := by
  have h := W_rho g (S d) (x, y)
  rw [S_map_rho] at h
  exact h

lemma cA2_eq (d : ℤ) : cA2 d = cA d := by
  have h : W one (d, 2 - 0) (S d) = W one (d, 0) (S d) := refl_S one d d 0
  simpa only [cA2, cA, sub_zero] using h

lemma E20_eq (d : ℤ) : E20 d = E02 d := by
  have h := refl_S (dl (d, 0)) d d 0
  have e : (fun (q : V) (B : Finset V) => dl (d, 0) (rho q) (B.map rho)) = dl (d, 2) := by
    funext ⟨x, y⟩ B
    simp only [dl, rho_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [e] at h
  simpa [E20, E02] using h

lemma E12_eq (d : ℤ) : E12 d = E10 d := by
  have h := refl_S (dl (d, 2)) d d 1
  have e : (fun (q : V) (B : Finset V) => dl (d, 2) (rho q) (B.map rho)) = dl (d, 0) := by
    funext ⟨x, y⟩ B
    simp only [dl, rho_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [e] at h
  norm_num at h
  simpa [E12, E10] using h

/-- The system of recurrences, one column at a time. -/
lemma steps (j : ℕ) :
    cA (-((j + 1 : ℕ) : ℤ)) = 3 + 2 * cA (-(j : ℤ)) + cB (-(j : ℤ)) + 2 * E01 (-(j : ℤ))
        + E10 (-(j : ℤ)) + 2 * E02 (-(j : ℤ)) + cP (-(j : ℤ)) + cQ (-(j : ℤ)) ∧
    cB (-((j + 1 : ℕ) : ℤ)) = 3 + cB (-(j : ℤ)) + 2 * cA (-(j : ℤ)) + 2 * E10 (-(j : ℤ))
        + 2 * E02 (-(j : ℤ)) ∧
    E01 (-((j + 1 : ℕ) : ℤ)) = 1 + E01 (-(j : ℤ)) + E02 (-(j : ℤ)) ∧
    E10 (-((j + 1 : ℕ) : ℤ)) = 1 + E10 (-(j : ℤ)) + E02 (-(j : ℤ)) ∧
    E02 (-((j + 1 : ℕ) : ℤ)) = 1 + E10 (-(j : ℤ)) + E01 (-(j : ℤ)) + E02 (-(j : ℤ)) ∧
    cP (-((j + 1 : ℕ) : ℤ)) = 1 + cA (-(j : ℤ)) + E01 (-(j : ℤ)) + cP (-(j : ℤ)) ∧
    cQ (-((j + 1 : ℕ) : ℤ)) = E02 (-(j : ℤ)) + cQ (-(j : ℤ)) := by
  have hd : (-((j + 1 : ℕ) : ℤ)) < 0 := by push_cast; omega
  have e : (-((j + 1 : ℕ) : ℤ)) + 1 = -(j : ℤ) := by push_cast; ring
  have s1 := cA_step hd
  have s2 := cB_step hd
  have s3 := E01_step hd
  have s4 := E10_step hd
  have s5 := E02_step hd
  have s6 := cP_step hd
  have s7 := cQ_step hd
  rw [e] at s1 s2 s3 s4 s5 s6 s7
  rw [cA2_eq, E12_eq] at s1
  rw [cA2_eq, E12_eq, E20_eq] at s2
  rw [E20_eq] at s4
  rw [E12_eq] at s5
  rw [cA2_eq] at s6
  refine ⟨?_, ?_, s3, s4, s5, s6, s7⟩ <;> omega

lemma base : cA (-((0 : ℕ) : ℤ)) = 0 ∧ cB (-((0 : ℕ) : ℤ)) = 0 ∧ E01 (-((0 : ℕ) : ℤ)) = 0 ∧
    E10 (-((0 : ℕ) : ℤ)) = 0 ∧ E02 (-((0 : ℕ) : ℤ)) = 0 ∧ cP (-((0 : ℕ) : ℤ)) = 0 ∧
    cQ (-((0 : ℕ) : ℤ)) = 0 := by
  have h : ∀ (g : V → Finset V → ℕ) (y : ℤ), W g (-((0 : ℕ) : ℤ), y) (S (-((0 : ℕ) : ℤ))) = 0 :=
    fun g y => W_not_mem (fun hh => by have h2 := (mem_S.mp hh).2.1; simp at h2)
  exact ⟨h _ _, h _ _, h _ _, h _ _, h _ _, h _ _, h _ _⟩

lemma inv (j : ℕ) : E10 (-(j : ℤ)) = E01 (-(j : ℤ)) ∧
    cB (-(j : ℤ)) = E01 (-(j : ℤ)) + 2 * cP (-(j : ℤ)) + cQ (-(j : ℤ)) := by
  induction j with
  | zero =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := base
    omega
  | succ j ih =>
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := steps j
    omega

/-- The recurrence for an abstract solution of the system. -/
lemma lin (a b e f h p q : ℕ → ℕ)
    (hs : ∀ j, a (j + 1) = 3 + 2 * a j + b j + 2 * e j + f j + 2 * h j + p j + q j ∧
      b (j + 1) = 3 + b j + 2 * a j + 2 * f j + 2 * h j ∧
      e (j + 1) = 1 + e j + h j ∧ f (j + 1) = 1 + f j + h j ∧
      h (j + 1) = 1 + f j + e j + h j ∧ p (j + 1) = 1 + a j + e j + p j ∧
      q (j + 1) = h j + q j)
    (hi : ∀ j, f j = e j ∧ b j = e j + 2 * p j + q j) (m : ℕ) :
    a (m + 1 + 1 + 1 + 1 + 1) + 4 * a (m + 1 + 1 + 1) + 5 * a (m + 1 + 1) + a (m + 1)
      = 5 * a (m + 1 + 1 + 1 + 1) + 1 := by
  simp only [fun j => (hs j).1, fun j => (hs j).2.1, fun j => (hs j).2.2.1,
    fun j => ((hs j).2.2).2.1, fun j => (((hs j).2.2).2.2).1, fun j => (((hs j).2.2).2.2).2.1,
    fun j => (((hs j).2.2).2.2).2.2]
  obtain ⟨i1, i2⟩ := hi m
  omega

lemma lin0 (a b e f h p q : ℕ → ℕ)
    (hs : ∀ j, a (j + 1) = 3 + 2 * a j + b j + 2 * e j + f j + 2 * h j + p j + q j ∧
      b (j + 1) = 3 + b j + 2 * a j + 2 * f j + 2 * h j ∧
      e (j + 1) = 1 + e j + h j ∧ f (j + 1) = 1 + f j + h j ∧
      h (j + 1) = 1 + f j + e j + h j ∧ p (j + 1) = 1 + a j + e j + p j ∧
      q (j + 1) = h j + q j)
    (h0 : a 0 = 0 ∧ b 0 = 0 ∧ e 0 = 0 ∧ f 0 = 0 ∧ h 0 = 0 ∧ p 0 = 0 ∧ q 0 = 0) :
    a (0 + 1) = 3 ∧ a (0 + 1 + 1) = 18 ∧ a (0 + 1 + 1 + 1) = 79 ∧ a (0 + 1 + 1 + 1 + 1) = 309 := by
  simp only [fun j => (hs j).1, fun j => (hs j).2.1, fun j => (hs j).2.2.1,
    fun j => ((hs j).2.2).2.1, fun j => (((hs j).2.2).2.2).1, fun j => (((hs j).2.2).2.2).2.1,
    fun j => (((hs j).2.2).2.2).2.2]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h0
  omega

/-! ### From the definition of the statement to `W`

The first step (`ways`, `good`, `goodCons`, `count`, `pathCount_eq`) is the proof of the former
edition, by @marcusbuffett: the number of walks with `l` steps obeys the subset recurrence. -/

def ways {n : ℕ} : ℕ → Pt n → Finset (Pt n) → ℕ
  | 0, _, _ => 1
  | l+1, p, A => ∑ q ∈ A, if adj p q then ways l q (A.erase q) else 0

def good {n : ℕ} (A : Finset (Pt n)) (p : Pt n) (w : List (Pt n)) : Prop :=
  w.Nodup ∧ (∀ x ∈ w, x ∈ A) ∧ (p::w).IsChain adj

lemma goodCons {n : ℕ} (A : Finset (Pt n)) (p q : Pt n) (w : List (Pt n)) :
    good A p (q::w) ↔ q ∈ A ∧ adj p q ∧ good (A.erase q) q w := by
  simp [good]
  grind

lemma count {n : ℕ} (l : ℕ) (p : Pt n) (A : Finset (Pt n)) : by
    classical
    exact (∑ w : Fin l → Pt n, if good A p (List.ofFn w) then 1 else 0) = ways l p A := by
  classical
  induction l generalizing p A with
  | zero => simp [good,ways]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Pt n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, goodCons]
    rw [ways]
    have e : (∑ q ∈ A, if adj p q then ways l q (A.erase q) else 0) =
        ∑ q : Pt n, if q ∈ A then (if adj p q then ways l q (A.erase q) else 0) else 0 := by
      simp [← Finset.sum_filter]
    rw [e]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q ∈ A <;> by_cases h : adj p q <;> simp [hq,h,ih]

lemma pathCount_eq (n l : ℕ) :
    pathCount n l = ways l ((0,0) : Pt n) (Finset.univ.erase (0,0)) := by
  classical
  rw [← count]
  unfold pathCount
  apply Finset.sum_congr rfl
  intro w _
  simp [good, and_true]
  grind

/-- The strip of the statement, moved to the columns `-(n+1), ..., -1`. -/
def emb (n : ℕ) : Pt n ↪ V :=
  ⟨fun p => ((p.1.val : ℤ) - (n + 1), (p.2.val : ℤ)), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩

lemma emb_apply (n : ℕ) (p : Pt n) : emb n p = ((p.1.val : ℤ) - (n + 1), (p.2.val : ℤ)) := rfl

lemma pick {n : ℕ} (A : Finset (Pt n)) (F : V → ℕ) (hF : ∀ v, v ∉ A.map (emb n) → F v = 0)
    (v : V) : ∑ q ∈ A, (if emb n q = v then F (emb n q) else 0) = F v := by
  by_cases hv : v ∈ A.map (emb n)
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.mp hv
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [Finset.sum_ite_eq' A q0, if_pos hq0]
  · rw [hF v hv]
    apply Finset.sum_eq_zero
    intro q hq
    rw [if_neg]
    rintro rfl
    exact hv (Finset.mem_map_of_mem _ hq)

lemma ite4 {P0 P1 P2 P3 P4 : Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] (h0 : P0 ↔ P1 ∨ P2 ∨ P3 ∨ P4) (h12 : ¬ (P1 ∧ P2)) (h13 : ¬ (P1 ∧ P3))
    (h14 : ¬ (P1 ∧ P4)) (h23 : ¬ (P2 ∧ P3)) (h24 : ¬ (P2 ∧ P4)) (h34 : ¬ (P3 ∧ P4)) (x : ℕ) :
    (if P0 then x else 0) = (if P1 then x else 0) + (if P2 then x else 0)
      + (if P3 then x else 0) + (if P4 then x else 0) := by
  by_cases c1 : P1 <;> by_cases c2 : P2 <;> by_cases c3 : P3 <;> by_cases c4 : P4 <;> simp_all

lemma nbr_sum {n : ℕ} (p : Pt n) (A : Finset (Pt n)) (F : V → ℕ)
    (hF : ∀ v, v ∉ A.map (emb n) → F v = 0) :
    ∑ q ∈ A, (if adj p q then F (emb n q) else 0)
      = F ((emb n p).1 + 1, (emb n p).2) + F ((emb n p).1 - 1, (emb n p).2)
        + F ((emb n p).1, (emb n p).2 + 1) + F ((emb n p).1, (emb n p).2 - 1) := by
  have key : ∀ q : Pt n, (if adj p q then F (emb n q) else 0)
      = (if emb n q = ((emb n p).1 + 1, (emb n p).2) then F (emb n q) else 0)
      + (if emb n q = ((emb n p).1 - 1, (emb n p).2) then F (emb n q) else 0)
      + (if emb n q = ((emb n p).1, (emb n p).2 + 1) then F (emb n q) else 0)
      + (if emb n q = ((emb n p).1, (emb n p).2 - 1) then F (emb n q) else 0) := by
    intro q
    have ha : adj p q ↔ ((q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val)
        ∨ (q.1.val + 1 = p.1.val ∧ q.2.val = p.2.val)
        ∨ (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1)
        ∨ (q.1.val = p.1.val ∧ q.2.val + 1 = p.2.val)) := by
      unfold adj
      simp only [Nat.dist]
      omega
    have h1 : emb n q = ((emb n p).1 + 1, (emb n p).2)
        ↔ (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) := by
      simp only [emb_apply, Prod.mk.injEq]; omega
    have h2 : emb n q = ((emb n p).1 - 1, (emb n p).2)
        ↔ (q.1.val + 1 = p.1.val ∧ q.2.val = p.2.val) := by
      simp only [emb_apply, Prod.mk.injEq]; omega
    have h3 : emb n q = ((emb n p).1, (emb n p).2 + 1)
        ↔ (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) := by
      simp only [emb_apply, Prod.mk.injEq]; omega
    have h4 : emb n q = ((emb n p).1, (emb n p).2 - 1)
        ↔ (q.1.val = p.1.val ∧ q.2.val + 1 = p.2.val) := by
      simp only [emb_apply, Prod.mk.injEq]; omega
    exact ite4 (by rw [ha, h1, h2, h3, h4]) (by rw [h1, h2]; omega) (by rw [h1, h3]; omega)
      (by rw [h1, h4]; omega) (by rw [h2, h3]; omega) (by rw [h2, h4]; omega)
      (by rw [h3, h4]; omega) _
  rw [Finset.sum_congr rfl (fun q _ => key q), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, pick A F hF, pick A F hF, pick A F hF, pick A F hF]

lemma ways_sum {n : ℕ} : ∀ (L : ℕ) (p : Pt n) (A : Finset (Pt n)), p ∉ A → A.card < L →
    ∑ l ∈ Finset.range L, ways l p A = W one (emb n p) (insert (emb n p) (A.map (emb n))) := by
  intro L
  induction L with
  | zero => intro p A _ h; exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    intro p A hp hc
    have hpm : emb n p ∉ A.map (emb n) := by simpa using hp
    rw [Finset.sum_range_succ', W_mem (Finset.mem_insert_self _ _), Finset.erase_insert hpm]
    simp only [ways]
    rw [Finset.sum_comm]
    have h1 : ∀ q ∈ A, ∑ l ∈ Finset.range L, (if adj p q then ways l q (A.erase q) else 0)
        = if adj p q then W one (emb n q) (A.map (emb n)) else 0 := by
      intro q hq
      split_ifs with h
      · rw [ih q (A.erase q) (Finset.notMem_erase q A)
          (by have := Finset.card_pos.mpr ⟨q, hq⟩; rw [Finset.card_erase_of_mem hq]; omega),
          Finset.map_erase, Finset.insert_erase (Finset.mem_map_of_mem _ hq)]
      · simp
    have h2 := nbr_sum p A (fun v => W one v (A.map (emb n))) (fun v hv => W_not_mem hv)
    beta_reduce at h2
    rw [Finset.sum_congr rfl h1, h2]
    simp only [one]
    omega

lemma univ_map (n : ℕ) : (Finset.univ : Finset (Pt n)).map (emb n) = S (-((n + 1 : ℕ) : ℤ)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_S, emb_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    have := a.isLt
    have := b.isLt
    push_cast
    dsimp only at h1 h2
    omega
  · intro h
    push_cast at h
    refine ⟨(⟨(x + (n + 1)).toNat, by omega⟩, ⟨y.toNat, by omega⟩), ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega

lemma saw_eq (n : ℕ) : sawCount n = cA (-((n + 1 : ℕ) : ℤ)) := by
  have e : emb n (0, 0) = (-((n + 1 : ℕ) : ℤ), 0) := by simp [emb_apply]
  unfold sawCount
  rw [Finset.sum_congr rfl (fun l _ => pathCount_eq n l),
    ways_sum _ _ _ (Finset.notMem_erase _ _)
      (by simp [Finset.card_erase_of_mem, Fintype.card_prod]; omega),
    Finset.map_erase, Finset.insert_erase (Finset.mem_map_of_mem _ (Finset.mem_univ _)),
    univ_map, e]
  rfl

lemma long_zero (n l : ℕ) (h : 3 * (n + 1) ≤ l) : pathCount n l = 0 := by
  unfold pathCount
  apply Finset.sum_eq_zero
  intro w _
  dsimp only
  rw [if_neg]
  rintro ⟨hnd, -⟩
  have h2 := hnd.length_le_card
  simp [Fintype.card_prod] at h2
  omega

end

end OMA.P_mo_352675_c2

open OMA.P_mo_352675_c2 OMA.S_mo_352675_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_352675_c2.main := by
  have l0 := lin0 (fun j => cA (-(j : ℤ))) (fun j => cB (-(j : ℤ))) (fun j => E01 (-(j : ℤ)))
    (fun j => E10 (-(j : ℤ))) (fun j => E02 (-(j : ℤ))) (fun j => cP (-(j : ℤ)))
    (fun j => cQ (-(j : ℤ))) steps base
  refine ⟨long_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saw_eq]; exact l0.1
  · rw [saw_eq]; exact l0.2.1
  · rw [saw_eq]; exact (l0.2.2).1
  · rw [saw_eq]; exact (l0.2.2).2
  · intro n
    rw [saw_eq, saw_eq, saw_eq, saw_eq, saw_eq]
    exact lin (fun j => cA (-(j : ℤ))) (fun j => cB (-(j : ℤ))) (fun j => E01 (-(j : ℤ)))
      (fun j => E10 (-(j : ℤ))) (fun j => E02 (-(j : ℤ))) (fun j => cP (-(j : ℤ)))
      (fun j => cQ (-(j : ℤ))) steps inv n
