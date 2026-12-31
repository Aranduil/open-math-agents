import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1_H2_R1
import Mathlib

/-!
Two bases with a gap and at most one block in layer 3

For every positive N, consider a valid placement of N blocks with exactly two bases.
The distance between their centres is strictly between one and two.
The right base centre lies in [−1/2, 1/2], and layer 3 contains at most one block.
Assume the vector of pairs (1, centre), divided by the sum of all layer indices,
lies in the convex hull of a linearly independent set of at most 2N admissible
force and moment columns from the parent split. These use contact endpoints,
with the right base's table contact fixed at zero.
For every ε > 0 there is a balanced N-block stack with exactly one base and
overhang at least the given placement's overhang minus ε.

Scope
The touching and gap submissions use the same proof and are one piece of work.
This proof does not cover H2, which allows two or more blocks in layer 3.
It does not settle whether several base blocks can beat one in general.

Credit
The parent reduction supplies the endpoint columns and convex hull condition.
M. Paterson and U. Zwick, Overhang (2009), Section 2, explain how to replace
contact forces by resultants at the endpoints of a contact interval.
A. Zha, Q. Zhuang and Q. Chang, Exact Spinal Optima and Numerical Bounds for the
Single-Root Maximum Overhang Problem (2026, arXiv 2611.37113), Section 2.1,
describe the model used here at zero margin, including single-point contacts.
No priority is claimed.

Outline
Recover forces and moments from the convex combination and choose a rightmost block.
For layers 1 and 2, bound its reach and extend a one-block or three-block example.
For a higher block, cut below layer 3, where a single block carries the upper stack.
Use the right base's moment bound to control the reach lost in removing the lower layers.
Either extend the upper stack directly or support it on two blocks above one base.
Add blocks underneath as needed to reach exactly N blocks.
-/

namespace OMA.GapThirdLayer

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset

/-- A single-base stack on any finite type of labels, with forces `f` and moments `m` (force times contact point). -/
structure Pile (ι : Type) [Fintype ι] [DecidableEq ι] where
  x : ι → ℝ
  L : ι → ℕ
  f : ι → Option ι → ℝ
  m : ι → Option ι → ℝ
  low : ∀ i, 1 ≤ L i
  high : ∀ i, L i ≤ Fintype.card ι
  gap : ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i - x j|
  nonneg : ∀ i j, 0 ≤ f i j
  onTable : ∀ i, f i none ≠ 0 → L i = 1
  onBlock : ∀ i j, f i (some j) ≠ 0 → L i = L j + 1
  source : ∀ i j, |m i j - f i j * x i| ≤ f i j / 2
  table : ∀ i, m i none ≤ 0
  target : ∀ i j, |m i (some j) - f i (some j) * x j| ≤ f i (some j) / 2
  force : ∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i)
  moment : ∀ i, ∑ j, m i j = x i + ∑ k, m k (some i)
  base : ∃! i, L i = 1

/-- A single-base stack of `n` blocks has a right end at least `h`. -/
def Realized (n : ℕ) (h : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (s : Pile ι),
    Fintype.card ι = n ∧ ∃ i, h ≤ s.x i + 1 / 2

/-- Half the harmonic sum. -/
noncomputable def C (n : ℕ) : ℝ := ∑ k ∈ range n, (1 / 2 : ℝ) / ((k : ℝ) + 1)

-- Contact forces and the geometry of the lower layers.
section

variable {N : ℕ}

/-- Columns allowed by the parent, with the table endpoint of r fixed. -/
def Allowed (s : Stack N) (r : Fin N) (B : Finset (Fin N → ℝ × ℝ)) : Prop :=
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p)

def InHull (s : Stack N) (B : Finset (Fin N → ℝ × ℝ)) : Prop :=
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _)

structure Forces (s : Stack N) where
  valid : IsValidPlacement s
  f : Fin N → Option (Fin N) → ℝ
  p : Fin N → Option (Fin N) → ℝ
  nn : ∀ i j, 0 ≤ f i j
  edge : ∀ i j, f i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
    p i j ∈ supportInterval s.x (some i) ∧ p i j ∈ supportInterval s.x j
  force : ∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i)
  moment : ∀ i, ∑ j, f i j * p i j = s.x i + ∑ k, f k (some i) * p k (some i)

structure Bases (s : Stack N) (l r : Fin N) : Prop where
  only : ∀ i, s.layer i = 1 ↔ i = l ∨ i = r
  sep : s.x l + 1 ≤ s.x r
  bound : s.x r ≤ 1/2

def second (s : Stack N) := univ.filter fun i => s.layer i = 2

def upper (s : Stack N) := univ.filter fun i => 3 ≤ s.layer i

def Sole (s : Stack N) (w : Fin N) : Prop := ∀ i, s.layer i = 3 ↔ i = w

structure Front (s : Stack N) (c : Fin N) : Prop where
  row : c ∈ second s
  right : ∀ j ∈ second s, s.x j ≤ s.x c

structure Next (s : Stack N) (c k : Fin N) : Prop where
  row : k ∈ (second s).erase c
  right : ∀ j ∈ (second s).erase c, s.x j ≤ s.x k

variable {s : Stack N}

noncomputable def mass (d : Forces s) (i : Fin N) := ∑ j, d.f i j

noncomputable def mean (d : Forces s) (i : Fin N) :=
  (∑ j, d.f i j * d.p i j) / mass d i

/-- Translation making the outgoing mean of c equal to one. -/
noncomputable def edgeAt (d : Forces s) (c : Fin N) := 1 - mean d c

noncomputable def start (d : Forces s) (c : Fin N) := s.x c - 1/2 + edgeAt d c

/-- A single-base upper pile with fixed reaction at zero and marked base centre u. -/
def Crown (m : ℕ) (u h : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : Pile ι) (w : ι),
    Fintype.card ι = m ∧ p.L w = 1 ∧ p.x w = u ∧ p.f w none = m ∧
    p.m w none = 0 ∧ ∃ i, h ≤ p.x i + 1/2

/-- Two blocks above [0,1]. The left block takes its load at its right endpoint.
The old base at u now transmits m at mean Y. The table ends at Q. -/
structure Foot (m u Y Q : ℝ) where
  a : ℝ
  b : ℝ
  z : ℝ
  v : ℝ
  y : ℝ
  left : 0 ≤ z
  right : 0 ≤ v
  split : z + v = m
  moment : z * a + v * y = m * Y
  gap : a ≤ b
  srcL : |a - u| ≤ 1/2
  srcR : |y - u| ≤ 1/2
  tgtR : b ≤ y ∧ y ≤ b + 1
  sendL : 0 ≤ a - 1/2 + z * a ∧ a - 1/2 + z * a ≤ 1 + z
  sendR : 0 ≤ b + 1/2 + v * y ∧ b + 1/2 + v * y ≤ 1 + v
  table : 1/2 + (a - 1/2 + z * a) + (b + 1/2 + v * y) ≤ (m + 3) * Q

end

-- Recover the contact points and number the blocks.
section

private theorem point_in_block {f m x : ℝ} (hf : 0 < f) (hm : |m - f * x| ≤ f / 2) :
    m / f ∈ Set.Icc (x - 1 / 2) (x + 1 / 2) := by
  have h : |m / f - x| ≤ 1 / 2 := by
    rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, div_mul_eq_mul_div, one_mul]
    exact hm
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  exact ⟨sub_le_comm.mp hl, sub_le_iff_le_add'.mp hu⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Real division also gives the chosen point 0 on unused pairs.
theorem Pile.recover_moment (s : Pile ι) (i : ι) (j : Option ι) :
    s.f i j * (s.m i j / s.f i j) = s.m i j := by
  by_cases hf : s.f i j = 0
  · have h : |s.m i j| ≤ 0 := by simpa only [hf, zero_mul, sub_zero, zero_div] using s.source i j
    rw [hf, zero_mul, abs_eq_zero.mp (le_antisymm h (abs_nonneg _))]
  · exact mul_div_cancel₀ _ hf

/-- Read a pile as a balanced single-base stack in any numbering of its blocks. -/
theorem Pile.stack_of_equiv (s : Pile ι) {n : ℕ} (e : Fin n ≃ ι) :
    let t : Stack n := ⟨fun i => s.x (e i), fun i => s.L (e i)⟩
    IsBalanced t ∧ HasSingleBase t := by
  have hc : Fintype.card ι = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
  -- Both balance equations use the same two changes of index.
  have transfer (g : ι → Option ι → ℝ) (i : Fin n) (a : ℝ)
      (hg : ∑ j, g (e i) j = a + ∑ k, g k (some (e i))) :
      ∑ j, g (e i) (e.optionCongr j) = a + ∑ k, g (e k) (some (e i)) := by
    exact (e.optionCongr.sum_comp (g (e i))).trans
      (hg.trans (congrArg (a + ·) (e.sum_comp (fun k => g k (some (e i)))).symm))
  let F := fun i j => s.f (e i) (e.optionCongr j)
  let p := fun i j => s.m (e i) (e.optionCongr j) / F i j
  refine ⟨⟨⟨?_, ?_⟩, F, p, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => ⟨s.low (e i), (s.high (e i)).trans hc.le⟩
  · exact fun i j hij => s.gap (e i) (e j) (e.injective.ne hij)
  · exact fun i j => s.nonneg (e i) (e.optionCongr j)
  · intro i j hij
    have hf : 0 < s.f (e i) (e.optionCongr j) :=
      lt_of_le_of_ne (s.nonneg _ _) (Ne.symm hij)
    refine ⟨?_, point_in_block hf (s.source _ _), ?_⟩
    · cases j with
      | none => exact s.onTable (e i) hij
      | some k => exact s.onBlock (e i) (e k) hij
    · cases j with
      | none =>
        exact (div_le_iff₀ hf).mpr (by rw [zero_mul]; exact s.table (e i))
      | some k => exact point_in_block hf (s.target (e i) (e k))
  · exact fun i => transfer s.f i 1 (s.force (e i))
  · intro i
    simp only [p, F, s.recover_moment]
    exact transfer s.m i (s.x (e i)) (s.moment (e i))
  · obtain ⟨b, hb, hub⟩ := s.base
    refine ⟨e.symm b, ?_, ?_⟩
    · change s.L (e (e.symm b)) = 1
      rw [e.apply_symm_apply, hb]
    · intro i hi
      exact e.injective ((hub (e i) hi).trans (e.apply_symm_apply b).symm)

theorem to_stack {n : ℕ} (hn : 0 < n) {h : ℝ} (r : Realized n h) :
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ h ≤ overhang hn t := by
  obtain ⟨ι, instF, instD, s, hc, b, hb⟩ := r
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  let t : Stack n := ⟨fun i => s.x (e i), fun i => s.L (e i)⟩
  obtain ⟨hbal, hbase⟩ := s.stack_of_equiv e
  refine ⟨t, hbal, hbase, le_trans ?_ (Finset.le_sup' (fun i => t.x i + 1 / 2)
    (mem_univ (e.symm b)))⟩
  change h ≤ s.x (e (e.symm b)) + 1 / 2
  rw [e.apply_symm_apply]
  exact hb

end

-- Add a block beneath a pile.
section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- All forces between old blocks cancel in the sum of the vertical laws.
private theorem totalForce (p : Pile ι) :
    (∑ i, p.f i none) = (Fintype.card ι : ℝ) := by
  have h : (∑ i, ∑ j, p.f i j) = ∑ i, (1 + ∑ k, p.f k (some i)) :=
    sum_congr rfl fun i _ => p.force i
  simp only [Fintype.sum_option, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  rw [sum_comm] at h
  exact add_right_cancel h

-- A single shift moves every former table contact to the desired right end.
private theorem shift (p : Pile ι) (s : ℝ) :
    ∃ a : ℝ, s ≤ a ∧ ∀ i, p.m i none + a * p.f i none = s * p.f i none := by
  obtain ⟨b, _, hb⟩ := p.base
  refine ⟨s - p.m b none / p.f b none, (le_sub_self_iff s).2
    (div_nonpos_of_nonpos_of_nonneg (p.table b) (p.nonneg b none)), ?_⟩
  intro i
  by_cases hf : p.f i none = 0
  · have hm : p.m i none = 0 := by
      simpa only [hf, zero_mul, sub_zero, zero_div, abs_nonpos_iff] using p.source i none
    rw [hf, hm, mul_zero, mul_zero, add_zero]
  · have hi : i = b := hb i (p.onTable i hf)
    subst i
    rw [sub_mul, div_mul_cancel₀ _ hf, add_comm, sub_add_cancel]

private theorem translatedBound {m f x : ℝ} (a : ℝ) (h : |m - f * x| ≤ f / 2) :
    |m + a * f - f * (x + a)| ≤ f / 2 := by
  rw [mul_add, mul_comm f a, add_sub_add_right_eq_sub]
  exact h

private theorem baseBound {w s : ℝ} (hw : 0 ≤ w) (hs : s * (w + 1) = 1 / 2) :
    |0 - (w + 1) * (s - 1 / 2)| ≤ (w + 1) / 2 := by
  have e : 0 - (w + 1) * (s - 1 / 2) = w / 2 := by
    calc
      _ = w / 2 + (1 / 2 - s * (w + 1)) := by ring1
      _ = _ := by rw [hs, sub_self, add_zero]
  rw [e, abs_of_nonneg (div_nonneg hw zero_le_two)]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) zero_le_two

-- The inner none is the added bottom block. The outer none is the table.
private def liftRoute (t : ℝ) (g : ι → Option ι → ℝ) : Option ι → Option (Option ι) → ℝ
  | none, none => t
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => g i j

omit [DecidableEq ι] in
private theorem liftBalance (t : ℝ) (g : ι → Option ι → ℝ) (b : Option ι → ℝ)
    (fresh : t = b none + ∑ k, g k none)
    (old : ∀ i, ∑ j, g i j = b (some i) + ∑ k, g k (some i)) :
    ∀ i, ∑ j, liftRoute t g i j = b i + ∑ k, liftRoute t g k (some i) := by
  intro i
  rw [Fintype.sum_option, Fintype.sum_option (fun k => liftRoute t g k (some i))]
  cases i with
  | none => simpa only [liftRoute, sum_const_zero, add_zero, zero_add] using fresh
  | some i => simpa only [liftRoute, zero_add] using old i

private theorem translatedMoment (p : Pile ι) (a : ℝ) (i : ι) :
    (∑ j, (p.m i j + a * p.f i j)) =
      p.x i + a + ∑ k, (p.m k (some i) + a * p.f k (some i)) := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, p.moment, p.force]
  ring1

private noncomputable def liftPile (p : Pile ι) (s a : ℝ)
    (hs : s * ((Fintype.card ι : ℝ) + 1) = 1 / 2)
    (ha : ∀ i, p.m i none + a * p.f i none = s * p.f i none) :
    Pile (Option ι) where
  x := fun i => i.elim (s - 1 / 2) (fun k => p.x k + a)
  L := fun i => i.elim 1 (fun k => p.L k + 1)
  f := liftRoute ((Fintype.card ι : ℝ) + 1) p.f
  m := liftRoute 0 (fun i j => p.m i j + a * p.f i j)
  low := by
    rintro (_ | i)
    · exact le_rfl
    · exact Nat.succ_le_succ (Nat.zero_le _)
  high := by
    rw [Fintype.card_option]
    rintro (_ | i)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (p.high i)
  gap := by
    rintro (_ | i) (_ | j) hne he
    · exact (hne rfl).elim
    · exact (Nat.ne_of_gt (p.low j) (Nat.succ.inj he.symm)).elim
    · exact (Nat.ne_of_gt (p.low i) (Nat.succ.inj he)).elim
    · change 1 ≤ |p.x i + a - (p.x j + a)|
      rw [add_sub_add_right_eq_sub]
      exact p.gap i j (fun h => hne (congrArg some h)) (Nat.succ.inj he)
  nonneg := by
    rintro (_ | i) (_ | j)
    · exact add_nonneg (Nat.cast_nonneg _) zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact p.nonneg i j
  onTable := by
    rintro (_ | i) hf
    · rfl
    · exact (hf rfl).elim
  onBlock := by
    rintro (_ | i) (_ | j) hf
    · exact (hf rfl).elim
    · exact (hf rfl).elim
    · exact congrArg Nat.succ (p.onTable i hf)
    · exact congrArg Nat.succ (p.onBlock i j hf)
  source := by
    rintro (_ | i) (_ | j)
    · exact baseBound (Nat.cast_nonneg _) hs
    · simp [liftRoute]
    · simp [liftRoute]
    · exact translatedBound a (p.source i j)
  table := by
    rintro (_ | i) <;> exact le_rfl
  target := by
    rintro (_ | i) j
    · simp [liftRoute]
    · cases j with
      | none =>
        change |p.m i none + a * p.f i none - p.f i none * (s - 1 / 2)| ≤ p.f i none / 2
        rw [ha, show s * p.f i none - p.f i none * (s - 1 / 2) = p.f i none / 2 by ring1,
          abs_of_nonneg (div_nonneg (p.nonneg i none) zero_le_two)]
      | some j => exact translatedBound a (p.target i j)
  force := by
    refine liftBalance _ p.f (fun _ => 1) ?_ p.force
    rw [totalForce, add_comm]
  moment := by
    refine liftBalance 0 (fun i j => p.m i j + a * p.f i j)
      (fun i => i.elim (s - 1 / 2) (fun k => p.x k + a)) ?_ (translatedMoment p a)
    change 0 = s - 1 / 2 + ∑ k, (p.m k none + a * p.f k none)
    simp_rw [ha]
    rw [← mul_sum, totalForce]
    calc
      0 = s * ((Fintype.card ι : ℝ) + 1) - 1 / 2 := (sub_eq_zero.mpr hs).symm
      _ = _ := by ring1
  base := by
    refine ⟨none, rfl, ?_⟩
    rintro (_ | i) he
    · rfl
    · exact (Nat.ne_of_gt (p.low i) (Nat.succ.inj he)).elim

private theorem extendOne {n : ℕ} {h : ℝ} (r : Realized n h) :
    Realized (n + 1) (h + (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by
  obtain ⟨ι, fi, de, p, rfl, i, hi⟩ := r
  let s := (1 / 2 : ℝ) / ((Fintype.card ι : ℝ) + 1)
  have hs : s * ((Fintype.card ι : ℝ) + 1) = 1 / 2 :=
    div_mul_cancel₀ _ (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  obtain ⟨a, hsa, ha⟩ := shift p s
  refine ⟨Option ι, inferInstance, inferInstance, liftPile p s a hs ha,
    Fintype.card_option, some i, ?_⟩
  change h + s ≤ p.x i + a + 1 / 2
  rw [add_right_comm (p.x i) a]
  exact add_le_add hi hsa

end

theorem extend {a n : ℕ} {h : ℝ} (r : Realized a h) (hle : a ≤ n) :
    Realized n (h + (C n - C a)) := by
  induction n, hle using Nat.le_induction with
  | base => simpa only [sub_self, add_zero] using r
  | succ n _ ih =>
    have hc : C (n + 1) = C n + (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      rw [C, C, sum_range_succ]
    rw [hc, add_sub_right_comm, ← add_assoc]
    exact extendOne ih

theorem pe_weaken {n : ℕ} {x y : ℝ} (r : Realized n y) (h : x ≤ y) : Realized n x := by
  obtain ⟨ι, f, e, s, hc, i, hi⟩ := r
  exact ⟨ι, f, e, s, hc, i, h.trans hi⟩

theorem pe_C_succ (k : ℕ) : C (k + 1) = C k + (1 / 2 : ℝ) / ((k : ℝ) + 1) :=
  Finset.sum_range_succ _ _

theorem pe_C_mono {b n : ℕ} (h : b ≤ n) : C b ≤ C n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pe_C_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

-- Recover balance from the endpoint columns and construct two small examples.
section

variable {N : ℕ} {s : Stack N} {r : Fin N}

private noncomputable def paSign (i : Fin N) (j : Option (Fin N)) (k : Fin N) : ℝ :=
  (if i = k then 1 else 0) - (if j = some k then 1 else 0)

private theorem pa_column (hr : s.x r ≤ 1/2) {B : Finset (Fin N → ℝ × ℝ)}
    (ok : Allowed s r B) (v : Fin N → ℝ × ℝ) (hv : v ∈ B) :
    ∃ i j p, (∀ k, v k = (paSign i j k, paSign i j k * p)) ∧
      s.layer i = supportLayer s.layer j + 1 ∧
      p ∈ supportInterval s.x (some i) ∧ p ∈ supportInterval s.x j := by
  have between {l u z : ℝ} (le : l ≤ u) (h : z = l ∨ z = u) : l ≤ z ∧ z ≤ u := by
    rcases h with rfl | rfl
    · exact ⟨le_rfl, le⟩
    · exact ⟨le, le_rfl⟩
  obtain ⟨i,j,p,adj,le,h,eq⟩ := ok v hv
  obtain ⟨lo,hi⟩ := between le h
  refine ⟨i,j,p,fun k => congrFun eq k,adj,?_⟩
  cases j with
  | none =>
    change (if i = r then 0 else s.x i - 1/2) ≤ p at lo
    change p ≤ min (s.x i + 1/2) 0 at hi
    refine ⟨⟨?_,(le_min_iff.mp hi).1⟩,(le_min_iff.mp hi).2⟩
    split at lo
    · subst i
      exact (sub_nonpos.mpr hr).trans lo
    · exact lo
  | some j =>
    change max (s.x i - 1/2) (s.x j - 1/2) ≤ p at lo
    change p ≤ min (s.x i + 1/2) (s.x j + 1/2) at hi
    obtain ⟨li,lj⟩ := max_le_iff.mp lo
    obtain ⟨ui,uj⟩ := le_min_iff.mp hi
    exact ⟨⟨li,ui⟩,⟨lj,uj⟩⟩

variable {ι : Type} [Fintype ι]

-- Only positive weights need a contact. Their mean lies in the intersection.
private theorem pa_average (i : Fin N) (j : Option (Fin N)) (w p : ι → ℝ)
    (nn : ∀ e, 0 ≤ w e)
    (edge : ∀ e, w e ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      p e ∈ supportInterval s.x (some i) ∧ p e ∈ supportInterval s.x j) :
    let F := ∑ e, w e
    let M := ∑ e, w e * p e
    F * (M / F) = M ∧ (F ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      M / F ∈ supportInterval s.x (some i) ∧ M / F ∈ supportInterval s.x j) := by
  intro F M
  by_cases hz : F = 0
  · refine ⟨?_, fun ne => (ne hz).elim⟩
    rw [hz, zero_mul]
    symm
    apply sum_eq_zero
    intro e he
    rw [(sum_eq_zero_iff_of_nonneg (fun e _ => nn e)).mp hz e he, zero_mul]
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hz
  refine ⟨mul_div_cancel₀ _ hz, fun _ => ⟨(edge e he).1, ?_⟩⟩
  let t := univ.filter fun e => w e ≠ 0
  have hf : ∑ e ∈ t, w e = F := sum_filter_of_ne fun _ _ ne => ne
  have hm : ∑ e ∈ t, w e * p e = M :=
    sum_filter_of_ne fun e _ ne h => ne (by rw [h, zero_mul])
  have pos : 0 < ∑ e ∈ t, w e := by
    rw [hf]
    exact lt_of_le_of_ne (sum_nonneg fun e _ => nn e) (Ne.symm hz)
  have hc (b : Option (Fin N)) : Convex ℝ (supportInterval s.x b) := by
    cases b with
    | none => exact convex_Iic _
    | some k => exact convex_Icc _ _
  have avg : t.centerMass w p = M / F := by
    simp only [centerMass, smul_eq_mul, hf, hm, div_eq_inv_mul]
  rw [← avg]
  exact ((hc (some i)).inter (hc j)).centerMass_mem (fun u _ => nn u) pos
    (fun u hu => (edge u (mem_filter.mp hu).2).2)

private noncomputable def paPart (a : Fin N) (b : Option (Fin N)) (g : ℝ)
    (i : Fin N) (j : Option (Fin N)) : ℝ :=
  if a = i ∧ b = j then g else 0

-- The same identity gives the force law at x = 1 and the moment law at x = p.
private theorem pa_net (a : ι → Fin N) (b : ι → Option (Fin N)) (g x : ι → ℝ) (k : Fin N) :
    (∑ j, ∑ e, paPart (a e) (b e) (g e) k j * x e) -
      (∑ i, ∑ e, paPart (a e) (b e) (g e) i (some k) * x e) =
    ∑ e, g e * (paSign (a e) (b e) k * x e) := by
  rw [sum_comm, sum_comm (f := fun i e => paPart (a e) (b e) (g e) i (some k) * x e),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : a e = k <;> by_cases hb : b e = some k <;>
    simp [paPart, paSign, ha, hb, ite_mul]

private theorem pa_assemble (valid : IsValidPlacement s)
    (a : ι → Fin N) (b : ι → Option (Fin N)) (p g : ι → ℝ) (v : ι → Fin N → ℝ × ℝ)
    (nn : ∀ e, 0 ≤ g e)
    (col : ∀ e k, v e k = (paSign (a e) (b e) k, paSign (a e) (b e) k * p e))
    (edge : ∀ e, s.layer (a e) = supportLayer s.layer (b e) + 1 ∧
      p e ∈ supportInterval s.x (some (a e)) ∧ p e ∈ supportInterval s.x (b e))
    (eq : ∑ e, g e • v e = fun k => ((1 : ℝ), s.x k)) : Nonempty (Forces s) := by
  let G := fun i j e => paPart (a e) (b e) (g e) i j
  let F := fun i j => ∑ e, G i j e
  let P := fun i j => (∑ e, G i j e * p e) / F i j
  have nonneg (i j e) : 0 ≤ G i j e := by
    unfold G paPart
    split
    · exact nn e
    · exact le_rfl
  have used (i j e) (ne : G i j e ≠ 0) : s.layer i = supportLayer s.layer j + 1 ∧
      p e ∈ supportInterval s.x (some i) ∧ p e ∈ supportInterval s.x j := by
    have h : a e = i ∧ b e = j := by
      by_contra bad
      exact ne (if_neg bad)
    rw [← h.1, ← h.2]
    exact edge e
  have pair (i j) := pa_average i j (G i j) p (nonneg i j) (used i j)
  refine ⟨⟨valid,F,P,fun i j => sum_nonneg fun e _ => nonneg i j e,
    fun i j => (pair i j).2,?_,?_⟩⟩
  · intro k
    have h := congrArg (fun u : Fin N → ℝ × ℝ => (u k).1) eq
    simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst,
      smul_eq_mul, col] at h
    have law := pa_net a b g (fun _ => 1) k
    simp only [mul_one] at law
    exact sub_eq_iff_eq_add.mp (law.trans h)
  · intro k
    have h := congrArg (fun u : Fin N → ℝ × ℝ => (u k).2) eq
    simp only [Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd,
      smul_eq_mul, col] at h
    have moment (i j) : F i j * P i j = ∑ e, G i j e * p e := (pair i j).1
    simp only [moment]
    exact sub_eq_iff_eq_add.mp ((pa_net a b g p k).trans h)

theorem decode (hN : 0 < N) (valid : IsValidPlacement s)
    (hr : s.x r ∈ Set.Icc (-(1/2)) (1/2))
    {B : Finset (Fin N → ℝ × ℝ)} (ok : Allowed s r B) (mem : InHull s B) :
    Nonempty (Forces s) := by
  let T := ∑ i, (s.layer i : ℝ)
  have pos : 0 < T := sum_pos' (fun _ _ => Nat.cast_nonneg _)
    ⟨⟨0,hN⟩, mem_univ _, Nat.cast_pos.mpr (valid.1 _).1⟩
  unfold InHull at mem
  obtain ⟨I,fi,w,v,nn,_,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp mem
  choose a b p desc using fun e => pa_column hr.2 ok (v e) (hv e)
  refine pa_assemble valid a b p (fun e => T * w e) v (fun e => mul_nonneg pos.le (nn e))
    (fun e => (desc e).1) (fun e => (desc e).2) ?_
  simp only [mul_smul, ← Finset.smul_sum, eq]
  exact smul_inv_smul₀ pos.ne' _

private noncomputable def paOne : Pile Unit where
  x := fun _ => 0
  L := fun _ => 1
  f := fun _ j => j.elim 1 (fun _ => 0)
  m := fun _ _ => 0
  low := fun _ => le_rfl
  high := by simp
  gap := fun i j h => (h (Subsingleton.elim i j)).elim
  nonneg := by rintro _ (_ | _) <;> simp
  onTable := fun _ _ => rfl
  onBlock := fun _ _ h => (h rfl).elim
  source := by rintro _ (_ | _) <;> norm_num
  table := fun _ => le_rfl
  target := by simp
  force := by simp
  moment := by simp
  base := ⟨(),rfl,fun i _ => Subsingleton.elim i ()⟩

-- The base has label none. The upper blocks have labels some none and some (some ()).
private noncomputable def paSeedX : Option (Option Unit) → ℝ
  | none => 0
  | some none => -(1/2)
  | some (some _) => 1/2

private noncomputable def paSeedF : Option (Option Unit) → Option (Option (Option Unit)) → ℝ
  | none, none => 3
  | some _, some none => 1
  | _, _ => 0

private theorem paSeedNN : ∀ i j, 0 ≤ paSeedF i j := by
  rintro (_ | i) (_ | (_ | j)) <;> norm_num [paSeedF]

private noncomputable def paThree : Pile (Option (Option Unit)) where
  x := paSeedX
  L := fun i => i.elim 1 (fun _ => 2)
  f := paSeedF
  m := fun i j => paSeedF i j * paSeedX i
  low := by rintro (_ | i) <;> norm_num
  high := by rintro (_ | i) <;> norm_num
  gap := by
    rintro (_ | (_ | ⟨⟩)) (_ | (_ | ⟨⟩)) <;> norm_num [paSeedX]
  nonneg := paSeedNN
  onTable := by rintro (_ | i) <;> simp [paSeedF]
  onBlock := by rintro (_ | i) (_ | j) <;> simp [paSeedF]
  source := by
    intro i j
    rw [sub_self, abs_zero]
    exact div_nonneg (paSeedNN i j) zero_le_two
  table := by rintro (_ | i) <;> simp [paSeedF, paSeedX]
  target := by
    rintro (_ | (_ | i)) (_ | j) <;> norm_num [paSeedF, paSeedX]
  force := by
    rintro (_ | i) <;> norm_num [Fintype.sum_option, Fintype.sum_unique, paSeedF]
  moment := by
    rintro (_ | (_ | i)) <;>
      norm_num [Fintype.sum_option, Fintype.sum_unique, paSeedF, paSeedX]
  base := by
    refine ⟨none,rfl,?_⟩
    rintro (_ | i) <;> simp

theorem small_seeds : Realized 1 (1/2) ∧ Realized 3 1 := by
  constructor
  · refine ⟨Unit, inferInstance, inferInstance, paOne, Fintype.card_unit, (), ?_⟩
    change (1 : ℝ)/2 ≤ 0 + 1/2
    rw [zero_add]
  · refine ⟨Option (Option Unit), inferInstance, inferInstance, paThree, by simp,
      some (some ()), ?_⟩
    change (1 : ℝ) ≤ 1/2 + 1/2
    norm_num

end

-- Restrict the stack to layers three and above.
section

variable {N : ℕ} {s : Stack N} {w : Fin N}

private theorem pbLayer (i : upper s) : 3 ≤ s.layer i.val :=
  (mem_filter.mp i.property).2

-- Keep internal entries. Only the former third layer sends anything to the table.
private def pbCut (s : Stack N) (w : Fin N) (t : ℝ) (g : Fin N → Option (Fin N) → ℝ)
    (i : upper s) (j : Option (upper s)) : ℝ :=
  j.elim (if i.val = w then t else 0) (fun k => g i.val (some k.val))

private theorem pbSum (g : Fin N → ℝ) (hg : ∀ k, g k ≠ 0 → 3 ≤ s.layer k) :
    (∑ k : upper s, g k.val) = ∑ k, g k := by
  rw [sum_coe_sort (upper s) g]
  exact sum_filter_of_ne fun k _ => hg k

-- Force and translated moment have the same balance law after restriction.
private theorem pbBalance (hw : Sole s w) (t : ℝ) (g : Fin N → Option (Fin N) → ℝ)
    (b : Fin N → ℝ) (adj : ∀ i j, g i j ≠ 0 → s.layer i = supportLayer s.layer j + 1)
    (total : ∑ j, g w j = t)
    (law : ∀ i, ∑ j, g i j = b i + ∑ k, g k (some i)) (i : upper s) :
    ∑ j, pbCut s w t g i j = b i.val + ∑ k, pbCut s w t g k (some i) := by
  have hi := pbLayer i
  have incoming : (∑ k : upper s, g k.val (some i.val)) = ∑ k, g k (some i.val) := by
    apply pbSum (fun k => g k (some i.val))
    intro k nz
    have : s.layer k = s.layer i.val + 1 := adj k _ nz
    omega
  rw [Fintype.sum_option]
  change (if i.val = w then t else 0) + (∑ j : upper s, g i.val (some j.val)) =
    b i.val + ∑ k : upper s, g k.val (some i.val)
  rw [incoming, ← law]
  by_cases h : i.val = w
  · rw [if_pos h, h, total]
    suffices (∑ j : upper s, g w (some j.val)) = 0 by rw [this, add_zero]
    apply sum_eq_zero
    intro j _
    by_contra nz
    have e : s.layer w = s.layer j.val + 1 := adj w _ nz
    have hw3 := (hw w).mpr rfl
    have hj := pbLayer j
    omega
  · have above : s.layer i.val ≠ 3 := mt (hw i.val).mp h
    have ht : g i.val none = 0 := by
      by_contra nz
      have : s.layer i.val = 0 + 1 := adj i.val _ nz
      omega
    rw [if_neg h, Fintype.sum_option (g i.val), ht, zero_add, zero_add]
    apply pbSum (fun j => g i.val (some j))
    intro j nz
    have : s.layer i.val = s.layer j + 1 := adj _ _ nz
    omega

private theorem pbMoment (d : Forces s) (D : ℝ) (i : Fin N) :
    (∑ j, d.f i j * (d.p i j - D)) =
      s.x i - D + ∑ k, d.f k (some i) * (d.p k (some i) - D) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, d.moment, d.force]
  ring

private theorem pbMean (d : Forces s) (w : Fin N) :
    (∑ j, d.f w j * (d.p w j - mean d w)) = 0 := by
  have pos : 0 < mass d w := by
    rw [mass, d.force]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => d.nn _ _)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  change (∑ j, d.f w j * d.p w j) - mass d w * mean d w = 0
  rw [mean, mul_div_cancel₀ _ pos.ne', sub_self]

private theorem pbDeviation {f p x : ℝ} (D : ℝ) (nn : 0 ≤ f)
    (hp : f ≠ 0 → p ∈ Set.Icc (x - 1/2) (x + 1/2)) :
    |f * (p - D) - f * (x - D)| ≤ f / 2 := by
  by_cases h : f = 0
  · simp [h]
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg nn, ← mul_one_div]
  obtain ⟨lo, hi⟩ := hp h
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) nn

private theorem pbTable (d : Forces s) (w : Fin N) :
    |0 - mass d w * (s.x w - mean d w)| ≤ mass d w / 2 := by
  have halves : mass d w / 2 = ∑ j, d.f w j / 2 := by
    simp only [mass, div_eq_mul_inv, sum_mul]
  rw [halves, ← pbMean d w, mass, sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ =>
    pbDeviation _ (d.nn w j) (fun nz => (d.edge w j nz).2.1)

private theorem pbHigh
    (path : ∀ i : Fin N, ∀ j, 1 ≤ j → j ≤ s.layer i → ∃ u, s.layer u = j)
    (i : upper s) : s.layer i.val - 2 ≤ Fintype.card (upper s) := by
  have sub : range (s.layer i.val - 2) ⊆ (upper s).image (fun k => s.layer k - 3) := by
    intro t ht
    have h := mem_range.mp ht
    obtain ⟨k, hk⟩ := path i.val (t+3) (by omega) (by omega)
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by omega⟩, by omega⟩
  rw [Fintype.card_coe, ← card_range (s.layer i.val - 2)]
  exact (card_le_card sub).trans card_image_le

private noncomputable def pbPile (d : Forces s) (hw : Sole s w)
    (path : ∀ i : Fin N, ∀ j, 1 ≤ j → j ≤ s.layer i → ∃ u, s.layer u = j) :
    Pile (upper s) where
  x := fun i => s.x i.val - mean d w
  L := fun i => s.layer i.val - 2
  f := pbCut s w (mass d w) d.f
  m := pbCut s w 0 (fun i j => d.f i j * (d.p i j - mean d w))
  low := by
    intro i
    have := pbLayer i
    omega
  high := pbHigh path
  gap := by
    intro i j ne e
    rw [sub_sub_sub_cancel_right]
    have hi := pbLayer i
    have hj := pbLayer j
    exact d.valid.2 i.val j.val (fun h => ne (Subtype.ext h)) (by omega)
  nonneg := by
    rintro i (_ | j)
    · change 0 ≤ if i.val = w then mass d w else 0
      split
      · exact sum_nonneg fun _ _ => d.nn _ _
      · exact le_rfl
    · exact d.nn i.val (some j.val)
  onTable := by
    intro i nz
    by_cases h : i.val = w
    · rw [(hw i.val).mpr h]
    · exact (nz (by simp [pbCut, h])).elim
  onBlock := by
    intro i j nz
    have e : s.layer i.val = s.layer j.val + 1 := (d.edge i.val (some j.val) nz).1
    have := pbLayer j
    omega
  source := by
    rintro i (_ | j)
    · by_cases h : i.val = w
      · simpa only [pbCut, Option.elim, h, if_true] using pbTable d w
      · simp [pbCut, h]
    · exact pbDeviation _ (d.nn i.val (some j.val)) (fun nz => (d.edge _ _ nz).2.1)
  table := by
    intro i
    simp [pbCut]
  target := by
    intro i j
    exact pbDeviation _ (d.nn i.val (some j.val)) (fun nz => (d.edge _ _ nz).2.2)
  force := pbBalance hw (mass d w) d.f (fun _ => 1)
    (fun i j nz => (d.edge i j nz).1) rfl d.force
  moment := pbBalance hw 0 (fun i j => d.f i j * (d.p i j - mean d w))
    (fun i => s.x i - mean d w) (fun i j nz =>
      (d.edge i j (left_ne_zero_of_mul nz)).1) (pbMean d w) (pbMoment d _)
  base := by
    have h3 := (hw w).mpr rfl
    refine ⟨⟨w, mem_filter.mpr ⟨mem_univ _, h3.ge⟩⟩, ?_, ?_⟩
    · change s.layer w - 2 = 1
      rw [h3]
    · intro i hi
      exact Subtype.ext ((hw i.val).mp (by omega))

theorem take_upper (d : Forces s) (hw : Sole s w)
    (wt : mass d w = ((upper s).card : ℝ))
    (path : ∀ i : Fin N, ∀ j, 1 ≤ j → j ≤ s.layer i → ∃ u, s.layer u = j)
    (i : Fin N) (hi : 3 ≤ s.layer i) :
    Crown (upper s).card (s.x w - mean d w) (s.x i + 1/2 - mean d w) := by
  have h3 := (hw w).mpr rfl
  let b : upper s := ⟨w, mem_filter.mpr ⟨mem_univ _, h3.ge⟩⟩
  refine ⟨↥(upper s), inferInstance, inferInstance, pbPile d hw path, b,
    Fintype.card_coe _, ?_, rfl, ?_, ?_, ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, ?_⟩
  · change s.layer w - 2 = 1
    rw [h3]
  · change (if w = w then mass d w else 0) = _
    rw [if_pos rfl, wt]
  · change (if w = w then (0 : ℝ) else 0) = _
    rw [if_pos rfl]
  · change s.x i + 1/2 - mean d w ≤ s.x i - mean d w + 1/2
    exact le_of_eq (by ring)

end

-- Place a pile on two blocks supported by one base.
section

private abbrev Block (ι : Type) := Option (Option (Option ι))

-- In order, the bottom block, left and right blocks, and the old pile.
private def row {ι α : Type} (b l r : α) (g : ι → α) : Block ι → α
  | none => b
  | some none => l
  | some (some none) => r
  | some (some (some i)) => g i

private theorem moveLaw {ι : Type} [Fintype ι] (x : ι → ℝ)
    (f g : ι → Option ι → ℝ) (a : ℝ)
    (hf : ∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i))
    (hg : ∀ i, ∑ j, g i j = x i + ∑ k, g k (some i)) (i : ι) :
    (∑ j, (g i j + a * f i j)) =
      x i + a + ∑ k, (g k (some i) + a * f k (some i)) := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hg, hf]
  ring1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Route both the forces and the moments through the same five contacts.
private def route (w : ι) (t l r z v : ℝ) (g : ι → Option ι → ℝ) :
    Block ι → Option (Block ι) → ℝ
  | none, none => t
  | some none, some none => l
  | some (some none), some none => r
  | some (some (some i)), some (some none) => if i = w then z else 0
  | some (some (some i)), some (some (some none)) => if i = w then v else 0
  | some (some (some i)), some (some (some (some j))) => g i (some j)
  | _, _ => 0

private theorem balance (w : ι) (t l r z v : ℝ) (g : ι → Option ι → ℝ)
    (x : Block ι → ℝ)
    (bottom : t = x none + (l + r))
    (left : l = x (some none) + z) (right : r = x (some (some none)) + v)
    (split : ∀ i, g i none = if i = w then z + v else 0)
    (old : ∀ i, ∑ j, g i j = x (some (some (some i))) + ∑ k, g k (some i)) :
    ∀ i, ∑ j, route w t l r z v g i j = x i + ∑ k, route w t l r z v g k (some i) := by
  rintro (_ | (_ | (_ | i)))
  · simpa only [Fintype.sum_option, route, sum_const_zero, add_zero, zero_add] using bottom
  · simpa only [Fintype.sum_option, route, sum_const_zero, add_zero, zero_add,
      sum_ite_eq', mem_univ, if_true] using left
  · simpa only [Fintype.sum_option, route, sum_const_zero, add_zero, zero_add,
      sum_ite_eq', mem_univ, if_true] using right
  · have e := old i
    rw [Fintype.sum_option, split] at e
    simp only [Fintype.sum_option, route, zero_add, ← add_assoc]
    by_cases h : i = w
    · simpa only [if_pos h] using e
    · simpa only [if_neg h, zero_add] using e

private theorem unused (p : Pile ι) {w : ι} (hw : p.L w = 1) {i : ι} (hi : i ≠ w) :
    p.f i none = 0 ∧ p.m i none = 0 := by
  have hf : p.f i none = 0 := by
    by_contra ne
    exact hi (p.base.unique (p.onTable i ne) hw)
  refine ⟨hf, ?_⟩
  simpa only [hf, zero_mul, sub_zero, zero_div, abs_nonpos_iff] using p.source i none

variable {m u Y Q : ℝ}

private def layer (p : Pile ι) := row 1 2 2 (fun i => p.L i + 2)

private noncomputable def center (p : Pile ι) (d : Foot m u Y Q) :=
  row (1/2) (d.a - 1/2) (d.b + 1/2) (fun i => p.x i + Y)

private noncomputable def force (p : Pile ι) (w : ι) (d : Foot m u Y Q) :=
  route w (m+3) (1+d.z) (1+d.v) d.z d.v p.f

private noncomputable def moment (p : Pile ι) (w : ι) (d : Foot m u Y Q) :=
  let l := d.a - 1/2 + d.z * d.a
  let r := d.b + 1/2 + d.v * d.y
  route w (1/2 + (l + r)) l r (d.z * d.a) (d.v * d.y)
    (fun i j => p.m i j + Y * p.f i j)

private theorem forceLaw (p : Pile ι) (w : ι) (d : Foot m u Y Q)
    (hw : p.L w = 1) (hf : p.f w none = m) :
    ∀ i, ∑ j, force p w d i j = 1 + ∑ k, force p w d k (some i) := by
  refine balance w (m+3) (1+d.z) (1+d.v) d.z d.v p.f (fun _ => 1) ?_ rfl rfl ?_ p.force
  · linarith only [d.split]
  · intro i
    split
    · subst i
      exact hf.trans d.split.symm
    · exact (unused p hw (by assumption)).1

private theorem momentLaw (p : Pile ι) (w : ι) (d : Foot m u Y Q)
    (hw : p.L w = 1) (hf : p.f w none = m) (hm : p.m w none = 0) :
    ∀ i, ∑ j, moment p w d i j = center p d i + ∑ k, moment p w d k (some i) := by
  unfold moment
  refine balance w _ _ _ _ _ (fun i j => p.m i j + Y * p.f i j) (center p d)
    rfl rfl rfl ?_ (moveLaw p.x p.f p.m Y p.force p.moment)
  intro i
  split
  · subst i
    rw [hm, hf, zero_add, mul_comm, d.moment]
  · rename_i h
    obtain ⟨f0, m0⟩ := unused p hw h
    rw [m0, f0, mul_zero, add_zero]

private theorem point {z a x : ℝ} (hz : 0 ≤ z) (ha : |a - x| ≤ 1/2) :
    |z * a - z * x| ≤ z / 2 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hz]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ha hz

private theorem loaded {z a x : ℝ} (hz : 0 ≤ z) (ha : |a - x| ≤ 1/2) :
    |x + z * a - (1+z) * x| ≤ (1+z) / 2 := by
  rw [add_mul, one_mul, add_sub_add_left_eq_sub]
  exact (point hz ha).trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) zero_le_two)

private theorem bottomBound {f g : ℝ} (h : 0 ≤ g ∧ g ≤ f) :
    |g - f * (1/2)| ≤ f / 2 := by
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

private structure Edge (i j : ℕ) (x y f g : ℝ) : Prop where
  nn : 0 ≤ f
  adj : f ≠ 0 → i = j + 1
  src : |g - f * x| ≤ f / 2
  tgt : |g - f * y| ≤ f / 2

private theorem zeroEdge {i j : ℕ} {x y : ℝ} : Edge i j x y 0 0 :=
  ⟨le_rfl, fun h => (h rfl).elim, by simp, by simp⟩

-- For the table slot the second bound just repeats the bottom source bound.
private theorem edges (p : Pile ι) (w : ι) (d : Foot m u Y Q)
    (hw : p.L w = 1) (hx : p.x w = u-Y) :
    ∀ i (j : Option (Block ι)), Edge (layer p i) (j.elim 0 (layer p))
      (center p d i) (j.elim (1/2) (center p d)) (force p w d i j) (moment p w d i j) := by
  have ha : |d.a - (d.a - 1/2)| ≤ 1/2 := by rw [sub_sub_cancel]; norm_num
  have hy : |d.y - (d.b + 1/2)| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith only [d.tgtR.1], by linarith only [d.tgtR.2]⟩
  rintro (_ | (_ | (_ | i))) (_ | (_ | (_ | (_ | j)))) <;> try exact zeroEdge
  · have h : 0 ≤ 1/2 + ((d.a - 1/2 + d.z*d.a) + (d.b + 1/2 + d.v*d.y)) ∧
        1/2 + ((d.a - 1/2 + d.z*d.a) + (d.b + 1/2 + d.v*d.y)) ≤ m+3 :=
      ⟨by linarith only [d.sendL.1, d.sendR.1],
       by linarith only [d.sendL.2, d.sendR.2, d.split]⟩
    exact ⟨h.1.trans h.2, fun _ => rfl, bottomBound h, bottomBound h⟩
  · exact ⟨add_nonneg zero_le_one d.left, fun _ => rfl, loaded d.left ha, bottomBound d.sendL⟩
  · exact ⟨add_nonneg zero_le_one d.right, fun _ => rfl, loaded d.right hy, bottomBound d.sendR⟩
  · simp only [force, moment, route]
    split
    · subst i
      have h : |d.a - (p.x w + Y)| ≤ 1/2 := by rw [hx, sub_add_cancel]; exact d.srcL
      exact ⟨d.left, fun _ => congrArg (fun n => n + 2) hw, point d.left h, point d.left ha⟩
    · exact zeroEdge
  · simp only [force, moment, route]
    split
    · subst i
      have h : |d.y - (p.x w + Y)| ≤ 1/2 := by rw [hx, sub_add_cancel]; exact d.srcR
      exact ⟨d.right, fun _ => congrArg (fun n => n + 2) hw, point d.right h, point d.right hy⟩
    · exact zeroEdge
  · exact ⟨p.nonneg i (some j), fun h => congrArg (fun n => n + 2) (p.onBlock i j h),
      translatedBound Y (p.source i (some j)), translatedBound Y (p.target i j)⟩

private theorem separated (p : Pile ι) (d : Foot m u Y Q) :
    ∀ i j, i ≠ j → layer p i = layer p j → 1 ≤ |center p d i - center p d j| := by
  have old (i : ι) : 2 < p.L i + 2 := by have := p.low i; omega
  have sep : 1 ≤ |(d.a - 1/2) - (d.b + 1/2)| :=
    le_abs.mpr (Or.inr (by linarith only [d.gap]))
  rintro (_ | (_ | (_ | i))) (_ | (_ | (_ | j))) ne e
    <;> simp only [layer, row] at e
  all_goals try exact (ne rfl).elim
  all_goals try exact ((old _).ne e).elim
  all_goals try exact ((old _).ne' e).elim
  all_goals try omega
  · exact sep
  · rw [abs_sub_comm]
    exact sep
  · change 1 ≤ |p.x i + Y - (p.x j + Y)|
    rw [add_sub_add_right_eq_sub]
    exact p.gap i j (fun eq => ne (by rw [eq])) (Nat.add_right_cancel e)

private noncomputable def pile (p : Pile ι) (w : ι) (d : Foot m u Y Q)
    (hw : p.L w = 1) (hx : p.x w = u-Y) (hf : p.f w none = m) (hm : p.m w none = 0) :
    Pile (Block ι) where
  x := fun i => center p d i + -Q
  L := layer p
  f := force p w d
  m := fun i j => moment p w d i j + -Q * force p w d i j
  low := by
    rintro (_ | (_ | (_ | i))) <;> simp only [layer, row] <;> omega
  high := by
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_option]
    rintro (_ | (_ | (_ | i))) <;> simp only [layer, row] <;> try omega
    have := p.high i
    omega
  gap := by
    intro i j ne e
    rw [add_sub_add_right_eq_sub]
    exact separated p d i j ne e
  nonneg := fun i j => (edges p w d hw hx i j).nn
  onTable := fun i => (edges p w d hw hx i none).adj
  onBlock := fun i j => (edges p w d hw hx i (some j)).adj
  source := fun i j => translatedBound (-Q) (edges p w d hw hx i j).src
  table := by
    rintro (_ | (_ | (_ | i))) <;> simp only [force, moment, route, mul_zero, add_zero]
    · linarith only [d.table]
    all_goals exact le_rfl
  target := fun i j => translatedBound (-Q) (edges p w d hw hx i (some j)).tgt
  force := forceLaw p w d hw hf
  moment := moveLaw (center p d) (force p w d) (moment p w d) (-Q)
    (forceLaw p w d hw hf) (momentLaw p w d hw hf hm)
  base := by
    refine ⟨none, rfl, ?_⟩
    rintro (_ | (_ | (_ | i))) e
    · rfl
    all_goals simp only [layer, row] at e; omega

theorem attach {m : ℕ} {u Y Q h : ℝ}
    (top : Crown m (u-Y) h) (foot : Foot m u Y Q) :
    Realized (m+3) (h + (Y-Q)) := by
  obtain ⟨ι, fi, de, p, w, card, hw, hx, hf, hm, i, hi⟩ := top
  refine ⟨Option (Option (Option ι)), inferInstance, inferInstance,
    pile p w foot hw hx hf hm, ?_, some (some (some i)), ?_⟩
  · rw [Fintype.card_option, Fintype.card_option, Fintype.card_option, card]
  · change h + (Y-Q) ≤ p.x i + Y + -Q + 1/2
    linarith only [hi]

end

-- Bound the moments transmitted to the right base.
section

variable {N : ℕ} {s : Stack N} {l r c w k : Fin N}

theorem front_geometry (d : Forces s) (base : Bases s l r) (hc : Front s c) :
    let Q := edgeAt d c
    let b := start d c
    let t := mass d c
    0 ≤ Q ∧ 1/2-Q ≤ s.x r ∧ 1 ≤ t ∧ 0 < b ∧ b < 1 ∧
    1/2 ≤ t*b ∧ 1/2 ≤ t*(1-b) := by
  intro Q b t
  have force : t = 1 + ∑ k, d.f k (some c) := d.force c
  have ht : 1 ≤ t := by
    rw [force]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => d.nn _ _)
  have pt : 0 < t := one_pos.trans_le ht
  have out : t * mean d c = ∑ j, d.f c j * d.p c j := mul_div_cancel₀ _ pt.ne'
  have upper : mean d c ≤ s.x r + 1/2 := by
    apply le_of_mul_le_mul_left _ pt
    rw [out]
    change _ ≤ (∑ j, d.f c j) * (s.x r + 1/2)
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hz : d.f c j = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ (d.nn c j)
    obtain ⟨adj, _, target⟩ := d.edge c j hz
    have row : s.layer c = 2 := (mem_filter.mp hc.row).2
    have hj : supportLayer s.layer j = 1 := by omega
    cases j with
    | none => simp [supportLayer] at hj
    | some k =>
      have h : d.p c (some k) ≤ s.x k + 1/2 := target.2
      rcases (base.only k).mp hj with e | e
      · subst k
        linarith only [h, base.sep]
      · subst k
        exact h
  have hr : 1/2-Q ≤ s.x r := by
    unfold Q edgeAt
    linarith only [upper]
  have hq : 0 ≤ Q := by linarith only [hr, base.bound]
  -- The incoming load has weight t - 1. The remaining unit acts at the centre.
  have load : t - 1 = ∑ k, d.f k (some c) := by rw [force, add_sub_cancel_left]
  have lo : (t-1) * (s.x c - 1/2) ≤ ∑ k, d.f k (some c) * d.p k (some c) := by
    rw [load, sum_mul]
    apply sum_le_sum
    intro k _
    by_cases hz : d.f k (some c) = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (d.edge k _ hz).2.2.1 (d.nn k _)
  have hi : ∑ k, d.f k (some c) * d.p k (some c) ≤ (t-1) * (s.x c + 1/2) := by
    rw [load, sum_mul]
    apply sum_le_sum
    intro k _
    by_cases hz : d.f k (some c) = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (d.edge k _ hz).2.2.2 (d.nn k _)
  have mom := out.trans (d.moment c)
  have left : 1/2 ≤ t*b := by
    unfold b start edgeAt
    linarith only [mom, hi]
  have right : 1/2 ≤ t*(1-b) := by
    unfold b start edgeAt
    linarith only [mom, lo]
  have half : (0 : ℝ) < 1/2 := by norm_num
  exact ⟨hq, hr, ht, pos_of_mul_pos_right (half.trans_le left) pt.le,
    sub_pos.mp (pos_of_mul_pos_right (half.trans_le right) pt.le), left, right⟩

theorem right_budget (d : Forces s) (base : Bases s l r) (_hc : Front s c)
    (hr : 1/2 - edgeAt d c ≤ s.x r) :
    let R := fun i => d.f i (some r) * d.p i (some r)
    s.x r + (∑ i ∈ second s, R i) ≤ 0 ∧
    ∀ i ∈ second s, mass d i * mean d i ≤ R i ∧
      -(edgeAt d c) * mass d i ≤ R i ∧
      (s.x i + 1/2 + edgeAt d c < 0 → R i = 0) := by
  intro R
  have hr₁ : s.layer r = 1 := (base.only r).mpr (Or.inr rfl)
  -- Below layer three, positive moments can only go from layer two to r.
  have nonpos (i : Fin N) (j : Option (Fin N)) (hi : s.layer i ≤ 2)
      (other : s.layer i = 2 → j ≠ some r) : d.f i j * d.p i j ≤ 0 := by
    by_cases hz : d.f i j = 0
    · simp [hz]
    apply mul_nonpos_of_nonneg_of_nonpos (d.nn i j)
    obtain ⟨adj, _, target⟩ := d.edge i j hz
    cases j with
    | none => exact target
    | some k =>
      change s.layer i = s.layer k + 1 at adj
      have low := (d.valid.1 k).1
      have hk : s.layer k = 1 := by omega
      rcases (base.only k).mp hk with e | e
      · have ht : d.p i (some k) ≤ s.x k + 1/2 := target.2
        subst k
        linarith only [ht, base.sep, base.bound]
      · exact (other (by omega) (congrArg some e)).elim
  constructor
  · have row : ∑ i ∈ second s, R i = ∑ i, R i := by
      apply sum_filter_of_ne
      intro i _ nz
      have hf : d.f i (some r) ≠ 0 := fun h => nz (by simp [R,h])
      have adj : s.layer i = s.layer r + 1 := (d.edge i _ hf).1
      rw [adj, hr₁]
    rw [row]
    unfold R
    rw [← d.moment r]
    exact sum_nonpos fun j _ => nonpos r j (by omega) (fun h => by omega)
  intro i hi
  constructor
  · have hp : 0 < mass d i := by
      rw [mass, d.force]
      exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => d.nn _ _)
    rw [mean, mul_div_cancel₀ _ hp.ne', ← add_sum_erase _ _ (mem_univ (some r))]
    apply add_le_of_nonpos_right
    have hi₂ : s.layer i = 2 := (mem_filter.mp hi).2
    exact sum_nonpos fun j hj => nonpos i j hi₂.le (fun _ => (mem_erase.mp hj).1)
  have hn : -(edgeAt d c) ≤ 0 := by linarith only [hr, base.bound]
  have hf : d.f i (some r) ≤ mass d i :=
    single_le_sum (f := d.f i) (fun j _ => d.nn i j) (mem_univ (some r))
  by_cases hz : d.f i (some r) = 0
  · rw [hz] at hf
    have hR : R i = 0 := by simp [R, hz]
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg hn hf).trans hR.ge, fun _ => hR⟩
  obtain ⟨_, src, tgt⟩ := d.edge i (some r) hz
  have lo : s.x r - 1/2 ≤ d.p i (some r) := tgt.1
  have hi' : d.p i (some r) ≤ s.x i + 1/2 := src.2
  refine ⟨(mul_le_mul_of_nonpos_left hf hn).trans ?_, ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr,lo]) (d.nn i _)
  · intro far
    exfalso
    linarith only [hr, lo, hi', far]

end

-- Separate the load on the rightmost block of layer two.
section

variable {N : ℕ} {s : Stack N} {l r c w k : Fin N}

theorem split_load (d : Forces s) (hw : Sole s w) (hc : Front s c)
    (hk : Next s c k) (hq : 0 ≤ edgeAt d c) (hb : start d c < 1) :
    let Q := edgeAt d c
    let a := s.x k + 1/2 + Q
    let v := d.f w (some c)
    let y := d.p w (some c) + Q
    ∃ z X : ℝ, 0 ≤ z ∧ z + v = mass d w ∧
      X + v*y = mass d w * (mean d w + Q) ∧
      X ≤ z*a ∧ z*(s.x w + Q - 1/2) ≤ X ∧ X ≤ z*(s.x w + Q + 1/2) ∧
      d.f w (some k) ≤ z ∧ X - z*Q ≤ d.f w (some k) * d.p w (some k) := by
  intro Q a v y
  let S := (second s).erase c
  let F := fun j => d.f w (some j)
  let p := fun j => d.p w (some j)
  let z := ∑ j ∈ S, F j
  let X := ∑ j ∈ S, F j * (p j + Q)
  have nn (j) : 0 ≤ F j := d.nn w (some j)
  -- Every recipient beyond k contributes a nonpositive original moment.
  have sep (i j : Fin N) (hi : i ∈ second s) (hj : j ∈ second s)
      (ne : i ≠ j) (le : s.x i ≤ s.x j) : s.x i + 1 ≤ s.x j := by
    have gap := d.valid.2 i j ne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at gap
    linarith only [gap]
  obtain ⟨nk,rk⟩ := mem_erase.mp hk.row
  have sk := sep k c rk hc.row nk (hc.right k rk)
  have far : (∑ j ∈ S.erase k, F j * p j) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    by_cases nz : F j = 0
    · simp [nz]
    obtain ⟨nj,rj⟩ := mem_erase.mp hj
    have sj := sep j k (mem_of_mem_erase rj) rk nj (hk.right j rj)
    have ht : p j ≤ s.x j + 1/2 := (d.edge w (some j) nz).2.2.2
    apply mul_nonpos_of_nonneg_of_nonpos (nn j)
    unfold start at hb
    linarith only [ht, sj, sk, hb, hq]
  have old : X - z*Q ≤ F k * p k := by
    have e : X = (∑ j ∈ S, F j * p j) + z*Q := by
      simp only [X, z, mul_add, sum_add_distrib, sum_mul]
    rw [e, add_sub_cancel_right, ← add_sum_erase _ _ (show k ∈ S from hk.row)]
    exact add_le_of_nonpos_right far
  -- The same restriction to layer two works for force and translated moment.
  have split_row (g : Option (Fin N) → ℝ) (hg : ∀ j, d.f w j = 0 → g j = 0) :
      (∑ j ∈ S, g (some j)) + g (some c) = ∑ j, g j := by
    have hw3 := (hw w).mpr rfl
    have ht : d.f w none = 0 := by
      by_contra nz
      have h : s.layer w = 1 := (d.edge w none nz).1
      omega
    unfold S
    rw [Fintype.sum_option, hg none ht, zero_add, add_comm,
      add_sum_erase _ (fun j => g (some j)) hc.row]
    unfold second
    apply sum_filter_of_ne
    intro j _ nz
    have ne : d.f w (some j) ≠ 0 := fun e => nz (hg _ e)
    have h : s.layer w = s.layer j + 1 := (d.edge w _ ne).1
    omega
  have tot : z + v = mass d w := split_row (d.f w) (fun _ h => h)
  have mom : X + v*y = mass d w * (mean d w + Q) := by
    have hm : 0 < mass d w := by
      rw [mass, d.force]
      exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => d.nn _ _)
    have e : X + v*y = ∑ j, d.f w j * (d.p w j + Q) :=
      split_row (fun j => d.f w j * (d.p w j + Q)) (fun j h => by rw [h, zero_mul])
    rw [e, mul_add (mass d w), mean, mul_div_cancel₀ _ hm.ne']
    simp only [mul_add, sum_add_distrib, mass, sum_mul]
  have bounds (j) (hj : j ∈ S) :
      F j * (p j + Q) ≤ F j * a ∧
      F j * (s.x w + Q - 1/2) ≤ F j * (p j + Q) ∧
      F j * (p j + Q) ≤ F j * (s.x w + Q + 1/2) := by
    by_cases nz : F j = 0
    · simp [nz]
    obtain ⟨_,src,tgt⟩ := d.edge w (some j) nz
    have ht : p j ≤ s.x j + 1/2 := tgt.2
    have hl : s.x w - 1/2 ≤ p j := src.1
    have hr : p j ≤ s.x w + 1/2 := src.2
    refine ⟨mul_le_mul_of_nonneg_left ?_ (nn j), mul_le_mul_of_nonneg_left ?_ (nn j),
      mul_le_mul_of_nonneg_left ?_ (nn j)⟩
    · exact add_le_add_left (ht.trans (add_le_add_left (hk.right j hj) _)) _
    · linarith only [hl]
    · linarith only [hr]
  refine ⟨z, X, sum_nonneg (fun j _ => nn j), tot, mom, ?_, ?_, ?_,
    single_le_sum (f := F) (fun j _ => nn j) hk.row, old⟩
  · unfold z X
    rw [sum_mul]
    exact sum_le_sum fun j hj => (bounds j hj).1
  · unfold z X
    rw [sum_mul]
    exact sum_le_sum fun j hj => (bounds j hj).2.1
  · unfold z X
    rw [sum_mul]
    exact sum_le_sum fun j hj => (bounds j hj).2.2

end

theorem pad {m n : ℕ} {x y : ℝ} (r : Realized m x) (mn : m ≤ n)
    (hy : y ≤ x + (C n - C m)) : Realized n y :=
  pe_weaken (extend r mn) hy

theorem keep {m n : ℕ} {x : ℝ} (r : Realized m x) (mn : m ≤ n) : Realized n x :=
  pad r mn (le_add_of_nonneg_right (sub_nonneg.mpr (pe_C_mono mn)))

theorem gain_three {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 3) / (n + 4) ≤ C n - C 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pe_C_succ, Nat.cast_succ]
    have step : ((n : ℝ) + 1 - 3) / (n + 1 + 4) ≤
        (n - 3 : ℝ) / (n + 4) + (1 / 2) / (n + 1) := by
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hn')
        (show 0 ≤ (n : ℝ) - 2 by linarith)]
    linarith

theorem low_cost {x t : ℝ} (hx : 2 ≤ x) (ht : 1 ≤ t) :
    7 / (x + 5) ≤ (1/2) / t + (t + 1/2) / x := by
  have px : 0 < x := by linarith
  have pt : 0 < t := by linarith
  have h : 0 ≤ 8 * (x + 5) * (x * (x + 5) + (2*t^2+t)*(x+5) - 14*t*x) := by
    linarith only [sq_nonneg (4*(x+5)*t-(13*x-5)), mul_nonneg px.le (sq_nonneg (x-6)),
      sq_nonneg x, hx]
  have h' := nonneg_of_mul_nonneg_right h (by positivity)
  field_simp
  linarith only [h']

theorem low_bound {n : ℕ} {t b Q : ℝ} (hn : 3 ≤ n) (ht : 1 ≤ t)
    (hb : 1/2 ≤ t * (1-b)) (hq : t + 1/2 ≤ ((n : ℝ)-1)*Q) :
    b + 1 - Q ≤ 1 + (C n - C 3) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := low_cost (x := (n : ℝ)-1) (by linarith) ht
  rw [show (n : ℝ)-1+5 = n+4 by ring] at hc
  have hu : (1/2) / t ≤ 1-b := (div_le_iff₀ (by linarith : 0 < t)).mpr (by linarith)
  have hv : (t+1/2) / ((n : ℝ)-1) ≤ Q :=
    (div_le_iff₀ (by linarith : 0 < (n : ℝ)-1)).mpr (by linarith)
  have eq : ((n : ℝ)-3) / (n+4) + 7 / (n+4) = 1 := by
    rw [← add_div, show (n : ℝ)-3+7 = n+4 by ring, div_self (by positivity)]
  linarith only [eq, hc, hu, hv, gain_three hn]

theorem gain_four (m : ℕ) :
    (1/2) / ((m : ℝ)+1) + (3/2) / (m+3) ≤ C (m+4) - C m := by
  have h : 2 / ((m : ℝ)+3) ≤ 1 / (m+2) + 1 / (m+4) := by
    field_simp
    linarith
  rw [pe_C_succ, pe_C_succ, pe_C_succ, pe_C_succ]
  push_cast
  ring_nf at h ⊢
  linarith

theorem peel_bound {m z b X Y Q : ℝ} (hm : 0 < m) (hz : 0 ≤ z)
    (hb : 1/2 ≤ (1+m-z)*b) (bp : 0 ≤ b)
    (hx : X ≤ z*b) (small : X ≤ b)
    (hy : m*Y = m-z+1/2-b+X) (hq : m-z+3/2 ≤ (m+3)*Q) :
    Y - Q ≤ (1/2) / (m+1) + (3/2) / (m+3) := by
  let j := (1/2) / (m+1)
  have ej : j * (m+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
  have jb : j ≤ b := by
    apply (div_le_iff₀ (by positivity : 0 < m+1)).mpr
    linarith only [hb, mul_nonneg hz bp]
  have loss : (1-z) * j ≤ b-X := by
    rcases le_total z 1 with h | h
    · linarith only [hx, mul_le_mul_of_nonneg_left jb (sub_nonneg.mpr h)]
    · have jp : 0 ≤ j := by unfold j; positivity
      linarith only [small, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) jp]
  have j3 : j ≤ 3 / (m+3) := by
    unfold j
    field_simp
    linarith
  have z3 := mul_le_mul_of_nonneg_left j3 hz
  have q : 1 - (3/2) / (m+3) - z / (m+3) ≤ Q := by
    rw [sub_sub, ← add_div, sub_le_comm]
    exact (le_div_iff₀ (by positivity : 0 < m+3)).mpr (by linarith)
  have cancel : z * (3 / (m+3)) + m * (z / (m+3)) = z := by
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hm
  change m * (Y - Q) ≤ m * (j + _)
  linarith only [ej, hy, loss, z3, cancel, mul_le_mul_of_nonneg_left q hm.le]

theorem fit_pair {m u Y Q x y z v b : ℝ}
    (hz : 0 < z) (hv : 0 < v) (hm : z + v = m)
    (hy : z*x + v*y = m*Y) (hc : v*y = v+1/2-b)
    (xb : x ≤ b) (bp : 0 < b) (bl : b < 1)
    (hx : |x-u| ≤ 1/2) (hw : |y-u| ≤ 1/2) (ht : b ≤ y ∧ y ≤ b+1)
    (large : b < z*x)
    (q₁ : v+3/2 ≤ (m+3)*Q) (q₂ : x+1+v+z*x ≤ (m+3)*Q) :
    Nonempty (Foot m u Y Q) := by
  rcases le_or_gt (1/2) (x+z*x) with h | h
  · refine ⟨⟨x,b,z,v,y,hz.le,hv.le,hm,hy,xb,hx,hw,ht,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩⟩
    · linarith
    · linarith only [mul_le_mul_of_nonneg_left (xb.trans bl.le) hz.le, xb, bl]
    · linarith
    · linarith
    · linarith
  have xp := pos_of_mul_pos_right (bp.trans large) hz.le
  have zo : 1 < z := by
    by_contra! bad
    linarith only [mul_le_mul_of_nonneg_right bad xp.le, large, xb]
  let e := (1/2-x-z*x)/(1+z)
  have ep : 0 < e := div_pos (by linarith) (by positivity)
  have eq : e * (1+z) = 1/2-x-z*x := div_mul_cancel₀ _ (by positivity)
  have ez := mul_le_mul_of_nonneg_right zo.le ep.le
  let t := y - z*e/v
  have te : v*t = v*y-z*e := by
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ hv.ne']
  have ty : t ≤ y := sub_le_self _ (by positivity)
  have oneLt : 1 < t := by
    apply lt_of_mul_lt_mul_left _ hv.le
    linarith only [te, hc, eq, large, xp, ep]
  have eb : b+e < 1/2 := by linarith only [eq, large, ez, xp, ep]
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  obtain ⟨yl,yr⟩ := abs_le.mp hw
  refine ⟨⟨x+e,b+e,z,v,t,hz.le,hv.le,hm,?_,by linarith,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩⟩
  all_goals linarith only [hy, hc, te, eq, ez, eb, oneLt, ty, ht.2, xb, xp, ep, bp, hv, hz, xl, yr, q₁, mul_pos hv (zero_lt_one.trans oneLt)]

variable {N : ℕ} {s : Stack N} {l r c w k : Fin N}

theorem layer_counts (d : Forces s) (base : Bases s l r) :
    (univ.filter fun i => 2 ≤ s.layer i).card + 2 = N := by
  have ne : l ≠ r := by
    intro e
    have h := base.sep
    rw [e] at h
    linarith
  have pair : (univ.filter fun i => ¬2 ≤ s.layer i) = {l,r} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,← base.only]
    have := (d.valid.1 i).1
    omega
  have h := card_filter_add_card_filter_not (s := univ) fun i => 2 ≤ s.layer i
  rw [pair, card_pair ne, card_univ, Fintype.card_fin] at h
  exact h

theorem row_count (d : Forces s) (base : Bases s l r) :
    N = (upper s).card + (second s).card + 2 := by
  let u := univ.filter fun i => 2 ≤ s.layer i
  have h₁ : (u.filter fun i => 3 ≤ s.layer i) = upper s := by
    ext i
    simp [u,upper]
    omega
  have h₂ : (u.filter fun i => ¬3 ≤ s.layer i) = second s := by
    ext i
    simp [u,second]
    omega
  have h := card_filter_add_card_filter_not (s := u) fun i => 3 ≤ s.layer i
  rw [h₁,h₂] at h
  rw [h]
  exact (layer_counts d base).symm

theorem mass_pos (d : Forces s) (i : Fin N) : 0 < mass d i := by
  rw [mass,d.force]
  exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => d.nn _ _)

theorem descend (d : Forces s) (i : Fin N) {j : ℕ} (hj : 1 ≤ j) (hi : j ≤ s.layer i) :
    ∃ u, s.layer u = j := by
  by_cases eq : s.layer i = j
  · exact ⟨i,eq⟩
  obtain ⟨o,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (mass_pos d i).ne'
  have h := (d.edge i o nz).1
  cases o with
  | none =>
    change s.layer i = 0+1 at h
    omega
  | some k =>
    change s.layer i = s.layer k + 1 at h
    exact descend d k hj (by omega)
termination_by s.layer i
decreasing_by omega

theorem cut_mass (d : Forces s) {a : ℕ} (ha : 1 ≤ a) :
    (∑ i ∈ univ.filter (fun i => s.layer i = a), mass d i) =
      ((univ.filter fun i => a ≤ s.layer i).card : ℝ) := by
  let u := univ.filter fun i => a ≤ s.layer i
  have load (k : Fin N) : (∑ i ∈ u, d.f k (some i)) =
      if a < s.layer k then mass d k else 0 := by
    split
    next hk =>
      have z : d.f k none = 0 := by
        by_contra ne
        have : s.layer k = 0+1 := (d.edge k none ne).1
        omega
      rw [mass,Fintype.sum_option,z,zero_add]
      apply sum_filter_of_ne
      intro i _ nz
      have : s.layer k = s.layer i + 1 := (d.edge k _ nz).1
      omega
    next hk =>
      apply sum_eq_zero
      intro i hi
      by_contra ne
      have h : s.layer k = s.layer i + 1 := (d.edge k _ ne).1
      have h' : a ≤ s.layer i := (mem_filter.mp hi).2
      omega
  have eq : (∑ i ∈ u, mass d i) = (u.card : ℝ) + ∑ k, if a < s.layer k then mass d k else 0 := by
    simp_rw [← load]
    rw [sum_comm (s := univ) (t := u)]
    simp only [mass,d.force,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  apply add_right_cancel (b := ∑ k, if a < s.layer k then mass d k else 0)
  change _ = (u.card : ℝ) + _
  rw [← eq]
  unfold u
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> try omega
  all_goals simp

theorem row_total (d : Forces s) (base : Bases s l r) :
    ∑ i ∈ second s, mass d i = (N : ℝ) - 2 := by
  rw [second,cut_mass d (by decide : 1 ≤ 2)]
  apply eq_sub_of_add_eq
  exact_mod_cast layer_counts d base

theorem upper_weight (d : Forces s) (hw : Sole s w) :
    mass d w = ((upper s).card : ℝ) := by
  have h := cut_mass d (by decide : 1 ≤ 3)
  have e : (univ.filter fun i => s.layer i = 3) = {w} := by
    ext i
    simp [hw i]
  rw [e,sum_singleton] at h
  exact h

theorem sole_load (d : Forces s) (hw : Sole s w) {j : Fin N} (hj : j ∈ second s) :
    mass d j = 1 + d.f w (some j) ∧
    mass d j * mean d j = s.x j + d.f w (some j) * d.p w (some j) := by
  have zero (i : Fin N) (_ : i ∈ univ) (ne : i ≠ w) : d.f i (some j) = 0 := by
    by_contra nz
    have h : s.layer i = s.layer j + 1 := (d.edge i _ nz).1
    exact ne ((hw i).mp (by rw [h,(mem_filter.mp hj).2]))
  constructor
  · rw [mass,d.force,sum_eq_single_of_mem w (mem_univ _) zero]
  · rw [mean,mul_div_cancel₀ _ (mass_pos d j).ne',d.moment]
    rw [sum_eq_single_of_mem w (mem_univ _) (fun k hk ne => by rw [zero k hk ne,zero_mul])]

theorem Crown.realized {m : ℕ} {u h : ℝ} (a : Crown m u h) : Realized m h := by
  obtain ⟨ι,f,e,p,w,hc,_,_,_,_,hr⟩ := a
  exact ⟨ι,f,e,p,hc,hr⟩

theorem behind (d : Forces s) {i j : Fin N} (hi : i ∈ second s) (hj : j ∈ second s)
    (ne : i ≠ j) (le : s.x i ≤ s.x j) : s.x i + 1 ≤ s.x j := by
  have gap := d.valid.2 i j ne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at gap
  linarith

theorem budget_all (d : Forces s) (base : Bases s l r) (hc : Front s c)
    (_hq : 0 ≤ edgeAt d c) (hr : 1/2 - edgeAt d c ≤ s.x r) :
    mass d c + 1/2 ≤ ((N : ℝ)-1)*edgeAt d c := by
  let Q := edgeAt d c
  let R := fun i => d.f i (some r) * d.p i (some r)
  obtain ⟨bal,each⟩ := right_budget d base hc hr
  have rest : -Q * (∑ j ∈ (second s).erase c, mass d j) ≤
      ∑ j ∈ (second s).erase c, R j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => (each j (mem_of_mem_erase hj)).2.1
  have total := row_total d base
  rw [← add_sum_erase _ _ hc.row] at total bal
  have e : mean d c = 1-Q := by unfold Q edgeAt; ring
  have h := (each c hc.row).1
  rw [e] at h
  change 1/2-Q ≤ s.x r at hr
  change mass d c + 1/2 ≤ ((N : ℝ)-1)*Q
  change s.x r + (R c + _) ≤ 0 at bal
  change mass d c * (1-Q) ≤ R c at h
  linarith only [hr, bal, h, rest, congrArg (fun x : ℝ => Q*x) total]

theorem budget_pair (d : Forces s) (base : Bases s l r) (hc : Front s c)
    (hk : Next s c k) (hr : 1/2 - edgeAt d c ≤ s.x r) (hb : start d c < 1) :
    let Q := edgeAt d c
    let t := mass d c
    t+1/2 ≤ (1+t+mass d k)*Q ∧
    1/2-Q + t*(1-Q) + mass d k * mean d k ≤ 0 := by
  let Q := edgeAt d c
  let R := fun i => d.f i (some r) * d.p i (some r)
  obtain ⟨bal,each⟩ := right_budget d base hc hr
  obtain ⟨nk,rk⟩ := mem_erase.mp hk.row
  have sep := behind d rk hc.row nk (hc.right k rk)
  have rest : ∑ j ∈ ((second s).erase c).erase k, R j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨nj,rj⟩ := mem_erase.mp hj
    have rj' := mem_of_mem_erase rj
    have sj := behind d rj' rk nj (hk.right j rj)
    apply (each j rj').2.2
    unfold start at hb
    linarith
  change s.x r + (∑ j ∈ second s, R j) ≤ 0 at bal
  rw [← add_sum_erase _ _ hc.row, ← add_sum_erase _ _ hk.row, rest] at bal
  have h : mass d c * mean d c ≤ R c := (each c hc.row).1
  have h₁ : -Q * mass d k ≤ R k := (each k rk).2.1
  have h₂ : mass d k * mean d k ≤ R k := (each k rk).1
  rw [show mean d c = 1-Q by unfold Q edgeAt; ring] at h
  change 1/2-Q ≤ s.x r at hr
  dsimp only
  unfold Q at h h₁ hr
  constructor <;> linarith only [hr, h, h₁, h₂, bal]

theorem single_push (d : Forces s) (hw : Sole s w) (_hc : Front s c)
    (he : (second s).erase c = ∅) :
    mass d w = d.f w (some c) ∧
    mass d w * mean d w = d.f w (some c) * d.p w (some c) := by
  have zero (j) (hj : j ≠ some c) : d.f w j = 0 := by
    by_contra ne
    have h := (d.edge w j ne).1
    rw [(hw w).mpr rfl] at h
    cases j with
    | none => simp [supportLayer] at h
    | some i =>
      have hi : i ∈ second s := mem_filter.mpr ⟨mem_univ _, by
        change 3 = s.layer i + 1 at h
        omega⟩
      have hm : i ∈ (second s).erase c := mem_erase.mpr ⟨fun e => hj (congrArg some e), hi⟩
      rw [he] at hm
      exact notMem_empty _ hm
  have hp : 0 < mass d w := by
    rw [mass, d.force]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => d.nn _ _)
  constructor
  · exact sum_eq_single_of_mem (some c) (mem_univ _) fun j _ h => zero j h
  · rw [mean, mul_div_cancel₀ _ hp.ne']
    exact sum_eq_single_of_mem (some c) (mem_univ _) fun j _ h => by rw [zero j h, zero_mul]

theorem single_bound {m Q Y b : ℝ} (hm : 0 < m)
    (hb : 1/2 ≤ (1+m)*b) (hy : m*Y = m+1/2-b)
    (hq : m+3/2 ≤ (m+2)*Q) :
    Y-Q ≤ (1/2)/(m+1) + (1/2)/(m+2) := by
  have p : Y-1 ≤ (1/2)/(m+1) := by
    apply (le_div_iff₀ (by positivity : 0 < m+1)).mpr
    apply le_of_mul_le_mul_left _ hm
    linarith only [hb, hy, congrArg (fun t => t*m) hy]
  have q : 1-Q ≤ (1/2)/(m+2) := by
    apply (le_div_iff₀ (by positivity : 0 < m+2)).mpr
    linarith
  linarith

theorem load_at_front (d : Forces s) (hw : Sole s w) (hc : Front s c) :
    let v := d.f w (some c)
    let y := d.p w (some c) + edgeAt d c
    mass d c = 1 + v ∧ v*y = v+1/2-start d c := by
  obtain ⟨t,e⟩ := sole_load d hw hc.row
  refine ⟨t,?_⟩
  rw [t] at e
  unfold start edgeAt
  linarith

theorem peel_single (d : Forces s) (base : Bases s l r) (hw : Sole s w)
    (hc : Front s c) (he : (second s).erase c = ∅)
    {m : ℕ} (hm : 0 < m) (wt : mass d w = (m : ℝ)) (size : N = m+3) :
    mean d w ≤ C N - C m := by
  obtain ⟨q,hr,_,_,_,hb,_⟩ := front_geometry d base hc
  have hq := budget_all d base hc q hr
  obtain ⟨t,eq⟩ := load_at_front d hw hc
  obtain ⟨v,y⟩ := single_push d hw hc he
  rw [wt] at v y
  rw [← v] at t eq y
  rw [t] at hb hq
  have sz : (N : ℝ) = (m : ℝ)+3 := by exact_mod_cast size
  rw [sz] at hq
  have h := single_bound (m := (m : ℝ)) (Y := mean d w + edgeAt d c) (Q := edgeAt d c)
    (by positivity) hb (by linarith only [eq,y]) (by linarith only [hq])
  have lower := pe_C_mono (show m+2 ≤ N by omega)
  rw [pe_C_succ,pe_C_succ,Nat.cast_succ,add_assoc (m : ℝ)] at lower
  norm_num at lower
  linarith only [lower,h]

theorem pair_arithmetic {m : ℕ} {u Y Q a b v y z X h : ℝ}
    (top : Crown m (u-Y) h) (hm : 0 < (m : ℝ))
    (bp : 0 < b) (bl : b < 1) (hb : 1/2 ≤ (1+v)*b)
    (ab : a ≤ b) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (tot : z+v = m) (law : X+v*y = m*Y) (hc : v*y = v+1/2-b)
    (ha : X ≤ z*a) (lo : z*(u-1/2) ≤ X) (hi : X ≤ z*(u+1/2))
    (touch : 0 < v → |y-u| ≤ 1/2 ∧ b ≤ y ∧ y ≤ b+1)
    (q₁ : v+3/2 ≤ (m+3 : ℝ)*Q) (q₂ : a+1+v+X ≤ (m+3 : ℝ)*Q) :
    Realized (m+4) (h+(Y-Q)) := by
  rcases le_or_gt X b with small | large
  · have h₁ : 1/2 ≤ (1+(m : ℝ)-z)*b := by rw [← tot]; linarith only [hb]
    have h₂ : X ≤ z*b := ha.trans (mul_le_mul_of_nonneg_left ab hz)
    have step := peel_bound (Y := Y) (Q := Q) hm hz h₁ bp.le h₂ small
      (by rw [← tot]; linarith only [hc, law, congrArg (fun t => t*Y) tot])
      (by linarith only [tot,q₁])
    exact pad top.realized (by omega) (add_le_add_right (step.trans (gain_four m)) h)
  rcases hv.eq_or_lt with ev | pv
  · have e : Y ≤ a := by
      apply le_of_mul_le_mul_left _ hm
      rw [← tot] at law ⊢
      rw [← ev] at law ⊢
      linarith only [ha,law]
    have pq : Y ≤ Q := by
      apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)+3 by positivity)
      rw [← ev] at law hc q₂
      linarith only [hc, law, ab, e, q₂]
    exact keep (pe_weaken top.realized (by linarith : h+(Y-Q) ≤ h)) (by omega)
  have pz : 0 < z := lt_of_le_of_ne hz (by
    intro ez
    rw [← ez, zero_mul] at ha
    linarith)
  let x := X/z
  have ex : z*x = X := mul_div_cancel₀ _ pz.ne'
  have xa : x ≤ a := le_of_mul_le_mul_left (ex.le.trans ha) pz
  have hx : |x-u| ≤ 1/2 := by
    have l := le_of_mul_le_mul_left (lo.trans ex.ge) pz
    have r := le_of_mul_le_mul_left (ex.le.trans hi) pz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hy,ht⟩ := touch pv
  obtain ⟨foot⟩ := fit_pair pz pv tot (by rw [ex]; exact law : z*x + v*y = m*Y)
    hc (xa.trans ab) bp bl hx hy ht (by rw [ex]; exact large) q₁
    (by linarith only [ex,xa,q₂])
  exact keep (attach top foot) (by omega)

theorem peel_pair (d : Forces s) (base : Bases s l r) (hw : Sole s w)
    (hc : Front s c) (hk : Next s c k)
    {m : ℕ} {h : ℝ} (hm : 0 < m) (wt : mass d w = (m : ℝ))
    (top : Crown m (s.x w - mean d w) h) :
    Realized (m+4) (h + mean d w) := by
  obtain ⟨q,hr,_,bp,bl,hb,_⟩ := front_geometry d base hc
  obtain ⟨q₁,q₂⟩ := budget_pair d base hc hk hr bl
  obtain ⟨t,eq⟩ := load_at_front d hw hc
  obtain ⟨z,X,hz,tot,law,ha,lo,hi,fk,pk⟩ := split_load d hw hc hk q bl
  obtain ⟨ne,rk⟩ := mem_erase.mp hk.row
  obtain ⟨tk,ek⟩ := sole_load d hw rk
  rw [wt] at tot law
  rw [t] at hb q₁ q₂
  rw [tk] at q₁
  rw [ek] at q₂
  let Q := edgeAt d c
  let a := s.x k + 1/2 + Q
  have ab : a ≤ start d c := by
    unfold a Q start
    linarith only [behind d rk hc.row ne (hc.right k rk)]
  have top' : Crown m (s.x w + Q - (mean d w + Q)) h := by
    rw [add_sub_add_right_eq_sub]
    exact top
  rw [show mean d w = (mean d w + Q) - Q by ring]
  refine pair_arithmetic top' (by positivity) bp bl hb ab
    (d.nn w (some c)) hz tot law eq ha lo hi ?_ ?_ ?_
  · intro pv
    obtain ⟨_,src,tgt⟩ := d.edge w (some c) pv.ne'
    change s.x w - 1/2 ≤ d.p w (some c) ∧ d.p w (some c) ≤ s.x w + 1/2 at src
    change s.x c - 1/2 ≤ d.p w (some c) ∧ d.p w (some c) ≤ s.x c + 1/2 at tgt
    unfold Q start
    exact ⟨abs_le.mpr ⟨by linarith [src.1],by linarith [src.2]⟩,
      by linarith [tgt.1], by linarith [tgt.2]⟩
  · unfold Q
    rw [← tot]
    linarith only [q₁, mul_le_mul_of_nonneg_right fk q]
  · unfold a Q
    rw [← tot]
    linarith only [pk,q₂]

theorem upper_end (d : Forces s) (base : Bases s l r) (hw : Sole s w)
    (hc : Front s c) (i : Fin N) (hi : 3 ≤ s.layer i) :
    Realized N (s.x i + 1/2) := by
  have wt := upper_weight d hw
  have top := take_upper d hw wt (fun j _ => descend d j) i hi
  have hm : 0 < (upper s).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have size := row_count d base
  have cnt := card_erase_add_one hc.row
  rcases ((second s).erase c).eq_empty_or_nonempty with he | he
  · rw [he,card_empty] at cnt
    have h := peel_single d base hw hc he hm wt (by omega)
    exact pad top.realized (by omega) (by linarith)
  · obtain ⟨k,hk,hmax⟩ := exists_max_image _ s.x he
    have h := peel_pair d base hw hc (k := k) ⟨hk,hmax⟩ hm wt top
    have pos := card_pos.mpr he
    exact pe_weaken (keep h (show (upper s).card + 4 ≤ N by omega)) (by linarith)

theorem all_ends (d : Forces s) (base : Bases s l r)
    (few : (univ.filter fun i => s.layer i = 3).card ≤ 1) (i : Fin N) :
    Realized N (s.x i + 1/2) := by
  have size := row_count d base
  have low := (d.valid.1 i).1
  by_cases onBase : s.layer i = 1
  · have right : s.x i ≤ s.x r := by
      rcases (base.only i).mp onBase with e | e
      · rw [e]; linarith [base.sep]
      · rw [e]
    by_cases n : 3 ≤ N
    · exact pe_weaken (keep small_seeds.2 n) (by linarith [base.bound])
    have he : (second s).card = 0 := by omega
    have zero (k : Fin N) : d.f k (some i) = 0 := by
      by_contra ne
      have h : s.layer k = s.layer i + 1 := (d.edge k _ ne).1
      have hm : k ∈ second s := mem_filter.mpr ⟨mem_univ _,by omega⟩
      rw [card_eq_zero.mp he] at hm
      exact notMem_empty _ hm
    have down (k : Fin N) : d.f i (some k) = 0 := by
      by_contra ne
      have h : s.layer i = s.layer k + 1 := (d.edge i _ ne).1
      have := (d.valid.1 k).1
      omega
    have bal := d.moment i
    rw [Fintype.sum_option] at bal
    simp only [down,zero,zero_mul,sum_const_zero,add_zero] at bal
    have nonpos : s.x i ≤ 0 := by
      rw [← bal]
      by_cases eq : d.f i none = 0
      · simp [eq]
      exact mul_nonpos_of_nonneg_of_nonpos (d.nn _ _) (d.edge _ _ eq).2.2
    exact pe_weaken (keep small_seeds.1 (show 1 ≤ N by omega)) (by linarith)
  obtain ⟨j,hj⟩ := descend d i (j := 2) (by decide) (by omega)
  have ne : (second s).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨c,rc,mx⟩ := exists_max_image _ s.x ne
  have hc : Front s c := ⟨rc,mx⟩
  by_cases sec : s.layer i = 2
  · have cnt := card_pos.mpr ne
    have hn : 3 ≤ N := by omega
    obtain ⟨q,hr,t,_,_,_,hb⟩ := front_geometry d base hc
    have h := low_bound hn t hb (budget_all d base hc q hr)
    unfold start at h
    have le := mx i (mem_filter.mpr ⟨mem_univ _,sec⟩)
    exact pad small_seeds.2 hn (by linarith)
  have hi : 3 ≤ s.layer i := by omega
  obtain ⟨w,hw⟩ := descend d i (j := 3) (by decide) hi
  have sole : Sole s w := by
    intro k
    exact ⟨fun hk => card_le_one.mp few k (mem_filter.mpr ⟨mem_univ _,hk⟩) w
      (mem_filter.mpr ⟨mem_univ _,hw⟩),fun e => e.symm ▸ hw⟩
  exact upper_end d base sole hc i hi

theorem common (hN : 0 < N) (valid : IsValidPlacement s)
    (only : ∀ i, s.layer i = 1 ↔ i = l ∨ i = r) (sep : s.x l + 1 ≤ s.x r)
    (hr : s.x r ∈ Set.Icc (-(1/2)) (1/2))
    (few : (univ.filter fun i => s.layer i = 3).card ≤ 1)
    {B : Finset (Fin N → ℝ × ℝ)} (ok : Allowed s r B) (mem : InHull s B) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨d⟩ := decode hN valid hr ok mem
  obtain ⟨i,_,mx⟩ := exists_max_image univ s.x ⟨⟨0,hN⟩,mem_univ _⟩
  apply to_stack hN
  apply pe_weaken (all_ends d (l := l) (r := r) ⟨only,sep,hr.2⟩ few i)
  exact sup'_le _ _ fun j hj => add_le_add_left (mx j hj) _

theorem prove_H2A : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1_H2_R1.H1 := by
  intro N hN s l r valid only sep _ hr few lo hi col B ok _ _ mem ε pos
  obtain ⟨t,a,b,e⟩ := common hN valid only sep.le hr few (B := B) ok mem
  exact ⟨t,a,b,(sub_le_self _ pos.le).trans e⟩

end OMA.GapThirdLayer

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1_H2_R1.H1 := OMA.GapThirdLayer.prove_H2A
