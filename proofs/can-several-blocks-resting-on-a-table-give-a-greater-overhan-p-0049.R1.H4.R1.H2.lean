import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib
/-!
# Explicit balanced stacks on a single block

The step proved is H2 of the imported reduction. It gives lower bounds only: for each
listed pair (b, y) there is a balanced stack of b unit blocks, with exactly one block on
the table, whose overhang is at least y; blocks added below extend the bound to every
larger number n of blocks by half a harmonic sum; and for n at least 70 there is such a
stack with overhang at least log n - 39/50.

Scope. Nothing is claimed about the largest possible overhang, and the question whether
several blocks on the table can beat one stays open. Such constructions are known: the
slabs and parabolic stacks used here are those of M. Paterson and U. Zwick, Overhang,
arXiv 0710.2357, and many of the explicit stacks start from contact patterns in that
paper. The exact rational data were computed for this file.

Outline. `Pile` is a stack with forces and moments in place of forces and contact points.
Twenty-eight explicit stacks with rational data, of 12 to 283 blocks, are checked by exact
integer arithmetic (`seeds`). A block put below a stack of n blocks raises the bound on its
overhang by 1/(2(n+1)) (`extend`).
Parabolic stacks of 1 + (d-1)d(2d-1)/3 blocks reach d/2 (`parabolic`) and give the
logarithmic bound from 1639 blocks on; four of the explicit stacks give it from 70 to 1638.
-/

section
namespace OMA.Stk

open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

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

/-- Half the harmonic sum, as in the step. -/
noncomputable def C (n : ℕ) : ℝ := ∑ k ∈ range n, (1 / 2 : ℝ) / ((k : ℝ) + 1)

/-- The number of blocks in the parabolic stack. -/
def size : ℕ → ℕ
  | 0 => 1
  | d + 1 => size d + 2 * d ^ 2

end OMA.Stk
end

section
namespace OMA.Stk

open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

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

end OMA.Stk
end

section
namespace OMA.Stk.PB

open Finset

/- Block indices are Fin n values. Key n denotes the table. All three
   quantities x, f and m use the same positive denominator d. -/
structure Load where
  f : ℤ
  m : ℤ

structure Row where
  level : ℕ
  x : ℤ
  out : List ℕ
  inc : List ℕ
  read : ℕ → Load

structure Cert (n : ℕ) where
  d : ℤ
  mark : ℕ
  row : ℕ → Row

/- Constructors for a binary lookup tree with one block at each leaf. -/
def branch (pivot : ℕ) (lo hi : ℕ → Row) (i : ℕ) : Row :=
  if i < pivot then lo i else hi i

def single (l : ℕ) (x : ℤ) (ins : List ℕ) (j : ℕ) (f m : ℤ) (_ : ℕ) : Row :=
  ⟨l, x, [j], ins, fun _ => ⟨f, m⟩⟩

def double (l : ℕ) (x : ℤ) (ins : List ℕ) (j : ℕ) (f m : ℤ)
    (k : ℕ) (g p : ℤ) (_ : ℕ) : Row :=
  ⟨l, x, [j, k], ins, fun t => if t = j then ⟨f, m⟩ else ⟨g, p⟩⟩

variable {n : ℕ} (c : Cert n)

def weight (i j : ℕ) : Load :=
  if j ∈ (c.row i).out then (c.row i).read j else ⟨0, 0⟩

def total (keys : List ℕ) (w : ℕ → Load) (g : Load → ℤ) : ℤ :=
  (keys.map fun j => g (w j)).sum

def balance (i : ℕ) (g : Load → ℤ) (b : ℤ) : Bool :=
  total (c.row i).out (weight c i) g ==
    b + total (c.row i).inc (fun k => weight c k i) g

def fits (d x : ℤ) (w : Load) : Prop :=
  2 * |w.m * d - w.f * x| ≤ w.f * d

def link (i j : ℕ) : Bool :=
  let w := weight c i j
  decide (0 ≤ w.f ∧ 2 * |w.m * c.d - w.f * (c.row i).x| ≤ w.f * c.d ∧
    ((j = n ∧ (c.row i).level = 1 ∧ w.m ≤ 0) ∨
     (j < n ∧ (c.row i).level = (c.row j).level + 1 ∧
      i ∈ (c.row j).inc ∧ 2 * |w.m * c.d - w.f * (c.row j).x| ≤ w.f * c.d)))

def before (d : ℤ) (a b : Row) : Prop :=
  a.level < b.level ∨ (a.level = b.level ∧ a.x + d ≤ b.x)

def rowCheck (i : ℕ) : Bool :=
  let a := c.row (i - 1)
  let b := c.row i
  decide (1 ≤ b.level ∧ b.level ≤ n) &&
  decide (i = 0 ∨ (1 < b.level ∧
    (a.level < b.level ∨ (a.level = b.level ∧ a.x + c.d ≤ b.x)))) &&
  decide b.out.Nodup && decide b.inc.Nodup &&
  b.inc.all (fun k => decide (k < n)) && b.out.all (link c i) &&
  balance c i Load.f c.d && balance c i Load.m b.x

def run (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => run start k && rowCheck c (start + k)

def header (a b : ℕ) : Bool :=
  decide (0 < c.d ∧ 0 < b ∧ c.mark < n ∧ (c.row 0).level = 1 ∧
    2 * (a : ℤ) * c.d ≤ (b : ℤ) * (2 * (c.row c.mark).x + c.d))

def check (a b : ℕ) : Bool := header c a b && run c 0 n

theorem combine (a b : ℕ) (hh : header c a b = true) (hr : run c 0 n = true) :
    check c a b = true := by
  rw [check, Bool.and_eq_true]
  exact ⟨hh, hr⟩

structure Good (i : ℕ) : Prop where
  height : 1 ≤ (c.row i).level ∧ (c.row i).level ≤ n
  prev : i = 0 ∨ (1 < (c.row i).level ∧ before c.d (c.row (i - 1)) (c.row i))
  uniqueOut : (c.row i).out.Nodup
  uniqueIn : (c.row i).inc.Nodup
  validIn : ∀ k ∈ (c.row i).inc, k < n
  validOut : ∀ j ∈ (c.row i).out, link c i j = true
  force : balance c i Load.f c.d = true
  moment : balance c i Load.m (c.row i).x = true

theorem good_of_check {i : ℕ} (h : rowCheck c i = true) : Good c i := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨a, b⟩, e⟩, f⟩, g⟩, k⟩, u⟩, v⟩
  exact ⟨a, b, e, f, g, k, u, v⟩

theorem run_good {s k : ℕ} (h : run c s k = true) :
    ∀ i, s ≤ i → i < s + k → Good c i := by
  induction k with
  | zero => intro i hi hj; omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    intro i hi hj
    by_cases he : i = s + k
    · subst i
      exact good_of_check c h.2
    · exact ih h.1 i hi (by omega)

theorem run_add (s k l : ℕ) :
    run c s k = true → run c (s + k) l = true → run c s (k + l) = true := by
  induction l with
  | zero => exact fun h _ => h
  | succ l ih =>
    intro h h'
    rw [run, Bool.and_eq_true] at h'
    rw [Nat.add_succ, run, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨ih h h'.1, h'.2⟩

theorem link_ok {i j : ℕ} (h : Good c i) (hj : j ∈ (c.row i).out) :
    0 ≤ (weight c i j).f ∧ fits c.d (c.row i).x (weight c i j) ∧
    ((j = n ∧ (c.row i).level = 1 ∧ (weight c i j).m ≤ 0) ∨
     (j < n ∧ (c.row i).level = (c.row j).level + 1 ∧
      i ∈ (c.row j).inc ∧ fits c.d (c.row j).x (weight c i j))) := by
  have h' := h.validOut j hj
  simp only [link, decide_eq_true_eq] at h'
  exact h'

theorem missing {i j : ℕ} (h : j ∉ (c.row i).out) : weight c i j = ⟨0, 0⟩ :=
  if_neg h

theorem ordered (hd : 0 < c.d) (h : ∀ i, i < n → Good c i)
    {i j : ℕ} (hij : i < j) (hj : j < n) : before c.d (c.row i) (c.row j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have he := ((h _ hj).prev.resolve_left (Nat.succ_ne_zero j)).2
    rw [Nat.succ_sub_one] at he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have hi := ih hlt (by omega)
      unfold before at *
      omega
    · exact he

theorem gap_one_way (hd : 0 < c.d) (h : ∀ i, i < n → Good c i)
    {i j : Fin n} (hij : i < j) (hl : (c.row i).level = (c.row j).level) :
    1 ≤ |(↑(c.row i).x : ℝ) / c.d - (↑(c.row j).x : ℝ) / c.d| := by
  have he := ordered c hd h hij j.isLt
  have hx := (he.resolve_left (not_lt_of_ge hl.ge)).2
  have hx' : ((c.row i).x : ℝ) + c.d ≤ (c.row j).x := by exact_mod_cast hx
  have hd' : (0 : ℝ) < c.d := by exact_mod_cast hd
  rw [abs_sub_comm, ← sub_div]
  apply le_trans _ (le_abs_self _)
  rw [le_div_iff₀ hd']
  linarith only [hx']

theorem fits_real {d x : ℤ} {w : Load} (hd : 0 < d) (h : fits d x w) :
    |(w.m : ℝ) / d - (w.f : ℝ) / d * ((x : ℝ) / d)| ≤ (w.f : ℝ) / d / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold fits at h
  have ht : 2 * |(w.m : ℝ) * d - (w.f : ℝ) * x| ≤ (w.f : ℝ) * d := by
    exact_mod_cast h
  have eq : (w.m : ℝ) / d - (w.f : ℝ) / d * ((x : ℝ) / d) =
      ((w.m : ℝ) * d - (w.f : ℝ) * x) / ((d : ℝ) * d) := by
    field_simp
  rw [eq, abs_div, abs_of_pos (mul_pos hd' hd')]
  field_simp
  linarith only [ht]

def key : Option (Fin n) → ℕ
  | none => n
  | some j => j.val

theorem key_inj : Function.Injective (key (n := n)) := by
  rintro (_ | i) (_ | j) he
  · rfl
  · exact (j.isLt.ne' he).elim
  · exact (i.isLt.ne he).elim
  · exact congrArg some (Fin.ext he)

theorem sparse_sum {α : Type} [Fintype α] (encode : α → ℕ) (hinj : Function.Injective encode)
    (ks : List ℕ) (w : ℕ → Load) (g : Load → ℤ) (gz : g ⟨0, 0⟩ = 0)
    (hu : ks.Nodup) (hv : ∀ k ∈ ks, ∃ i, encode i = k)
    (hs : ∀ i, encode i ∉ ks → w (encode i) = ⟨0, 0⟩) :
    ∑ i, g (w (encode i)) = total ks w g := by
  have sub : ks.toFinset ⊆ univ.image encode := by
    intro k hk
    obtain ⟨i, rfl⟩ := hv k (List.mem_toFinset.mp hk)
    exact mem_image_of_mem encode (mem_univ i)
  unfold total
  rw [← List.sum_toFinset (fun k => g (w k)) hu, ← sum_image (f := fun k => g (w k)) hinj.injOn]
  refine (sum_subset sub ?_).symm
  intro k hk hks
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  rw [hs i (mt List.mem_toFinset.mpr hks), gz]

theorem conserve (h : ∀ i, i < n → Good c i)
    (i : Fin n) (g : Load → ℤ) (gz : g ⟨0, 0⟩ = 0)
    (b : ℤ) (hb : balance c i g b = true) :
    ∑ j : Option (Fin n), (g (weight c i (key j)) : ℝ) / c.d =
      (b : ℝ) / c.d + ∑ k : Fin n, (g (weight c k i) : ℝ) / c.d := by
  have hi := h i i.isLt
  have ho : ∑ j : Option (Fin n), g (weight c i (key j)) =
      total (c.row i).out (weight c i) g := by
    refine sparse_sum key key_inj _ _ _ gz hi.uniqueOut ?_ (fun _ => missing c)
    intro j hj
    rcases (link_ok c hi hj).2.2 with ht | ht
    · exact ⟨none, ht.1.symm⟩
    · exact ⟨some ⟨j, ht.1⟩, rfl⟩
  have hin : ∑ k : Fin n, g (weight c k i) =
      total (c.row i).inc (fun k => weight c k i) g := by
    refine sparse_sum (α := Fin n) Fin.val Fin.val_injective _ (fun k => weight c k i) g gz hi.uniqueIn
      (fun k hk => ⟨⟨k, hi.validIn k hk⟩, rfl⟩) ?_
    intro k hk
    apply missing
    intro he
    rcases (link_ok c (h k k.isLt) he).2.2 with ht | ht
    · exact i.isLt.ne ht.1
    · exact hk ht.2.2.1
  simp only [balance, beq_iff_eq] at hb
  rw [← sum_div, ← sum_div, ← Int.cast_sum, ← Int.cast_sum, ho, hin, hb, Int.cast_add, add_div]

theorem top_real {a b : ℕ} {x d : ℤ} (hd : 0 < d) (hb : 0 < b)
    (h : 2 * (a : ℤ) * d ≤ (b : ℤ) * (2 * x + d)) :
    (a : ℝ) / b ≤ (x : ℝ) / d + 1 / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : 2 * (a : ℝ) * d ≤ (b : ℝ) * (2 * x + d) := by exact_mod_cast h
  field_simp
  linarith only [h']

noncomputable def pile (hd : 0 < c.d) (hn : 0 < n) (hz : (c.row 0).level = 1)
    (h : ∀ i, i < n → Good c i) : Pile (Fin n) where
  x i := ((c.row i).x : ℝ) / c.d
  L i := (c.row i).level
  f i j := ((weight c i (key j)).f : ℝ) / c.d
  m i j := ((weight c i (key j)).m : ℝ) / c.d
  low i := (h i i.isLt).height.1
  high i := by
    rw [Fintype.card_fin]
    exact (h i i.isLt).height.2
  gap i j hnij he := by
    rcases lt_or_gt_of_ne hnij with hij | hji
    · exact gap_one_way c hd h hij he
    · rw [abs_sub_comm]
      exact gap_one_way c hd h hji he.symm
  nonneg i j := by
    refine div_nonneg (Int.cast_nonneg ?_) (Int.cast_nonneg hd.le)
    by_cases hj : key j ∈ (c.row i).out
    · exact (link_ok c (h i i.isLt) hj).1
    · rw [missing c hj]
  onTable i hf := by
    by_cases hj : n ∈ (c.row i).out
    · rcases (link_ok c (h i i.isLt) hj).2.2 with ht | ht
      · exact ht.2.1
      · exact (lt_irrefl n ht.1).elim
    · exact (hf (by simp [key, missing c hj])).elim
  onBlock i j hf := by
    by_cases hj : j.val ∈ (c.row i).out
    · rcases (link_ok c (h i i.isLt) hj).2.2 with ht | ht
      · exact (j.isLt.ne ht.1).elim
      · exact ht.2.1
    · exact (hf (by simp [key, missing c hj])).elim
  source i j := by
    by_cases hj : key j ∈ (c.row i).out
    · exact fits_real hd (link_ok c (h i i.isLt) hj).2.1
    · simp [missing c hj]
  table i := by
    refine div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr ?_) (Int.cast_nonneg hd.le)
    by_cases hj : n ∈ (c.row i).out
    · rcases (link_ok c (h i i.isLt) hj).2.2 with ht | ht
      · exact ht.2.2
      · exact (lt_irrefl n ht.1).elim
    · simp [key, missing c hj]
  target i j := by
    by_cases hj : j.val ∈ (c.row i).out
    · rcases (link_ok c (h i i.isLt) hj).2.2 with ht | ht
      · exact (j.isLt.ne ht.1).elim
      · exact fits_real hd ht.2.2.2
    · simp [key, missing c hj]
  force i := by
    have hF := conserve c h i Load.f rfl c.d (h i i.isLt).force
    rw [div_self (ne_of_gt (Int.cast_pos.mpr hd : (0 : ℝ) < c.d))] at hF
    exact hF
  moment i := conserve c h i Load.m rfl _ (h i i.isLt).moment
  base := by
    refine ⟨⟨0, hn⟩, hz, ?_⟩
    intro i hi
    apply Fin.ext
    exact (h i i.isLt).prev.resolve_right (fun hp => hp.1.ne' hi)

theorem realize (a b : ℕ) (h : check c a b = true) : Realized n ((a : ℝ) / b) := by
  simp only [check, header, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hb, hm, hz, he⟩, hr⟩ := h
  have hg : ∀ i, i < n → Good c i := fun i hi =>
    run_good c hr i (Nat.zero_le _) (by simpa using hi)
  exact ⟨Fin n, inferInstance, inferInstance, pile c hd (by omega) hz hg,
    Fintype.card_fin n, ⟨c.mark, hm⟩, top_real hd hb he⟩

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows12_0 : ℕ → Row :=
  (branch 6
    (branch 3
      (branch 1
        (single 1 (-25168) [1, 2] 12 1200000 (-1))
        (branch 2
          (single 2 (-98049) [3] 0 247984 (-186404))
          (single 2 3831 [3, 4] 0 852016 211571)))
      (branch 4
        (double 3 (-79161) [5] 1 147984 (-88355) 2 197074 (-90987))
        (branch 5
          (single 3 38698 [5, 6] 2 554942 298727)
          (double 4 (-49708) [7] 3 245058 (-100181) 4 143494 (-16217)))))
    (branch 9
      (branch 7
        (single 4 82575 [7, 8] 4 311448 276246)
        (branch 8
          (double 5 7715 [9, 10] 5 288552 (-66690) 6 86656 28229)
          (single 5 142507 [10] 6 124792 165442)))
      (branch 10
        (single 6 (-41967) [11] 7 200000 (-83934))
        (branch 11
          (double 6 60693 [] 7 75208 37758 8 24792 22935)
          (single 7 (-41967) [] 9 100000 (-41967))))))

def cert12 : Cert 12 :=
  ⟨100000, 8, rows12_0⟩

theorem ok12 : check cert12 192507 100000 = true := by decide +kernel

theorem seed12 : Realized 12 (192507/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert12 192507 100000 ok12

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows14_0 : ℕ → Row :=
  (branch 7
    (branch 3
      (branch 1
        (single 1 (-216468) [1, 2] 14 14000000 (-13))
        (branch 2
          (single 2 (-1022942) [3] 0 3469459 (-2485746))
          (single 2 102779 [3, 4] 0 9530541 2702201)))
      (branch 5
        (branch 4
          (double 3 (-844123) [5] 1 2469459 (-1462804) 2 2542608 (-1009967))
          (single 3 474490 [5, 6] 2 5987933 3609389))
        (branch 6
          (double 4 (-523880) [7] 3 4012067 (-1628648) 4 1725791 (-44014))
          (single 4 929704 [7, 8] 4 3262142 3178913))))
    (branch 10
      (branch 8
        (double 5 104723 [9, 10] 5 4737858 (-1148782) 6 984982 423259)
        (branch 9
          (single 5 1538195 [10] 6 1277160 1825950)
          (single 6 (-315456) [11] 7 4000000 (-1261824))))
      (branch 12
        (branch 11
          (double 6 719333 [] 7 722840 431578 8 277160 287755)
          (single 7 (-315456) [12] 9 3000000 (-946368)))
        (branch 13
          (single 8 (-315456) [13] 11 2000000 (-630912))
          (single 9 (-315456) [] 12 1000000 (-315456))))))

def cert14 : Cert 14 :=
  ⟨1000000, 8, rows14_0⟩

theorem part14_0 : run cert14 0 7 = true := by decide +kernel

theorem part14_7 : run cert14 7 7 = true := by decide +kernel

theorem ok14 : check cert14 407639 200000 = true :=
  combine cert14 407639 200000 (by decide +kernel)
    (run_add cert14 0 7 7
      part14_0
      part14_7)

theorem seed14 : Realized 14 (407639/200000) := by
  simpa only [Nat.cast_ofNat] using realize cert14 407639 200000 ok14

def rows16_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-28258) [1, 2] 16 1600000 (-11))
          (single 2 (-103399) [3] 0 297890 (-233111)))
        (branch 3
          (single 2 (-3389) [3, 4] 0 1202110 261358)
          (double 3 (-91402) [5] 1 197890 (-129712) 2 248951 (-132904))))
      (branch 6
        (branch 5
          (single 3 25639 [5, 6] 2 853159 397651)
          (double 4 (-68850) [7] 3 346841 (-171214) 4 197668 (-48144)))
        (branch 7
          (single 4 60529 [7, 8] 4 555491 420156)
          (double 5 (-37729) [9] 5 444509 (-150508) 6 143821 15152))))
    (branch 12
      (branch 10
        (branch 9
          (single 5 104422 [9, 10] 6 311670 344475)
          (double 6 12756 [11, 12] 7 488330 (-97627) 8 86811 47253))
        (branch 11
          (single 6 164361 [12] 8 124859 192800)
          (single 7 (-27451) [13] 9 400000 (-109804))))
      (branch 14
        (branch 13
          (double 7 75113 [] 9 75141 46674 10 24859 28439)
          (single 8 (-27451) [14] 11 300000 (-82353)))
        (branch 15
          (single 9 (-27451) [15] 13 200000 (-54902))
          (single 10 (-27451) [] 14 100000 (-27451))))))

def cert16 : Cert 16 :=
  ⟨100000, 10, rows16_0⟩

theorem part16_0 : run cert16 0 8 = true := by decide +kernel

theorem part16_8 : run cert16 8 8 = true := by decide +kernel

theorem ok16 : check cert16 214361 100000 = true :=
  combine cert16 214361 100000 (by decide +kernel)
    (run_add cert16 0 8 8
      part16_0
      part16_8)

theorem seed16 : Realized 16 (214361/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert16 214361 100000 ok16

def rows18_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-25832) [1, 2] 18 1800000 (-13))
          (single 2 (-98896) [3] 0 385034 (-291969)))
        (branch 3
          (single 2 1114 [3, 4] 0 1314966 317788)
          (double 3 (-88335) [5] 1 285034 (-193073) 2 304345 (-148771))))
      (branch 6
        (branch 5
          (single 3 31864 [5, 6] 2 910621 465445)
          (double 4 (-67451) [7] 3 489379 (-253509) 4 230020 (-41707)))
        (branch 7
          (single 4 68105 [7, 8] 4 580601 475288)
          (double 5 (-31239) [9] 5 619399 (-227765) 6 160427 29055))))
    (branch 12
      (branch 10
        (branch 9
          (single 5 112960 [9, 10] 6 320174 378128)
          (double 6 13532 [11, 12] 7 679826 (-167471) 8 93623 58952))
        (branch 11
          (single 6 173434 [12] 8 126551 206216)
          (single 7 (-27491) [13] 9 600000 (-164946))))
      (branch 14
        (branch 13
          (double 7 75677 [] 9 73449 42895 10 26551 32782)
          (single 8 (-27491) [14] 11 500000 (-137455)))
        (branch 15
          (single 9 (-27491) [15] 13 400000 (-109964))
          (single 10 (-27491) [16] 14 300000 (-82473))))))

def rows18_16 : ℕ → Row :=
  (branch 17
    (single 11 (-27491) [17] 15 200000 (-54982))
    (single 12 (-27491) [] 16 100000 (-27491)))

def cert18 : Cert 18 :=
  ⟨100000, 10, (branch 16 rows18_0 rows18_16)⟩

theorem part18_0 : run cert18 0 9 = true := by decide +kernel

theorem part18_9 : run cert18 9 9 = true := by decide +kernel

theorem ok18 : check cert18 111717 50000 = true :=
  combine cert18 111717 50000 (by decide +kernel)
    (run_add cert18 0 9 9
      part18_0
      part18_9)

theorem seed18 : Realized 18 (111717/50000) := by
  simpa only [Nat.cast_ofNat] using realize cert18 111717 50000 ok18

def rows20_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-20837) [1, 2] 20 2000000 (-11))
          (single 2 (-87642) [3, 4] 0 533267 (-377740)))
        (branch 3
          (single 2 13068 [4, 5] 0 1366733 398566)
          (single 3 (-148214) [6] 1 127009 (-174807))))
      (branch 6
        (branch 5
          (double 3 (-45072) [6, 7] 1 306258 (-115291) 2 413398 (-152668))
          (single 3 54938 [7] 2 853335 538166))
        (branch 7
          (double 4 (-90645) [8] 3 27009 (-26593) 4 253421 (-240923))
          (double 4 17933 [8, 9] 4 366235 18036 5 753335 483228))))
    (branch 12
      (branch 10
        (branch 9
          (double 5 (-69104) [10] 6 180430 (-176871) 7 209288 (-67104))
          (single 5 45558 [10, 11] 7 810282 550435))
        (branch 11
          (double 6 (-42576) [12] 8 289718 (-174871) 9 173856 (-7712))
          (single 6 79356 [12, 13] 9 536426 512589)))
      (branch 14
        (branch 13
          (double 7 120 [14, 15] 10 363574 (-140007) 11 131309 38556)
          (single 7 122476 [15, 16] 11 305117 394677))
        (branch 15
          (single 8 (-49431) [17] 12 300000 (-148293))
          (double 8 51372 [18] 12 94883 46722 13 81578 59135)))))

def rows20_16 : ℕ → Row :=
  (branch 18
    (branch 17
      (single 8 181987 [18] 13 123539 213066)
      (single 9 (-49431) [19] 14 200000 (-98862)))
    (branch 19
      (double 9 85564 [] 15 76461 54485 16 23539 31079)
      (single 10 (-49431) [] 17 100000 (-49431))))

def cert20 : Cert 20 :=
  ⟨100000, 16, (branch 16 rows20_0 rows20_16)⟩

theorem part20_0 : run cert20 0 10 = true := by decide +kernel

theorem part20_10 : run cert20 10 10 = true := by decide +kernel

theorem ok20 : check cert20 231987 100000 = true :=
  combine cert20 231987 100000 (by decide +kernel)
    (run_add cert20 0 10 10
      part20_0
      part20_10)

theorem seed20 : Realized 20 (231987/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert20 231987 100000 ok20

def rows22_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-18092) [1, 2] 22 2200000 (-13))
          (single 2 (-82015) [3, 4] 0 651997 (-443945)))
        (branch 3
          (single 2 17995 [4, 5] 0 1448003 462024)
          (single 3 (-146258) [6] 1 185209 (-244493))))
      (branch 6
        (branch 5
          (double 3 (-38196) [6, 7] 1 366788 (-117437) 2 472545 (-151228))
          (single 3 61814 [7] 2 875458 595257))
        (branch 7
          (double 4 (-82093) [8] 3 85209 (-98235) 4 317740 (-280225))
          (double 4 23489 [8, 9] 4 421593 49756 5 775458 533443))))
    (branch 12
      (branch 10
        (branch 9
          (double 5 (-67545) [10] 6 302949 (-296367) 7 246500 (-65340))
          (single 5 52435 [10, 11] 7 850551 625050))
        (branch 11
          (double 6 (-45554) [12] 8 449449 (-294162) 9 196211 4788)
          (single 6 87261 [12, 13] 9 554340 567827)))
      (branch 14
        (branch 13
          (double 7 (-83) [14, 15] 10 545660 (-243820) 11 143063 53315)
          (single 7 131108 [15, 16] 11 311277 427251))
        (branch 15
          (single 8 (-46919) [17] 12 500000 (-234595))
          (double 8 53251 [18] 12 88723 44173 13 86497 70166)))))

def rows22_16 : ℕ → Row :=
  (branch 19
    (branch 17
      (single 8 191022 [18] 13 124780 225977)
      (branch 18
        (single 9 (-46919) [19] 14 400000 (-187676))
        (double 9 96043 [] 15 75220 61088 16 24780 34955)))
    (branch 20
      (single 10 (-46919) [20] 17 300000 (-140757))
      (branch 21
        (single 11 (-46919) [21] 19 200000 (-93838))
        (single 12 (-46919) [] 20 100000 (-46919)))))

def cert22 : Cert 22 :=
  ⟨100000, 16, (branch 16 rows22_0 rows22_16)⟩

theorem part22_0 : run cert22 0 11 = true := by decide +kernel

theorem part22_11 : run cert22 11 11 = true := by decide +kernel

theorem ok22 : check cert22 120511 50000 = true :=
  combine cert22 120511 50000 (by decide +kernel)
    (run_add cert22 0 11 11
      part22_0
      part22_11)

theorem seed22 : Realized 22 (120511/50000) := by
  simpa only [Nat.cast_ofNat] using realize cert22 120511 50000 ok22

def rows24_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-15810) [1, 2] 24 2400000 (-11))
          (single 2 (-77795) [3, 4] 0 770573 (-507103)))
        (branch 3
          (single 2 22215 [4, 5] 0 1529427 522902)
          (single 3 (-154505) [6] 1 242924 (-310434))))
      (branch 6
        (branch 5
          (double 3 (-32535) [6, 7] 1 427649 (-118874) 2 531576 (-147687))
          (single 3 67475 [7] 2 897851 648374))
        (branch 7
          (double 4 (-97976) [8] 3 142924 (-155929) 4 384086 (-316997))
          (double 4 28356 [8, 9] 4 475139 82971 5 797851 580899))))
    (branch 12
      (branch 10
        (branch 9
          (double 5 (-65225) [10] 6 427010 (-374950) 7 283593 (-61371))
          (single 5 58489 [10, 11] 7 889397 696885))
        (branch 11
          (double 6 (-37435) [12] 8 610603 (-371096) 9 218014 18519)
          (single 6 94245 [12, 13] 9 571383 619877)))
      (branch 14
        (branch 13
          (double 7 (-579) [14, 15] 10 728617 (-315142) 11 154315 68286)
          (single 7 138754 [15, 16] 11 317068 457346))
        (branch 15
          (single 8 (-40957) [17] 12 700000 (-286699))
          (double 8 59554 [18] 12 82932 40422 13 91133 80894)))))

def rows24_16 : ℕ → Row :=
  (branch 20
    (branch 18
      (branch 17
        (single 8 199035 [18] 13 125935 237698)
        (single 9 (-40957) [19] 14 600000 (-245742)))
      (branch 19
        (double 9 100425 [] 15 74065 61762 16 25935 38663)
        (single 10 (-40957) [20] 17 500000 (-204785))))
    (branch 22
      (branch 21
        (single 11 (-40957) [21] 19 400000 (-163828))
        (single 12 (-40957) [22] 20 300000 (-122871)))
      (branch 23
        (single 13 (-40957) [23] 21 200000 (-81914))
        (single 14 (-40957) [] 22 100000 (-40957)))))

def cert24 : Cert 24 :=
  ⟨100000, 16, (branch 16 rows24_0 rows24_16)⟩

theorem part24_0 : run cert24 0 12 = true := by decide +kernel

theorem part24_12 : run cert24 12 12 = true := by decide +kernel

theorem ok24 : check cert24 49807 20000 = true :=
  combine cert24 49807 20000 (by decide +kernel)
    (run_add cert24 0 12 12
      part24_0
      part24_12)

theorem seed24 : Realized 24 (49807/20000) := by
  simpa only [Nat.cast_ofNat] using realize cert24 49807 20000 ok24

def rows25_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-21810) [1, 2] 25 2500000 (-10))
          (single 2 (-91428) [3, 4] 0 654763 (-470174)))
        (branch 3
          (single 2 8582 [4, 5] 0 1745237 491974)
          (single 3 (-157839) [6] 1 148918 (-210602))))
      (branch 6
        (branch 5
          (double 3 (-57829) [6, 7] 1 405845 (-168144) 2 480417 (-198970))
          (single 3 42181 [7, 8] 2 1164820 682362))
        (branch 7
          (double 4 (-121629) [9] 3 48918 (-52763) 4 247726 (-267111))
          (double 4 (-15283) [9, 10] 4 538536 (-42174) 5 341377 (-26683)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 84727 [10] 5 723443 666864)
          (double 5 (-63626) [11] 6 196644 (-198245) 7 324338 (-211727)))
        (branch 11
          (double 5 43376 [11, 12] 7 455575 158153 8 623443 582137)
          (double 6 (-35982) [13] 9 420982 (-346346) 10 217256 (-14380))))
      (branch 14
        (branch 13
          (single 6 69272 [13, 14] 10 761762 711294)
          (double 7 (-13023) [15, 16] 11 538238 (-324744) 12 147277 28392))
        (branch 15
          (single 7 101734 [16, 17] 12 514485 613630)
          (single 8 (-62758) [18] 13 500000 (-313790))))))

def rows25_16 : ℕ → Row :=
  (branch 20
    (branch 18
      (branch 17
        (double 8 38662 [19] 13 85515 30461 14 117018 60548)
        (single 8 143915 [19, 20] 14 297467 451348))
      (branch 19
        (single 9 (-62758) [21] 15 400000 (-251032))
        (double 9 47707 [22] 16 102533 52347 17 75486 70903)))
    (branch 22
      (branch 21
        (single 9 202909 [22] 17 121981 236530)
        (single 10 (-62758) [23] 18 300000 (-188274)))
      (branch 23
        (double 10 109164 [] 19 78019 75543 20 21981 33621)
        (branch 24
          (single 11 (-62758) [24] 21 200000 (-125516))
          (single 12 (-62758) [] 23 100000 (-62758))))))

def cert25 : Cert 25 :=
  ⟨100000, 20, (branch 16 rows25_0 rows25_16)⟩

theorem part25_0 : run cert25 0 12 = true := by decide +kernel

theorem part25_12 : run cert25 12 6 = true := by decide +kernel

theorem part25_18 : run cert25 18 7 = true := by decide +kernel

theorem ok25 : check cert25 252909 100000 = true :=
  combine cert25 252909 100000 (by decide +kernel)
    (run_add cert25 0 12 13
      part25_0
      (run_add cert25 12 6 7
        part25_12
        part25_18))

theorem seed25 : Realized 25 (252909/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert25 252909 100000 ok25

def rows26_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-22912) [1, 2] 26 2600000 (-8))
          (single 2 (-93038) [3, 4] 0 654297 (-477051)))
        (branch 3
          (single 2 6972 [4, 5] 0 1845703 499955)
          (single 3 (-158649) [6] 1 145456 (-208047))))
      (branch 6
        (branch 5
          (double 3 (-58639) [6, 7] 1 408841 (-175966) 2 501584 (-215810))
          (single 3 41371 [7, 8] 2 1244119 708793))
        (branch 7
          (double 4 (-120093) [9] 3 45456 (-49398) 4 263121 (-285843))
          (double 4 (-16042) [9, 10] 4 547304 (-47294) 5 377966 (-32607)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 83968 [10] 5 766153 700029)
          (double 5 (-63197) [11] 6 208577 (-215148) 7 344108 (-227244)))
        (branch 11
          (double 5 42482 [11, 12] 7 481162 163385 8 666153 616061)
          (double 6 (-38247) [13] 9 452685 (-379195) 10 231612 (-17403))))
      (branch 14
        (branch 13
          (single 6 70291 [13, 14] 10 815703 754367)
          (double 7 (-12279) [15, 16] 11 584297 (-358351) 12 176850 35895))
        (branch 15
          (single 7 104231 [16, 17] 12 538853 648181)
          (single 8 (-55397) [18] 13 600000 (-332382))))))

def rows26_16 : ℕ → Row :=
  (branch 21
    (branch 18
      (branch 17
        (double 8 45702 [19] 13 61147 22205 14 132897 72081)
        (single 8 147452 [19, 20] 14 305956 471869))
      (branch 19
        (single 9 (-55397) [21] 15 500000 (-276985))
        (branch 20
          (double 9 55387 [22] 16 94044 48584 17 82247 80162)
          (single 9 207018 [22] 17 123709 244255))))
    (branch 23
      (branch 22
        (single 10 (-55397) [23] 18 400000 (-221588))
        (double 10 110596 [] 19 76291 73359 20 23709 37237))
      (branch 24
        (single 11 (-55397) [24] 21 300000 (-166191))
        (branch 25
          (single 12 (-55397) [25] 23 200000 (-110794))
          (single 13 (-55397) [] 24 100000 (-55397))))))

def cert26 : Cert 26 :=
  ⟨100000, 20, (branch 16 rows26_0 rows26_16)⟩

theorem part26_0 : run cert26 0 6 = true := by decide +kernel

theorem part26_6 : run cert26 6 7 = true := by decide +kernel

theorem part26_13 : run cert26 13 6 = true := by decide +kernel

theorem part26_19 : run cert26 19 7 = true := by decide +kernel

theorem ok26 : check cert26 128509 50000 = true :=
  combine cert26 128509 50000 (by decide +kernel)
    (run_add cert26 0 13 13
      (run_add cert26 0 6 7
        part26_0
        part26_6)
      (run_add cert26 13 6 7
        part26_13
        part26_19))

theorem seed26 : Realized 26 (128509/50000) := by
  simpa only [Nat.cast_ofNat] using realize cert26 128509 50000 ok26

def rows27_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-23451) [1, 2] 27 2700000 (-14))
          (single 2 (-94726) [3, 4] 0 666835 (-489787)))
        (branch 3
          (single 2 6542 [4, 5] 0 1933165 513224)
          (single 3 (-158507) [6] 1 141540 (-204835))))
      (branch 6
        (branch 5
          (double 3 (-58497) [6, 7] 1 425295 (-190226) 2 529814 (-230240))
          (single 3 41513 [7, 8] 2 1303351 736922))
        (branch 7
          (double 4 (-118215) [9] 3 41540 (-46328) 4 289314 (-313886))
          (double 4 (-15432) [9, 10] 4 565795 (-48083) 5 405817 (-34429)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 84578 [10] 5 797534 729838)
          (double 5 (-61107) [11] 6 230854 (-241999) 7 368378 (-241027)))
        (branch 11
          (double 5 43066 [11, 12] 7 503234 173947 8 697534 645260)
          (double 6 (-35785) [13] 9 499232 (-421919) 10 248301 (-17207))))
      (branch 14
        (branch 13
          (single 6 72073 [13, 14] 10 852467 793348)
          (double 7 (-19850) [15, 16] 11 647533 (-403341) 12 197281 43552))
        (branch 15
          (single 7 106946 [16, 17] 12 555186 677723)
          (single 8 (-49312) [18] 13 700000 (-345184))))))

def rows27_16 : ℕ → Row :=
  (branch 21
    (branch 18
      (branch 17
        (double 8 50811 [19] 13 44814 5245 14 143620 81796)
        (single 8 150827 [19, 20] 14 311566 488981))
      (branch 19
        (single 9 (-49312) [21] 15 600000 (-295872))
        (branch 20
          (double 9 52599 [22] 16 88434 36230 17 86728 87456)
          (single 9 210759 [22] 17 124838 250698))))
    (branch 24
      (branch 22
        (single 10 (-49312) [23] 18 500000 (-246560))
        (branch 23
          (double 10 111026 [] 19 75162 71087 20 24838 39939)
          (single 11 (-49312) [24] 21 400000 (-197248))))
      (branch 25
        (single 12 (-49312) [25] 23 300000 (-147936))
        (branch 26
          (single 13 (-49312) [26] 24 200000 (-98624))
          (single 14 (-49312) [] 25 100000 (-49312))))))

def cert27 : Cert 27 :=
  ⟨100000, 20, (branch 16 rows27_0 rows27_16)⟩

theorem part27_0 : run cert27 0 6 = true := by decide +kernel

theorem part27_6 : run cert27 6 7 = true := by decide +kernel

theorem part27_13 : run cert27 13 7 = true := by decide +kernel

theorem part27_20 : run cert27 20 7 = true := by decide +kernel

theorem ok27 : check cert27 260759 100000 = true :=
  combine cert27 260759 100000 (by decide +kernel)
    (run_add cert27 0 13 14
      (run_add cert27 0 6 7
        part27_0
        part27_6)
      (run_add cert27 13 7 7
        part27_13
        part27_20))

theorem seed27 : Realized 27 (260759/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert27 260759 100000 ok27

def rows28_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-225403) [1, 2] 28 28000000 (-8))
          (single 2 (-928374) [3, 4] 0 7188718 (-5214709)))
        (branch 3
          (single 2 82105 [4, 5] 0 19811282 5440104)
          (single 3 (-1592201) [6] 1 1635250 (-2335738))))
      (branch 6
        (branch 5
          (double 3 (-561793) [6, 7] 1 4553468 (-1950597) 2 5592153 (-2336921))
          (single 3 438217 [7, 8] 2 13219129 7694920))
        (branch 7
          (double 4 (-1167955) [9] 3 635250 (-743537) 4 3160591 (-3355883))
          (double 4 (-127073) [9, 10] 4 5985030 (-369842) 5 4207497 (-259940)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 872937 [10] 5 8011632 7516643)
          (double 5 (-682957) [11] 6 2795841 (-2931465) 7 3930850 (-2464920)))
        (branch 11
          (double 5 454809 [11, 12] 7 5261677 1962211 8 7011632 6643706)
          (double 6 (-330512) [13] 9 5726691 (-4713428) 10 2612751 (-118063))))
      (branch 14
        (branch 13
          (single 6 749167 [13, 14] 10 8660558 8269171)
          (double 7 (-230405) [15, 16] 11 7339442 (-4500979) 12 2049318 510635))
        (branch 15
          (single 7 1101260 [16, 17] 12 5611240 7009369)
          (single 8 (-481250) [18] 13 8000000 (-3850000))))))

def rows28_16 : ℕ → Row :=
  (branch 22
    (branch 19
      (branch 17
        (double 8 531953 [19] 13 388760 90061 14 1475686 887281)
        (branch 18
          (single 8 1542461 [19, 20] 14 3135554 5020828)
          (single 9 (-481250) [21] 15 7000000 (-3368750))))
      (branch 20
        (double 9 628047 [22] 16 864446 445389 17 883420 920942)
        (branch 21
          (single 9 2143127 [22] 17 1252134 2557425)
          (single 10 (-481250) [23] 18 6000000 (-2887500)))))
    (branch 25
      (branch 23
        (double 10 1152582 [] 19 747866 738284 20 252134 414298)
        (branch 24
          (single 11 (-481250) [24] 21 5000000 (-2406250))
          (single 12 (-481250) [25] 23 4000000 (-1925000))))
      (branch 26
        (single 13 (-481250) [26] 24 3000000 (-1443750))
        (branch 27
          (single 14 (-481250) [27] 25 2000000 (-962500))
          (single 15 (-481250) [] 26 1000000 (-481250))))))

def cert28 : Cert 28 :=
  ⟨1000000, 20, (branch 16 rows28_0 rows28_16)⟩

theorem part28_0 : run cert28 0 7 = true := by decide +kernel

theorem part28_7 : run cert28 7 7 = true := by decide +kernel

theorem part28_14 : run cert28 14 7 = true := by decide +kernel

theorem part28_21 : run cert28 21 7 = true := by decide +kernel

theorem ok28 : check cert28 2643127 1000000 = true :=
  combine cert28 2643127 1000000 (by decide +kernel)
    (run_add cert28 0 14 14
      (run_add cert28 0 7 7
        part28_0
        part28_7)
      (run_add cert28 14 7 7
        part28_14
        part28_21))

theorem seed28 : Realized 28 (2643127/1000000) := by
  simpa only [Nat.cast_ofNat] using realize cert28 2643127 1000000 ok28

def rows29_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-21690) [1, 2] 29 2900000 (-7))
          (single 2 (-91099) [3, 4] 0 771006 (-552722)))
        (branch 3
          (single 2 9771 [4, 5] 0 2028994 574405)
          (single 3 (-158287) [6] 1 185844 (-262215))))
      (branch 6
        (branch 5
          (double 3 (-54025) [6, 7] 1 485162 (-199408) 2 588356 (-236678))
          (single 3 45985 [7, 8] 2 1340638 801312))
        (branch 7
          (double 4 (-117193) [9] 3 85844 (-103928) 4 342875 (-356667))
          (double 4 (-10167) [9, 10] 4 630643 (-25394) 5 435501 (-17476)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 89843 [10] 5 805137 772803)
          (double 5 (-66084) [11] 6 328719 (-343402) 7 417545 (-251215)))
        (branch 11
          (double 5 47756 [11, 12] 7 548599 218512 8 705137 682960)
          (double 6 (-35356) [13] 9 646264 (-528533) 10 274133 (-6141))))
      (branch 14
        (branch 13
          (single 6 77597 [13, 14] 10 879603 859857)
          (double 7 (-20714) [15, 16] 11 820397 (-499318) 12 212496 58657))
        (branch 15
          (single 7 113124 [16, 17] 12 567107 723603)
          (single 8 (-47148) [18] 13 900000 (-424332))))))

def rows29_16 : ℕ → Row :=
  (branch 22
    (branch 19
      (branch 17
        (double 8 54739 [19] 13 32893 4385 14 151486 95635)
        (branch 18
          (single 8 157470 [19, 20] 14 315621 514844)
          (single 9 (-47148) [21] 15 800000 (-377184))))
      (branch 20
        (double 9 62177 [22] 16 84379 45281 17 89973 96703)
        (branch 21
          (single 9 217660 [22] 17 125648 260671)
          (single 10 (-47148) [23] 18 700000 (-330036)))))
    (branch 25
      (branch 23
        (double 10 122818 [] 19 74352 79807 20 25648 43011)
        (branch 24
          (single 11 (-47148) [24] 21 600000 (-282888))
          (single 12 (-47148) [25] 23 500000 (-235740))))
      (branch 27
        (branch 26
          (single 13 (-47148) [26] 24 400000 (-188592))
          (single 14 (-47148) [27] 25 300000 (-141444)))
        (branch 28
          (single 15 (-47148) [28] 26 200000 (-94296))
          (single 16 (-47148) [] 27 100000 (-47148))))))

def cert29 : Cert 29 :=
  ⟨100000, 20, (branch 16 rows29_0 rows29_16)⟩

theorem part29_0 : run cert29 0 7 = true := by decide +kernel

theorem part29_7 : run cert29 7 7 = true := by decide +kernel

theorem part29_14 : run cert29 14 7 = true := by decide +kernel

theorem part29_21 : run cert29 21 8 = true := by decide +kernel

theorem ok29 : check cert29 13383 5000 = true :=
  combine cert29 13383 5000 (by decide +kernel)
    (run_add cert29 0 14 15
      (run_add cert29 0 7 7
        part29_0
        part29_7)
      (run_add cert29 14 7 8
        part29_14
        part29_21))

theorem seed29 : Realized 29 (13383/5000) := by
  simpa only [Nat.cast_ofNat] using realize cert29 13383 5000 ok29

def rows30_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-20884) [1, 2] 30 3000000 (-12))
          (single 2 (-89465) [3, 4] 0 823500 (-583717)))
        (branch 3
          (single 2 11253 [4, 5] 0 2076500 604589)
          (single 3 (-153854) [6] 1 208724 (-291087))))
      (branch 6
        (branch 5
          (double 3 (-51976) [6, 7] 1 514776 (-203165) 2 617329 (-239187))
          (single 3 48034 [7, 8] 2 1359171 832523))
        (branch 7
          (double 4 (-119624) [9] 3 108724 (-137233) 4 369987 (-377286))
          (double 4 (-7760) [9, 10] 4 662118 (-13090) 5 449932 (-8834)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 92250 [10] 5 809239 793323)
          (double 5 (-63084) [11] 6 378711 (-394895) 7 441652 (-255089)))
        (branch 11
          (double 5 49940 [11, 12] 7 570398 240925 8 709239 701073)
          (double 6 (-34632) [13] 9 720363 (-586900) 10 286868 (-163))))
      (branch 14
        (branch 13
          (single 6 80172 [13, 14] 10 892769 892221)
          (double 7 (-18669) [15, 16] 11 907231 (-552431) 12 219917 66364))
        (branch 15
          (single 7 116007 [16, 17] 12 572852 745685)
          (single 8 (-47116) [18] 13 1000000 (-471160))))))

def rows30_16 : ℕ → Row :=
  (branch 23
    (branch 19
      (branch 17
        (double 8 53796 [19] 13 27148 3762 14 155288 102511)
        (branch 18
          (single 8 160571 [19, 20] 14 317564 527167)
          (single 9 (-47116) [21] 15 900000 (-424044))))
      (branch 21
        (branch 20
          (double 9 68761 [22] 16 82436 52477 17 91530 101216)
          (single 9 220883 [22] 17 126034 265380))
        (branch 22
          (single 10 (-47116) [23] 18 800000 (-376928))
          (double 10 129429 [] 19 73966 84932 20 26034 44497))))
    (branch 26
      (branch 24
        (single 11 (-47116) [24] 21 700000 (-329812))
        (branch 25
          (single 12 (-47116) [25] 23 600000 (-282696))
          (single 13 (-47116) [26] 24 500000 (-235580))))
      (branch 28
        (branch 27
          (single 14 (-47116) [27] 25 400000 (-188464))
          (single 15 (-47116) [28] 26 300000 (-141348)))
        (branch 29
          (single 16 (-47116) [29] 27 200000 (-94232))
          (single 17 (-47116) [] 28 100000 (-47116))))))

def cert30 : Cert 30 :=
  ⟨100000, 20, (branch 16 rows30_0 rows30_16)⟩

theorem part30_0 : run cert30 0 7 = true := by decide +kernel

theorem part30_7 : run cert30 7 8 = true := by decide +kernel

theorem part30_15 : run cert30 15 7 = true := by decide +kernel

theorem part30_22 : run cert30 22 8 = true := by decide +kernel

theorem ok30 : check cert30 270883 100000 = true :=
  combine cert30 270883 100000 (by decide +kernel)
    (run_add cert30 0 15 15
      (run_add cert30 0 7 8
        part30_0
        part30_7)
      (run_add cert30 15 7 8
        part30_15
        part30_22))

theorem seed30 : Realized 30 (270883/100000) := by
  simpa only [Nat.cast_ofNat] using realize cert30 270883 100000 ok30

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows31_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-3004156) [1, 2] 31 310000000 (-10))
          (single 2 (-12124972) [3] 0 56871185 (-45520572)))
        (branch 3
          (single 2 (-607918) [3, 4] 0 243128815 48524718)
          (double 3 (-8126588) [5, 6] 1 46871185 (-33395600) 2 53259443 (-29867451))))
      (branch 6
        (branch 5
          (single 3 2208700 [6, 7] 2 179869372 79000087)
          (single 4 (-15506932) [8] 3 26956329 (-35384453)))
        (branch 7
          (double 4 (-4435776) [8, 9] 3 63174299 (-19752010) 4 45662353 (-12745721))
          (single 4 5564234 [9, 10] 4 124207019 89537108))))
    (branch 12
      (branch 10
        (branch 9
          (double 5 (-11597582) [11] 5 16956329 (-19877521) 6 33638557 (-31740578))
          (double 5 (-113897) [11, 12] 6 65198095 3678623 7 36678095 2069514))
        (branch 11
          (single 5 9886113 [12] 7 77528924 81903360)
          (double 6 (-6655431) [13] 8 40594886 (-40020517) 9 39029619 (-19959335))))
      (branch 14
        (branch 13
          (double 6 5664653 [13, 14] 9 52846571 25821369 10 67528924 72017247)
          (double 7 (-3222992) [15] 11 69624505 (-53324421) 12 25537677 1697380))
        (branch 15
          (single 7 8553077 [15, 16] 12 84837818 90476583)
          (double 8 (-979755) [17, 18] 13 85162182 (-48404049) 14 19504765 6930204)))))

def rows31_16 : ℕ → Row :=
  (branch 23
    (branch 19
      (branch 17
        (single 8 12030861 [18, 19] 14 55333053 74993302)
        (branch 18
          (single 9 (-4696475) [20] 15 90000000 (-42268275))
          (double 9 5884366 [21] 15 4666947 1774185 16 14243654 10014525)))
      (branch 21
        (branch 20
          (single 9 16412267 [21, 22] 16 31089399 52947916)
          (single 10 (-4696475) [23] 17 80000000 (-37571800)))
        (branch 22
          (double 10 6905691 [24] 18 8910601 5904344 19 8621536 9839137)
          (single 10 22401941 [24] 19 12467863 26696512))))
    (branch 27
      (branch 25
        (branch 24
          (single 11 (-4696475) [25] 20 70000000 (-32875325))
          (double 11 13132361 [] 21 7532137 8837790 22 2467863 4294571))
        (branch 26
          (single 12 (-4696475) [26] 23 60000000 (-28178850))
          (single 13 (-4696475) [27] 25 50000000 (-23482375))))
      (branch 29
        (branch 28
          (single 14 (-4696475) [28] 26 40000000 (-18785900))
          (single 15 (-4696475) [29] 27 30000000 (-14089425)))
        (branch 30
          (single 16 (-4696475) [30] 28 20000000 (-9392950))
          (single 17 (-4696475) [] 29 10000000 (-4696475))))))

def cert31 : Cert 31 :=
  ⟨10000000, 22, (branch 16 rows31_0 rows31_16)⟩

theorem part31_0 : run cert31 0 7 = true := by decide +kernel

theorem part31_7 : run cert31 7 8 = true := by decide +kernel

theorem part31_15 : run cert31 15 8 = true := by decide +kernel

theorem part31_23 : run cert31 23 8 = true := by decide +kernel

theorem ok31 : check cert31 27401941 10000000 = true :=
  combine cert31 27401941 10000000 (by decide +kernel)
    (run_add cert31 0 15 16
      (run_add cert31 0 7 8
        part31_0
        part31_7)
      (run_add cert31 15 8 8
        part31_15
        part31_23))

theorem seed31 : Realized 31 (27401941/10000000) := by
  simpa only [Nat.cast_ofNat] using realize cert31 27401941 10000000 ok31

def rows32_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-1559925) [1, 2] 32 320000000 (-8))
          (single 2 (-7786596) [3, 4] 0 105082399 (-68933258)))
        (branch 3
          (single 2 2213414 [4, 5] 0 204917601 70493175)
          (single 3 (-13348232) [6, 7] 1 34651036 (-44306870))))
      (branch 6
        (branch 5
          (double 3 (-3348222) [7, 8] 1 60431363 (-16839792) 2 72322366 (-20153241))
          (single 3 6651788 [8] 2 122595235 88433002))
        (branch 7
          (single 4 (-18530970) [9] 3 10379383 (-19044321))
          (double 4 (-8530960) [9, 10] 3 14271653 (-11914317) 4 53921004 (-45014440)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 2820232 [10, 11] 4 68832725 11369629 5 112595235 81781214)
          (double 5 (-15289133) [12] 6 379383 (-513351) 7 27850200 (-37683986)))
        (branch 11
          (double 5 (-4104640) [12, 13] 7 30342457 (-10713811) 8 43730023 (-9532123))
          (single 5 6066780 [13, 14] 8 127697937 99862734)))
      (branch 14
        (branch 13
          (double 6 (-11451803) [15] 9 18229583 (-22908204) 10 21878089 (-19919202))
          (double 6 198993 [15, 16] 10 42194391 3777908 11 36457769 3889253))
        (branch 15
          (single 6 10199003 [16] 11 81240168 89906701)
          (double 7 (-6891338) [17] 12 30107672 (-31375603) 13 28224043 (-13550372))))))

def rows32_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 6330299 [17, 18] 13 40428117 21018540 14 71240168 79707698)
          (double 8 (-3461197) [19] 15 48331715 (-38034637) 16 20797265 2766668))
        (branch 19
          (single 8 9088223 [19, 20] 16 80871020 91629271)
          (double 9 (-649253) [21, 22] 17 59128980 (-31806772) 18 17303622 7074115)))
      (branch 22
        (branch 21
          (single 9 12464416 [22, 23] 18 53567398 75466933)
          (single 10 (-4444471) [24] 19 60000000 (-26666826)))
        (branch 23
          (double 10 6113354 [25] 19 6432602 2583422 20 13085401 9767498)
          (single 10 16774015 [25, 26] 20 30481997 53235019))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-4444471) [27] 21 50000000 (-22222355))
          (double 11 6821390 [28] 22 9518003 6237566 23 8136528 9579971))
        (branch 27
          (single 11 22723930 [28] 23 12345469 26881033)
          (single 12 (-4444471) [29] 24 40000000 (-17777884))))
      (branch 30
        (branch 29
          (double 12 13153250 [] 25 7654531 8996147 26 2345469 4157103)
          (single 13 (-4444471) [30] 27 30000000 (-13333413)))
        (branch 31
          (single 14 (-4444471) [31] 29 20000000 (-8888942))
          (single 15 (-4444471) [] 30 10000000 (-4444471))))))

def cert32 : Cert 32 :=
  ⟨10000000, 26, (branch 16 rows32_0 rows32_16)⟩

theorem part32_0 : run cert32 0 8 = true := by decide +kernel

theorem part32_8 : run cert32 8 8 = true := by decide +kernel

theorem part32_16 : run cert32 16 8 = true := by decide +kernel

theorem part32_24 : run cert32 24 8 = true := by decide +kernel

theorem ok32 : check cert32 2772393 1000000 = true :=
  combine cert32 2772393 1000000 (by decide +kernel)
    (run_add cert32 0 16 16
      (run_add cert32 0 8 8
        part32_0
        part32_8)
      (run_add cert32 16 8 8
        part32_16
        part32_24))

theorem seed32 : Realized 32 (2772393/1000000) := by
  simpa only [Nat.cast_ofNat] using realize cert32 2772393 1000000 ok32

def rows33_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-1586370) [1, 2] 33 330000000 (-11))
          (single 2 (-7825934) [3, 4] 0 107649815 (-70902135)))
        (branch 3
          (single 2 2174076 [4, 5] 0 212350185 72488494)
          (single 3 (-13382260) [6, 7] 1 35481004 (-45507693))))
      (branch 6
        (branch 5
          (double 3 (-3382250) [7, 8] 1 62168811 (-17568508) 2 74853131 (-21152920))
          (single 3 6617760 [8] 2 127497054 91467338))
        (branch 7
          (single 4 (-18738247) [9] 3 10766592 (-19791420))
          (double 4 (-8738237) [9, 10] 3 14714412 (-12334013) 4 55888148 (-46846835)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 2887451 [10, 11] 4 71133794 11507657 5 117497054 84849578)
          (double 5 (-16159059) [12] 6 766592 (-1053173) 7 27787940 (-38175719)))
        (branch 11
          (double 5 (-3990582) [12, 13] 7 32814620 (-12266892) 8 47424423 (-10018630))
          (single 5 6219836 [13, 14] 8 131206425 103488414)))
      (branch 14
        (branch 13
          (double 6 (-11917227) [15] 9 18554532 (-23069833) 10 25384994 (-22822578))
          (double 6 419202 [15, 16] 10 44854049 4527638 11 38723043 4723586))
        (branch 15
          (single 6 10419212 [16] 11 82483382 92544992)
          (double 7 (-7905603) [17] 12 33939526 (-33975184) 13 31040894 (-14219195))))))

def rows33_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 6526255 [17, 18] 13 42536198 23051217 14 72483382 82125780)
          (double 8 (-3373194) [19] 15 54980420 (-40288776) 16 22397507 3418441))
        (branch 19
          (single 8 9342954 [19, 20] 16 82622073 95232301)
          (double 9 (-414775) [21, 22] 17 67377927 (-33497141) 18 18272157 7935524)))
      (branch 22
        (branch 21
          (single 9 12764820 [22, 23] 18 54349916 77953823)
          (single 10 (-3917728) [24] 19 70000000 (-27424096)))
        (branch 23
          (double 10 6657361 [25] 19 5650084 2277254 20 13597824 10558476)
          (single 10 17106651 [25, 26] 20 30752092 54630527))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-3917728) [27] 21 60000000 (-23506368))
          (double 11 7424249 [28] 22 9247908 6178369 23 8352048 10111542))
        (branch 27
          (single 11 23074391 [28] 23 12400044 27412334)
          (single 12 (-3917728) [29] 24 50000000 (-19588640))))
      (branch 30
        (branch 29
          (double 12 13203605 [] 25 7599956 8865662 26 2400044 4337943)
          (single 13 (-3917728) [30] 27 40000000 (-15670912)))
        (branch 31
          (single 14 (-3917728) [31] 29 30000000 (-11753184))
          (single 15 (-3917728) [32] 30 20000000 (-7835456))))))

def rows33_32 : ℕ → Row :=
  (single 16 (-3917728) [] 31 10000000 (-3917728))

def cert33 : Cert 33 :=
  ⟨10000000, 26, (branch 16 rows33_0 (branch 32 rows33_16 rows33_32))⟩

theorem part33_0 : run cert33 0 8 = true := by decide +kernel

theorem part33_8 : run cert33 8 8 = true := by decide +kernel

theorem part33_16 : run cert33 16 8 = true := by decide +kernel

theorem part33_24 : run cert33 24 9 = true := by decide +kernel

theorem ok33 : check cert33 28074391 10000000 = true :=
  combine cert33 28074391 10000000 (by decide +kernel)
    (run_add cert33 0 16 17
      (run_add cert33 0 8 8
        part33_0
        part33_8)
      (run_add cert33 16 8 9
        part33_16
        part33_24))

theorem seed33 : Realized 33 (28074391/10000000) := by
  simpa only [Nat.cast_ofNat] using realize cert33 28074391 10000000 ok33

def rows34_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-1576363) [1, 2] 34 340000000 (-10))
          (single 2 (-7800130) [3, 4] 0 111403674 (-73263088)))
        (branch 3
          (single 2 2199880 [4, 5] 0 218596326 74839441)
          (single 3 (-13651284) [6, 7] 1 37068610 (-47448293))))
      (branch 6
        (branch 5
          (double 3 (-3310494) [7, 8] 1 64335064 (-18014665) 2 77547289 (-21714162))
          (single 3 6689516 [8] 2 131049037 94353723))
        (branch 7
          (single 4 (-18833931) [9] 3 10379187 (-19358506))
          (double 4 (-8833921) [9, 10] 3 16689423 (-14438503) 4 58699939 (-48782537)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 2996652 [10, 11] 4 73182414 12364204 5 121049037 87664207)
          (double 5 (-16633862) [12] 6 379187 (-524575) 7 29317352 (-40557384)))
        (branch 11
          (double 5 (-3851556) [12, 13] 7 36072010 (-13829735) 8 50291729 (-10075172))
          (single 5 6393564 [13, 14] 8 133939722 107106931)))
      (branch 14
        (branch 13
          (double 6 (-11442661) [15] 9 19696539 (-24448097) 10 28823302 (-25513096))
          (double 6 643905 [15, 16] 10 47540437 5459745 11 40498146 5643686))
        (branch 15
          (single 6 10643915 [16] 11 83441576 95069681)
          (double 7 (-8685637) [17] 12 38519841 (-38518532) 13 33584706 (-14629808))))))

def rows34_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 6730389 [17, 18] 13 44453877 25089334 14 73441576 84425766)
          (double 8 (-2922931) [19] 15 62104547 (-44462703) 16 23780852 4115023))
        (branch 19
          (single 8 9595704 [19, 20] 16 84114601 98669688)
          (double 9 (-335615) [21, 22] 17 75885399 (-37424749) 18 19101494 8778491)))
      (branch 22
        (branch 21
          (single 9 13055463 [22, 23] 18 55013107 80295493)
          (single 10 (-3782379) [24] 19 80000000 (-30259032)))
        (branch 23
          (double 10 6341675 [25] 19 4986893 1948389 20 14033220 11304419)
          (single 10 17424101 [25, 26] 20 30979887 55935611))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-3782379) [27] 21 70000000 (-26476653))
          (double 11 8090602 [28] 22 9020113 6911133 23 8534001 10602740))
        (branch 27
          (single 11 23406693 [28] 23 12445886 27908770)
          (single 12 (-3782379) [29] 24 60000000 (-22694274))))
      (branch 30
        (branch 29
          (double 12 13925348 [] 25 7554114 9423271 26 2445886 4502077)
          (single 13 (-3782379) [30] 27 50000000 (-18911895)))
        (branch 31
          (single 14 (-3782379) [31] 29 40000000 (-15129516))
          (single 15 (-3782379) [32] 30 30000000 (-11347137))))))

def rows34_32 : ℕ → Row :=
  (branch 33
    (single 16 (-3782379) [33] 31 20000000 (-7564758))
    (single 17 (-3782379) [] 32 10000000 (-3782379)))

def cert34 : Cert 34 :=
  ⟨10000000, 26, (branch 16 rows34_0 (branch 32 rows34_16 rows34_32))⟩

theorem part34_0 : run cert34 0 8 = true := by decide +kernel

theorem part34_8 : run cert34 8 9 = true := by decide +kernel

theorem part34_17 : run cert34 17 8 = true := by decide +kernel

theorem part34_25 : run cert34 25 9 = true := by decide +kernel

theorem ok34 : check cert34 28406693 10000000 = true :=
  combine cert34 28406693 10000000 (by decide +kernel)
    (run_add cert34 0 17 17
      (run_add cert34 0 8 9
        part34_0
        part34_8)
      (run_add cert34 17 8 9
        part34_17
        part34_25))

theorem seed34 : Realized 34 (28406693/10000000) := by
  simpa only [Nat.cast_ofNat] using realize cert34 28406693 10000000 ok34

def rows35_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-1549701) [1, 2] 35 350000000 (-11))
          (single 2 (-7761748) [3, 4] 0 115760460 (-75819635)))
        (branch 3
          (single 2 2264070 [4, 5] 0 224239540 77369325)
          (single 3 (-13900686) [6, 7] 1 38849508 (-49578755))))
      (branch 6
        (branch 5
          (double 3 (-3212125) [7, 8] 1 66910952 (-18479132) 2 80519849 (-22029655))
          (single 3 6787885 [8] 2 133719691 97134910))
        (branch 7
          (single 4 (-18900680) [9] 3 10000029 (-18900730))
          (double 4 (-8844517) [9, 10] 3 18849479 (-16777339) 4 61867573 (-50806414)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 3117960 [10, 11] 4 75563228 13509752 5 123719691 90347025)
          (double 5 (-15849793) [12] 6 29 (-50) 7 31551947 (-43682136)))
        (branch 11
          (double 5 (-3696951) [12, 13] 7 39165105 (-15057100) 8 52920301 (-9959801))
          (single 5 6570934 [13, 14] 8 136362618 110698618)))
      (branch 14
        (branch 13
          (double 6 (-13264065) [15] 9 21551976 (-27832393) 10 32016077 (-27844216))
          (double 6 865812 [15, 16] 10 50069329 6524266 11 42085663 6611390))
        (branch 15
          (single 6 10865822 [16] 11 84276955 97516294)
          (double 7 (-8981347) [17] 12 43568053 (-42412544) 13 35920727 (-14850295))))))

def rows35_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 6933943 [17, 18] 13 46234265 27120139 14 74276955 86650472)
          (double 8 (-2487399) [19] 15 69488780 (-48281492) 16 25046792 4843916))
        (branch 19
          (single 8 9842135 [19, 20] 16 85464428 101992752)
          (double 9 (-83749) [21, 22] 17 84535572 (-40950177) 18 19854703 9613923)))
      (branch 22
        (branch 21
          (single 9 13335370 [22, 23] 18 55609725 82536694)
          (single 10 (-3672614) [24] 19 90000000 (-33053526)))
        (branch 23
          (double 10 7580225 [25] 19 4390275 1801021 20 14425794 12024443)
          (single 10 17727735 [25, 26] 20 31183931 57176881))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-3672614) [27] 21 80000000 (-29380912))
          (double 11 8128801 [28] 22 8816069 6245239 23 8697131 11069488))
        (branch 27
          (single 11 23723490 [28] 23 12486800 28379658)
          (single 12 (-3672614) [29] 24 70000000 (-25708298))))
      (branch 30
        (branch 29
          (double 12 13842094 [] 25 7513200 9185926 26 2486800 4656168)
          (single 13 (-3672614) [30] 27 60000000 (-22035684)))
        (branch 31
          (single 14 (-3672614) [31] 29 50000000 (-18363070))
          (single 15 (-3672614) [32] 30 40000000 (-14690456))))))

def rows35_32 : ℕ → Row :=
  (branch 33
    (single 16 (-3672614) [33] 31 30000000 (-11017842))
    (branch 34
      (single 17 (-3672614) [34] 32 20000000 (-7345228))
      (single 18 (-3672614) [] 33 10000000 (-3672614))))

def cert35 : Cert 35 :=
  ⟨10000000, 26, (branch 16 rows35_0 (branch 32 rows35_16 rows35_32))⟩

theorem part35_0 : run cert35 0 8 = true := by decide +kernel

theorem part35_8 : run cert35 8 9 = true := by decide +kernel

theorem part35_17 : run cert35 17 9 = true := by decide +kernel

theorem part35_26 : run cert35 26 9 = true := by decide +kernel

theorem ok35 : check cert35 2872349 1000000 = true :=
  combine cert35 2872349 1000000 (by decide +kernel)
    (run_add cert35 0 17 18
      (run_add cert35 0 8 9
        part35_0
        part35_8)
      (run_add cert35 17 9 9
        part35_17
        part35_26))

theorem seed35 : Realized 35 (2872349/1000000) := by
  simpa only [Nat.cast_ofNat] using realize cert35 2872349 1000000 ok35

def rows36_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-1477809) [1, 2] 36 360000000 (-13))
          (single 2 (-7622337) [3, 4] 0 121798886 (-78898982)))
        (branch 3
          (single 2 2394718 [4, 5] 0 228201114 80376778)
          (single 3 (-13719641) [6, 7] 1 41959214 (-52962322))))
      (branch 6
        (branch 5
          (double 3 (-3033114) [7, 8] 1 69839672 (-18314323) 2 83371520 (-21720618))
          (single 3 6966896 [8] 2 134829594 99702678))
        (branch 7
          (single 4 (-19262047) [9] 3 11375396 (-21294322))
          (double 4 (-8625313) [9, 10] 3 20583818 (-17948359) 4 65169832 (-52351661)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 3287010 [10, 11] 4 78041360 15349834 5 124829594 92735782)
          (double 5 (-17185748) [12] 6 1375396 (-2032275) 7 34211634 (-46614414)))
        (branch 11
          (double 5 (-3469657) [12, 13] 7 41542016 (-15060293) 8 55033749 (-9427215))
          (single 5 6781420 [13, 14] 8 137837205 114225821)))
      (branch 14
        (branch 13
          (double 6 (-12716088) [15] 9 25587030 (-31460941) 10 34266914 (-29022890))
          (double 6 1113989 [15, 16] 10 52308851 8005039 11 43165983 7689686))
        (branch 15
          (single 6 11113999 [16] 11 84671222 99754715)
          (double 7 (-8700397) [17] 12 49853944 (-47767743) 13 37678487 (-14641890))))))

def rows36_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 7155214 [17, 18] 13 47796347 29222626 14 74671222 88640716)
          (double 8 (-2257721) [19] 15 77532431 (-53709236) 16 25998603 5603264))
        (branch 19
          (single 8 10094653 [19, 20] 16 86468966 105104864)
          (double 9 97234 [21, 22] 17 93531034 (-45848251) 18 20417042 10401785)))
      (branch 22
        (branch 21
          (single 9 13612336 [22, 23] 18 56051924 84608426)
          (single 10 (-3734625) [24] 19 100000000 (-37346250)))
        (branch 23
          (double 10 7257078 [25] 19 3948076 1802550 20 14717300 12675044)
          (single 10 18022051 [25, 26] 20 31334624 58321046))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-3734625) [27] 21 90000000 (-33611625))
          (double 11 8731016 [28] 22 8665376 7220516 23 8817686 11482445))
        (branch 27
          (single 11 24027448 [28] 23 12516938 28816550)
          (single 12 (-3734625) [29] 24 80000000 (-29877000))))
      (branch 30
        (branch 29
          (double 12 14761047 [] 25 7483062 9971945 26 2516938 4789102)
          (single 13 (-3734625) [30] 27 70000000 (-26142375)))
        (branch 31
          (single 14 (-3734625) [31] 29 60000000 (-22407750))
          (single 15 (-3734625) [32] 30 50000000 (-18673125))))))

def rows36_32 : ℕ → Row :=
  (branch 34
    (branch 33
      (single 16 (-3734625) [33] 31 40000000 (-14938500))
      (single 17 (-3734625) [34] 32 30000000 (-11203875)))
    (branch 35
      (single 18 (-3734625) [35] 33 20000000 (-7469250))
      (single 19 (-3734625) [] 34 10000000 (-3734625))))

def cert36 : Cert 36 :=
  ⟨10000000, 26, (branch 16 rows36_0 (branch 32 rows36_16 rows36_32))⟩

theorem part36_0 : run cert36 0 9 = true := by decide +kernel

theorem part36_9 : run cert36 9 9 = true := by decide +kernel

theorem part36_18 : run cert36 18 9 = true := by decide +kernel

theorem part36_27 : run cert36 27 9 = true := by decide +kernel

theorem ok36 : check cert36 3628431 1250000 = true :=
  combine cert36 3628431 1250000 (by decide +kernel)
    (run_add cert36 0 18 18
      (run_add cert36 0 9 9
        part36_0
        part36_9)
      (run_add cert36 18 9 9
        part36_18
        part36_27))

theorem seed36 : Realized 36 (3628431/1250000) := by
  simpa only [Nat.cast_ofNat] using realize cert36 3628431 1250000 ok36

def rows38_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-15024657) [1, 2] 38 3800000000 (-99))
          (single 2 (-76940360) [3, 4] 0 1279063133 (-831706316)))
        (branch 3
          (single 2 23675691 [4, 5] 0 2420936867 846730874)
          (single 3 (-139360371) [6, 7] 1 437122102 (-554884271))))
      (branch 6
        (branch 5
          (double 3 (-30625350) [7, 8] 1 741941031 (-199881685) 2 886911090 (-233473116))
          (single 3 69374750 [8] 2 1434025777 1056528299))
        (branch 7
          (single 4 (-195604309) [9] 3 114270337 (-216382635))
          (double 4 (-88224117) [9, 10] 3 222851765 (-199141265) 4 698939202 (-563522076)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 33215987 [10, 11] 4 829912919 160792625 5 1334025777 987153549)
          (double 5 (-175157222) [12] 6 14270337 (-20778326) 7 360316879 (-498044727)))
        (branch 11
          (double 5 (-34759564) [12, 13] 7 461474088 (-176394497) 8 602796768 (-101173389))
          (single 5 69144239 [13, 14] 8 1461141928 1215903576)))
      (branch 14
        (branch 13
          (double 6 (-134759464) [15] 9 274587216 (-343665831) 10 389767410 (-330365055))
          (double 6 13197882 [15, 16] 10 574503446 87556733 11 474962849 90928120))
        (branch 15
          (single 6 113197982 [16] 11 886179079 1055831217)
          (double 7 (-86802018) [17] 12 564354626 (-539271422) 13 434755615 (-159999176))))))

def rows38_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 74813334 [17, 18] 13 514710680 325286147 14 786179079 942633235)
          (double 8 (-25186566) [19] 15 899110241 (-612468580) 16 305764494 75870465))
        (branch 19
          (single 8 103713056 [19, 20] 16 895125265 1117235583)
          (double 9 3713156 [21, 22] 17 1104874735 (-511411549) 18 208688813 112093238)))
      (branch 22
        (branch 21
          (single 9 140263410 [22, 23] 18 586436452 901429289)
          (single 10 (-34128555) [24] 19 1200000000 (-409542660)))
        (branch 23
          (double 10 71655421 [25] 19 13563548 6511193 20 164344700 148343229)
          (single 10 185339868 [25, 26] 20 322091752 612822650))))
    (branch 28
      (branch 26
        (branch 25
          (single 11 (-34128555) [27] 21 1100000000 (-375414105))
          (double 11 103966776 [28] 22 77908248 83199001 23 95187655 128826948))
        (branch 27
          (single 11 245939879 [28] 23 126904097 298655834)
          (single 12 (-34128555) [29] 24 1000000000 (-341285550))))
      (branch 30
        (branch 29
          (double 12 160775128 [] 25 73095903 108059173 26 26904097 52715955)
          (single 13 (-34128555) [30] 27 900000000 (-307156995)))
        (branch 31
          (single 14 (-34128555) [31] 29 800000000 (-273028440))
          (single 15 (-34128555) [32] 30 700000000 (-238899885))))))

def rows38_32 : ℕ → Row :=
  (branch 35
    (branch 33
      (single 16 (-34128555) [33] 31 600000000 (-204771330))
      (branch 34
        (single 17 (-34128555) [34] 32 500000000 (-170642775))
        (single 18 (-34128555) [35] 33 400000000 (-136514220))))
    (branch 36
      (single 19 (-34128555) [36] 34 300000000 (-102385665))
      (branch 37
        (single 20 (-34128555) [37] 35 200000000 (-68257110))
        (single 21 (-34128555) [] 36 100000000 (-34128555)))))

def cert38 : Cert 38 :=
  ⟨100000000, 26, (branch 16 rows38_0 (branch 32 rows38_16 rows38_32))⟩

theorem part38_0 : run cert38 0 9 = true := by decide +kernel

theorem part38_9 : run cert38 9 10 = true := by decide +kernel

theorem part38_19 : run cert38 19 9 = true := by decide +kernel

theorem part38_28 : run cert38 28 10 = true := by decide +kernel

theorem ok38 : check cert38 295939879 100000000 = true :=
  combine cert38 295939879 100000000 (by decide +kernel)
    (run_add cert38 0 19 19
      (run_add cert38 0 9 10
        part38_0
        part38_9)
      (run_add cert38 19 9 10
        part38_19
        part38_28))

theorem seed38 : Realized 38 (295939879/100000000) := by
  simpa only [Nat.cast_ofNat] using realize cert38 295939879 100000000 ok38

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows41_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-26429895) [1, 2] 41 4100000000 (-107))
          (single 2 (-101318171) [3, 4] 0 916374393 (-700383890)))
        (branch 3
          (single 2 408387 [4, 5] 0 3083625607 726813678)
          (single 3 (-173558374) [6] 1 180117310 (-272550120))))
      (branch 6
        (branch 5
          (double 3 (-68377253) [6, 7] 1 636257083 (-326515599) 2 777592237 (-385620434))
          (single 3 31622847 [7, 8] 2 2206033370 1112025725))
        (branch 7
          (double 4 (-134661370) [9, 10] 3 80117310 (-98991746) 4 402309371 (-476242680))
          (double 4 (-26285852) [10, 11] 4 911539949 (-167516100) 5 638601516 (-117356677)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 73714248 [11] 5 1467431854 1197759555)
          (single 5 (-191854955) [12] 6 116805390 (-215694333)))
        (branch 11
          (double 5 (-91854855) [12, 13] 6 265621291 (-224878723) 7 602475619 (-459603559))
          (double 5 32201201 [13, 14] 7 847665846 201016634 8 1367431854 1124045307)))
      (branch 14
        (branch 13
          (double 6 (-174490517) [15] 9 16805390 (-23839378) 10 271141581 (-384627396))
          (double 6 (-49030718) [15, 16] 10 496955329 (-208000031) 11 445774975 (-79342489)))
        (branch 15
          (single 6 57484860 [16, 17] 11 1669322725 1372203229)
          (double 7 (-148536003) [18] 12 187946971 (-233976257) 13 246480233 (-244091045))))))

def rows41_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 (-11316338) [18, 19] 13 596250071 5779243 14 372065958 27848714)
          (single 7 88683762 [19, 20] 14 1197256767 1286869655))
        (branch 19
          (double 8 (-111316238) [21] 15 334427204 (-329531299) 16 290952146 (-178401101))
          (double 8 30780154 [21, 22] 16 577363883 223345396 17 323531071 125154091)))
      (branch 22
        (branch 21
          (single 8 130780254 [22] 17 773725696 1073031802)
          (double 9 (-69219746) [23] 18 525379350 (-396616162) 19 329244845 (-63280252)))
        (branch 23
          (double 9 89856867 [23, 24] 19 471650109 380999585 20 673725696 942251548)
          (double 10 (-10143033) [25] 21 754624195 (-390676668) 22 228635582 91127081))))
    (branch 28
      (branch 26
        (branch 25
          (single 10 117234139 [25, 26] 22 816740223 1142267185)
          (double 11 17234254 [27, 28] 23 883259777 (-289406554) 24 173601290 116719428))
        (branch 27
          (single 11 151431991 [28, 29] 24 543138933 908313618)
          (single 12 (-25087767) [30] 25 900000000 (-225789903))))
      (branch 30
        (branch 29
          (double 12 79252274 [31] 25 56861067 35868523 26 135741949 137685863)
          (single 12 194835616 [31, 32] 26 307396984 619195764))
        (branch 31
          (single 13 (-25087767) [33] 27 800000000 (-200702136))
          (double 13 109413579 [34] 28 92603016 94302112 29 83421533 120824190)))))

def rows41_32 : ℕ → Row :=
  (branch 36
    (branch 34
      (branch 33
        (single 13 254504889 [34] 29 123975451 303535958)
        (single 14 (-25087767) [35] 30 700000000 (-175614369)))
      (branch 35
        (double 14 154743792 [] 31 76024549 105712723 32 23975451 49031069)
        (single 15 (-25087767) [36] 33 600000000 (-150526602))))
    (branch 38
      (branch 37
        (single 16 (-25087767) [37] 35 500000000 (-125438835))
        (single 17 (-25087767) [38] 36 400000000 (-100351068)))
      (branch 39
        (single 18 (-25087767) [39] 37 300000000 (-75263301))
        (branch 40
          (single 19 (-25087767) [40] 38 200000000 (-50175534))
          (single 20 (-25087767) [] 39 100000000 (-25087767))))))

def cert41 : Cert 41 :=
  ⟨100000000, 32, (branch 16 rows41_0 (branch 32 rows41_16 rows41_32))⟩

theorem part41_0 : run cert41 0 10 = true := by decide +kernel

theorem part41_10 : run cert41 10 10 = true := by decide +kernel

theorem part41_20 : run cert41 20 10 = true := by decide +kernel

theorem part41_30 : run cert41 30 11 = true := by decide +kernel

theorem ok41 : check cert41 304504889 100000000 = true :=
  combine cert41 304504889 100000000 (by decide +kernel)
    (run_add cert41 0 20 21
      (run_add cert41 0 10 10
        part41_0
        part41_10)
      (run_add cert41 20 10 11
        part41_20
        part41_30))

theorem seed41 : Realized 41 (304504889/100000000) := by
  simpa only [Nat.cast_ofNat] using realize cert41 304504889 100000000 ok41

def rows43_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-24922077) [1, 2] 43 4300000000 (-109))
          (single 2 (-98691350) [3, 4] 0 1028350809 (-770461681)))
        (branch 3
          (single 2 3498471 [4, 5] 0 3171649191 795383649)
          (single 3 (-175937487) [6] 1 219743793 (-326739912))))
      (branch 6
        (branch 5
          (double 3 (-63762757) [6, 7] 1 708607016 (-345030419) 2 851400164 (-395913994))
          (single 3 36237343 [7, 8] 2 2220249027 1187799172))
        (branch 7
          (double 4 (-132466194) [9, 10] 3 119743793 (-150802425) 4 476244420 (-541788680))
          (double 4 (-21163388) [10, 11] 4 983762760 (-135392976) 5 676884593 (-93157205)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 78836712 [11] 5 1443364434 1244719034)
          (single 5 (-199375899) [12] 6 151102308 (-275710530)))
        (branch 11
          (double 5 (-88041159) [12, 13] 6 344885905 (-284414381) 7 657424618 (-467845531))
          (double 5 36788246 [13, 14] 7 903222735 260458738 8 1343364434 1165882322)))
      (branch 14
        (branch 13
          (double 6 (-176159635) [15] 9 51102308 (-76334631) 10 320969370 (-443069740))
          (double 6 (-43591280) [15, 16] 10 581341153 (-221149013) 11 473432530 (-62548642)))
        (branch 15
          (single 6 63729764 [16, 17] 11 1673154639 1452101456)
          (double 7 (-143591180) [18] 12 272071678 (-343244736) 13 301295148 (-281985885))))))

def rows43_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 (-3728923) [18, 19] 13 653478535 41879510 14 400773356 55025336)
          (single 7 96271177 [19, 20] 14 1172381283 1333346356))
        (branch 19
          (double 8 (-103728823) [21] 15 473366826 (-481639441) 16 340908863 (-183166559))
          (double 8 42570296 [21, 22] 16 613343028 283800328 17 331509543 153393468)))
      (branch 22
        (branch 21
          (single 8 142570396 [22] 17 740871740 1083681711)
          (double 9 (-57429604) [23] 18 714275689 (-561077177) 19 387459023 (-28786960)))
        (branch 23
          (double 9 96848638 [23, 24] 19 457393548 423410460 20 640871740 941111315)
          (double 10 (-3151261) [25, 26] 21 1001734712 (-532434533) 22 198265836 92884939))))
    (branch 28
      (branch 26
        (branch 25
          (single 10 125463135 [26, 27] 22 799999452 1174788198)
          (single 11 (-39672590) [28] 23 1100000000 (-436398490)))
        (branch 27
          (double 11 60327510 [29] 23 548 157 24 178915918 135015660)
          (single 11 160327610 [29, 30] 24 521083534 914309403)))
      (branch 30
        (branch 29
          (single 12 (-39672590) [31] 25 1000000000 (-396725900))
          (double 12 80171114 [32] 26 78916466 74688307 27 131673142 145271930))
        (branch 31
          (single 12 201485973 [32, 33] 27 289410392 608709863)
          (single 13 (-39672590) [34] 28 900000000 (-357053310))))))

def rows43_32 : ℕ → Row :=
  (branch 37
    (branch 34
      (branch 33
        (double 13 125146922 [35] 29 110589608 139789123 30 69116678 104702173)
        (single 13 259920875 [35] 30 120293714 302521717))
      (branch 35
        (single 14 (-39672590) [36] 31 800000000 (-317380720))
        (branch 36
          (double 14 161945216 [] 32 79706286 119344374 33 20293714 42600842)
          (single 15 (-39672590) [37] 34 700000000 (-277708130)))))
    (branch 40
      (branch 38
        (single 16 (-39672590) [38] 36 600000000 (-238035540))
        (branch 39
          (single 17 (-39672590) [39] 37 500000000 (-198362950))
          (single 18 (-39672590) [40] 38 400000000 (-158690360))))
      (branch 41
        (single 19 (-39672590) [41] 39 300000000 (-119017770))
        (branch 42
          (single 20 (-39672590) [42] 40 200000000 (-79345180))
          (single 21 (-39672590) [] 41 100000000 (-39672590))))))

def cert43 : Cert 43 :=
  ⟨100000000, 33, (branch 16 rows43_0 (branch 32 rows43_16 rows43_32))⟩

theorem part43_0 : run cert43 0 10 = true := by decide +kernel

theorem part43_10 : run cert43 10 11 = true := by decide +kernel

theorem part43_21 : run cert43 21 11 = true := by decide +kernel

theorem part43_32 : run cert43 32 11 = true := by decide +kernel

theorem ok43 : check cert43 2479367 800000 = true :=
  combine cert43 2479367 800000 (by decide +kernel)
    (run_add cert43 0 21 22
      (run_add cert43 0 10 11
        part43_0
        part43_10)
      (run_add cert43 21 11 11
        part43_21
        part43_32))

theorem seed43 : Realized 43 (2479367/800000) := by
  simpa only [Nat.cast_ofNat] using realize cert43 2479367 800000 ok43

def rows46_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-2641752) [1, 2] 46 460000000 (-12))
          (single 2 (-10186425) [3, 4] 0 103479398 (-79076385)))
        (branch 3
          (single 2 105158 [4, 5] 0 346520602 81718125)
          (single 3 (-17736344) [6] 1 20407575 (-30991800))))
      (branch 6
        (branch 5
          (double 3 (-6735727) [6, 7] 1 73071823 (-37898160) 2 90186122 (-44144670))
          (single 3 3373900 [7, 8] 2 246334480 125757637))
        (branch 7
          (double 4 (-13884532) [9, 10] 3 10407575 (-13255456) 4 48705711 (-57159682))
          (double 4 (-2503328) [10, 11] 4 104552234 (-18147421) 5 75520404 (-12280359)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 7496682 [11] 5 160814076 134664096)
          (single 5 (-20007270) [12] 6 12895748 (-24353008)))
        (branch 11
          (double 5 (-10007260) [12, 13] 6 36217538 (-32177598) 7 70386007 (-52812921))
          (double 5 3457773 [13, 14] 7 99686631 24888469 8 150814076 127167414)))
      (branch 14
        (branch 13
          (double 6 (-18312750) [15] 9 2895748 (-4345738) 10 26611356 (-39936342))
          (double 6 (-5091904) [15, 16] 10 69992189 (-35046917) 11 54811916 (-8453235)))
        (branch 15
          (single 6 6544196 [16, 17] 11 185688791 157051345)
          (double 7 (-15091894) [18] 12 19507104 (-25969330) 13 37353154 (-37696434))))))

def rows46_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 (-139760) [18, 19] 13 77450951 (-711814) 14 52311428 8077919)
          (single 7 10335899 [19, 20] 14 123377363 142429230))
        (branch 19
          (double 8 (-10139750) [21] 15 46860258 (-48573870) 16 50701530 (-26059358))
          (double 8 5071487 [21, 22] 16 69060849 33565223 17 41781046 22293954)))
      (branch 22
        (branch 21
          (single 8 15071497 [22] 17 71596317 109799377)
          (double 9 (-4928503) [23] 18 87561788 (-64493478) 19 50775092 362985))
        (branch 23
          (double 9 10386975 [23, 24] 19 50066803 50424705 20 61596317 94727880)
          (double 10 386985 [25, 26] 21 128336880 (-59201990) 22 21663172 11669905))))
    (branch 28
      (branch 26
        (branch 25
          (single 10 13169601 [26, 27] 22 79999948 123095705)
          (single 11 (-3422792) [28] 23 140000000 (-47919088)))
        (branch 27
          (double 11 6577218 [29] 23 52 18 24 17261010 14101567)
          (single 11 16577228 [29, 30] 24 52738938 95824537)))
      (branch 30
        (branch 29
          (single 12 (-3422792) [31] 25 130000000 (-44496296))
          (double 12 9488242 [32] 26 7261062 7524367 27 12971471 15017378))
        (branch 31
          (single 12 20799133 [32, 33] 27 29767467 64229931)
          (single 13 (-3422792) [34] 28 120000000 (-41073504))))))

def rows46_32 : ℕ → Row :=
  (branch 39
    (branch 35
      (branch 33
        (double 13 12085052 [35] 29 10232533 13053503 30 7567552 11956085)
        (branch 34
          (single 13 26700727 [35] 30 12199915 31474713)
          (single 14 (-3422792) [36] 31 110000000 (-37650712))))
      (branch 37
        (branch 36
          (double 14 17698522 [] 32 7800085 12924536 33 2199915 4773986)
          (single 15 (-3422792) [37] 34 100000000 (-34227920)))
        (branch 38
          (single 16 (-3422792) [38] 36 90000000 (-30805128))
          (single 17 (-3422792) [39] 37 80000000 (-27382336)))))
    (branch 42
      (branch 40
        (single 18 (-3422792) [40] 38 70000000 (-23959544))
        (branch 41
          (single 19 (-3422792) [41] 39 60000000 (-20536752))
          (single 20 (-3422792) [42] 40 50000000 (-17113960))))
      (branch 44
        (branch 43
          (single 21 (-3422792) [43] 41 40000000 (-13691168))
          (single 22 (-3422792) [44] 42 30000000 (-10268376)))
        (branch 45
          (single 23 (-3422792) [45] 43 20000000 (-6845584))
          (single 24 (-3422792) [] 44 10000000 (-3422792))))))

def cert46 : Cert 46 :=
  ⟨10000000, 33, (branch 16 rows46_0 (branch 32 rows46_16 rows46_32))⟩

theorem part46_0 : run cert46 0 11 = true := by decide +kernel

theorem part46_11 : run cert46 11 12 = true := by decide +kernel

theorem part46_23 : run cert46 23 11 = true := by decide +kernel

theorem part46_34 : run cert46 34 12 = true := by decide +kernel

theorem ok46 : check cert46 31700727 10000000 = true :=
  combine cert46 31700727 10000000 (by decide +kernel)
    (run_add cert46 0 23 23
      (run_add cert46 0 11 12
        part46_0
        part46_11)
      (run_add cert46 23 11 12
        part46_23
        part46_34))

theorem seed46 : Realized 46 (31700727/10000000) := by
  simpa only [Nat.cast_ofNat] using realize cert46 31700727 10000000 ok46

def rows53_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-2573450) [1, 2] 53 530000000 (-12))
          (single 2 (-10109957) [3, 4] 0 123607159 (-93613254)))
        (branch 3
          (single 2 90250 [4, 5] 0 396392841 96186692)
          (single 3 (-18145353) [6] 1 25450531 (-38455632))))
      (branch 6
        (branch 5
          (double 3 (-6983224) [6, 7] 1 88156628 (-45047665) 2 100587178 (-49385777))
          (single 3 3053633 [7, 8] 2 285805663 145482219))
        (branch 7
          (double 4 (-14028376) [9, 10] 3 15450531 (-20310279) 4 52001314 (-62314330))
          (double 4 (-3527928) [10, 11] 4 126742492 (-25135888) 5 79695173 (-15511596)))))
    (branch 12
      (branch 10
        (branch 9
          (single 4 6472082 [11, 12] 5 196110490 157940182)
          (single 5 (-21039104) [13] 6 16726547 (-31827893)))
        (branch 11
          (double 5 (-9919390) [13, 14] 6 40725298 (-36768340) 7 66036596 (-56315523))
          (double 5 877948 [14, 15] 7 130401069 19195967 8 62039381 9132716)))
      (branch 14
        (branch 13
          (single 5 10877958 [15] 8 124071109 142335384)
          (double 6 (-18915176) [16] 9 6726547 (-10788789) 10 35563521 (-53058595)))
        (branch 15
          (double 6 (-5511086) [16, 17] 10 61198373 (-30105878) 11 79786820 (-32888529))
          (double 6 6524166 [17, 18] 11 102653630 60339264 12 114071109 131457426)))))

def rows53_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (double 7 (-15511076) [19] 13 32290068 (-44932208) 14 50788853 (-53384589))
          (double 7 (-1124141) [19, 20] 14 80196340 (-4098732) 15 52960490 8072066))
        (branch 19
          (single 7 9418758 [20, 21] 15 153764249 177200458)
          (double 8 (-11124131) [22] 16 73078921 (-82805721) 17 42636380 (-26111109))))
      (branch 22
        (branch 21
          (double 8 2876609 [22, 23] 17 80520450 31208584 18 39508496 17457858)
          (single 8 12876619 [23, 24] 18 104255753 150323842))
        (branch 23
          (double 9 (-7123381) [25] 19 105715301 (-97792699) 20 40875668 (-8679492))
          (double 9 7726535 [25, 26] 20 69153278 54469325 21 31050200 24457073))))
    (branch 28
      (branch 26
        (branch 25
          (single 9 17726545 [26] 21 63205553 112990150)
          (double 10 (-2273455) [27, 28] 22 136590969 (-99348810) 23 43597916 11887139))
        (branch 27
          (double 10 12904826 [28, 29] 23 46605562 59312724 24 53205553 95263605)
          (single 11 (-5011538) [30] 25 170000000 (-85196146))))
      (branch 30
        (branch 29
          (double 11 5419309 [31] 25 188885 7930 26 19133733 15124892)
          (single 11 15419319 [31, 32] 26 70677382 126546611))
        (branch 31
          (single 12 (-5011538) [33] 27 160000000 (-80184608))
          (double 12 7698524 [34] 28 9322618 9713513 29 12771791 13307347)))))

def rows53_32 : ℕ → Row :=
  (branch 40
    (branch 36
      (branch 34
        (branch 33
          (single 12 18430199 [34, 35] 29 47905591 97819945)
          (single 13 (-5011538) [36] 30 150000000 (-75173070)))
        (branch 35
          (double 13 10727428 [37] 31 12094409 15322336 32 9423810 12656375)
          (single 13 22484801 [37, 38] 32 28481781 66733371)))
      (branch 38
        (branch 37
          (single 14 (-5011538) [39] 33 140000000 (-70161532))
          (double 14 14288885 [40] 34 11518219 17251283 35 6548237 11449472))
        (branch 39
          (single 14 28294914 [40] 35 11933544 32799098)
          (single 15 (-5011538) [41] 36 130000000 (-65149994)))))
    (branch 44
      (branch 42
        (branch 41
          (double 15 18916054 [] 37 8066456 14411870 38 1933544 4504184)
          (single 16 (-5011538) [42] 39 120000000 (-60138456)))
        (branch 43
          (single 17 (-5011538) [43] 41 110000000 (-55126918))
          (single 18 (-5011538) [44] 42 100000000 (-50115380))))
      (branch 46
        (branch 45
          (single 19 (-5011538) [45] 43 90000000 (-45103842))
          (single 20 (-5011538) [46] 44 80000000 (-40092304)))
        (branch 47
          (single 21 (-5011538) [47] 45 70000000 (-35080766))
          (single 22 (-5011538) [48] 46 60000000 (-30069228))))))

def rows53_48 : ℕ → Row :=
  (branch 50
    (branch 49
      (single 23 (-5011538) [49] 47 50000000 (-25057690))
      (single 24 (-5011538) [50] 48 40000000 (-20046152)))
    (branch 51
      (single 25 (-5011538) [51] 49 30000000 (-15034614))
      (branch 52
        (single 26 (-5011538) [52] 50 20000000 (-10023076))
        (single 27 (-5011538) [] 51 10000000 (-5011538)))))

def cert53 : Cert 53 :=
  ⟨10000000, 38, (branch 32 (branch 16 rows53_0 rows53_16) (branch 48 rows53_32 rows53_48))⟩

theorem part53_0 : run cert53 0 6 = true := by decide +kernel

theorem part53_6 : run cert53 6 7 = true := by decide +kernel

theorem part53_13 : run cert53 13 6 = true := by decide +kernel

theorem part53_19 : run cert53 19 7 = true := by decide +kernel

theorem part53_26 : run cert53 26 6 = true := by decide +kernel

theorem part53_32 : run cert53 32 7 = true := by decide +kernel

theorem part53_39 : run cert53 39 7 = true := by decide +kernel

theorem part53_46 : run cert53 46 7 = true := by decide +kernel

theorem ok53 : check cert53 16647457 5000000 = true :=
  combine cert53 16647457 5000000 (by decide +kernel)
    (run_add cert53 0 26 27
      (run_add cert53 0 13 13
        (run_add cert53 0 6 7
          part53_0
          part53_6)
        (run_add cert53 13 6 7
          part53_13
          part53_19))
      (run_add cert53 26 13 14
        (run_add cert53 26 6 7
          part53_26
          part53_32)
        (run_add cert53 39 7 7
          part53_39
          part53_46)))

theorem seed53 : Realized 53 (16647457/5000000) := by
  simpa only [Nat.cast_ofNat] using realize cert53 16647457 5000000 ok53

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows70_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 (-20647806) [1, 2] 70 7000000000 (-104))
          (single 2 (-89956643) [3, 4] 0 2004653662 (-1416243734)))
        (branch 3
          (single 2 12002247 [4, 5] 0 4895346338 1436891436)
          (single 3 (-158463075) [6, 7] 1 565251425 (-791106819))))
      (branch 6
        (branch 5
          (double 3 (-50963986) [7, 8] 1 1339402237 (-535180272) 2 1548333264 (-588331756))
          (single 3 49182544 [8, 9] 2 3247013074 2013220945))
        (branch 7
          (single 4 (-219405832) [10] 3 128017741 (-266869619))
          (double 4 (-113223288) [10, 11] 3 337233684 (-365774125) 4 1045674672 (-1055754725)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 (-4961940) [11, 12] 4 1742060829 (-16793317) 5 1157249234 (-9459898))
          (single 4 95038160 [12] 5 1989763840 1973498299))
        (branch 11
          (double 5 (-178339636) [13, 14] 6 28017741 (-47463787) 7 497208716 (-811560314))
          (double 5 (-58974744) [14, 15] 7 785699640 (-496745248) 8 1282046225 (-704637375))))
      (branch 14
        (branch 13
          (double 5 61529834 [15, 16] 8 1517263838 683346100 9 1889763840 1878460139)
          (single 6 (-241288832) [17] 10 134950379 (-308145103)))
        (branch 15
          (double 6 (-121470593) [17, 18] 10 290276078 (-372539362) 11 965807714 (-1052486390))
          (double 6 3483286 [18, 19] 11 1001938151 (-89921489) 12 1188046061 136979835)))))

def rows70_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (single 6 103483386 [19] 12 2118981617 2363296570)
          (double 7 (-190179116) [20, 21] 13 34950379 (-66856271) 14 477295219 (-818420842)))
        (branch 19
          (double 7 (-58823308) [21, 22] 14 678788573 (-485134317) 15 1074217168 (-499690431))
          (double 7 74382600 [22, 23] 15 1015767044 543265491 16 2018981617 2259813184)))
      (branch 22
        (branch 21
          (single 8 (-247522566) [24] 17 117215764 (-281527685))
          (double 8 (-145084454) [24, 25] 17 295029834 (-413570312) 18 780151659 (-848986740)))
        (branch 23
          (double 8 4163460 [25, 26] 18 872854082 (-77014700) 19 921620621 224715174)
          (single 8 113845588 [26, 27] 19 2013128040 2503980901))))
    (branch 28
      (branch 26
        (branch 25
          (double 9 (-221183666) [28] 20 17215764 (-34005119) 21 190226602 (-371102428))
          (double 9 (-95836440) [28, 29] 21 784954891 (-746370170) 22 774249118 (-354888905)))
        (branch 27
          (double 9 60190641 [29, 30] 22 920225585 498425919 23 744440560 475292549)
          (single 9 160190741 [30] 23 1168687480 1914842764)))
      (branch 30
        (branch 29
          (double 10 (-190709069) [31] 24 107442366 (-183923881) 25 336575468 (-490849580))
          (double 10 (-21761918) [31, 32] 25 1122628541 (-514573055) 26 810587822 82604191))
        (branch 31
          (double 10 125265329 [32, 33] 26 754078323 830923636 27 1068687480 1754652023)
          (double 11 (-121761818) [34] 28 344017834 (-484064392) 29 927872095 (-665858707))))))

def rows70_32 : ℕ → Row :=
  (branch 40
    (branch 36
      (branch 34
        (branch 33
          (double 11 62264580 [34, 35] 29 905344268 255651761 30 559100809 420809161)
          (single 11 162264680 [35, 36] 30 1163664994 2039501169))
        (branch 35
          (double 12 (-37735320) [37] 31 1171889929 (-1028161281) 32 917592190 112538926)
          (double 12 105873485 [37, 38] 32 446852887 501657416 33 380548599 427221761)))
      (branch 38
        (branch 37
          (single 12 205873585 [38] 33 683116395 1450014728)
          (double 13 5873585 [39, 40] 34 1989482119 (-877887035) 35 310820350 173666257))
        (branch 39
          (double 13 163360704 [40, 41] 35 416581136 649339435 36 583116395 1244141143)
          (single 14 (-32282464) [42] 37 2200000000 (-710214208)))))
    (branch 44
      (branch 42
        (branch 41
          (double 14 89589087 [43] 37 302469 119845 38 189481108 214797217)
          (single 14 189589187 [43, 44] 38 710216423 1515322657))
        (branch 43
          (single 15 (-32282464) [45] 39 2100000000 (-677931744))
          (double 15 119327027 [46] 40 89783577 125327975 41 136279096 190230981)))
      (branch 46
        (branch 45
          (single 15 219333647 [46, 47] 41 473937327 1135502489)
          (single 16 (-32282464) [48] 42 2000000000 (-645649280)))
        (branch 47
          (double 16 137684469 [49] 43 126062673 196231929 44 90970198 154043255)
          (single 16 259628054 [49, 50] 44 282967129 762125587)))))

def rows70_48 : ℕ → Row :=
  (branch 56
    (branch 52
      (branch 50
        (branch 49
          (single 17 (-32282464) [51] 45 1900000000 (-613366816))
          (double 17 174648563 [52] 46 117032871 212590715 47 64020028 134204040))
        (branch 51
          (single 17 317592393 [52] 47 118947101 368293493)
          (single 18 (-32282464) [53] 48 1800000000 (-581084352))))
      (branch 54
        (branch 53
          (double 18 222847292 [] 49 81052899 172146192 50 18947101 50701100)
          (single 19 (-32282464) [54] 51 1700000000 (-548801888)))
        (branch 55
          (single 20 (-32282464) [55] 53 1600000000 (-516519424))
          (single 21 (-32282464) [56] 54 1500000000 (-484236960)))))
    (branch 60
      (branch 58
        (branch 57
          (single 22 (-32282464) [57] 55 1400000000 (-451954496))
          (single 23 (-32282464) [58] 56 1300000000 (-419672032)))
        (branch 59
          (single 24 (-32282464) [59] 57 1200000000 (-387389568))
          (single 25 (-32282464) [60] 58 1100000000 (-355107104))))
      (branch 62
        (branch 61
          (single 26 (-32282464) [61] 59 1000000000 (-322824640))
          (single 27 (-32282464) [62] 60 900000000 (-290542176)))
        (branch 63
          (single 28 (-32282464) [63] 61 800000000 (-258259712))
          (single 29 (-32282464) [64] 62 700000000 (-225977248))))))

def rows70_64 : ℕ → Row :=
  (branch 67
    (branch 65
      (single 30 (-32282464) [65] 63 600000000 (-193694784))
      (branch 66
        (single 31 (-32282464) [66] 64 500000000 (-161412320))
        (single 32 (-32282464) [67] 65 400000000 (-129129856))))
    (branch 68
      (single 33 (-32282464) [68] 66 300000000 (-96847392))
      (branch 69
        (single 34 (-32282464) [69] 67 200000000 (-64564928))
        (single 35 (-32282464) [] 68 100000000 (-32282464)))))

def cert70 : Cert 70 :=
  ⟨100000000, 50, (branch 32 (branch 16 rows70_0 rows70_16) (branch 48 rows70_32 (branch 64 rows70_48 rows70_64)))⟩

theorem part70_0 : run cert70 0 8 = true := by decide +kernel

theorem part70_8 : run cert70 8 9 = true := by decide +kernel

theorem part70_17 : run cert70 17 9 = true := by decide +kernel

theorem part70_26 : run cert70 26 9 = true := by decide +kernel

theorem part70_35 : run cert70 35 8 = true := by decide +kernel

theorem part70_43 : run cert70 43 9 = true := by decide +kernel

theorem part70_52 : run cert70 52 9 = true := by decide +kernel

theorem part70_61 : run cert70 61 9 = true := by decide +kernel

theorem ok70 : check cert70 367592393 100000000 = true :=
  combine cert70 367592393 100000000 (by decide +kernel)
    (run_add cert70 0 35 35
      (run_add cert70 0 17 18
        (run_add cert70 0 8 9
          part70_0
          part70_8)
        (run_add cert70 17 9 9
          part70_17
          part70_26))
      (run_add cert70 35 17 18
        (run_add cert70 35 8 9
          part70_35
          part70_43)
        (run_add cert70 52 9 9
          part70_52
          part70_61)))

theorem seed70 : Realized 70 (367592393/100000000) := by
  simpa only [Nat.cast_ofNat] using realize cert70 367592393 100000000 ok70

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows95_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 0 [1, 2] 95 115179520 0)
          (single 2 (-606208) [3, 4] 0 56983552 (-28491776)))
        (branch 3
          (single 2 606208 [4, 5] 0 56983552 28491776)
          (single 3 (-1212416) [6, 7] 1 27885568 (-27885568))))
      (branch 6
        (branch 5
          (double 3 0 [7, 8] 1 27885568 0 2 27885568 0)
          (single 3 1212416 [8, 9] 2 27885568 27885568))
        (branch 7
          (single 4 (-1818624) [10] 3 13336576 (-20004864))
          (double 4 (-606208) [10, 11] 3 13336576 (-6668288) 4 27279360 (-13639680)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 606208 [11, 12] 4 27279360 13639680 5 13336576 6668288)
          (single 4 1818624 [12] 5 13336576 20004864))
        (branch 11
          (double 5 (-1212416) [13, 14] 6 12124160 (-18186240) 7 19701760 (-19701760))
          (double 5 0 [14, 15] 7 19701760 0 8 19701760 0)))
      (branch 14
        (branch 13
          (double 5 1212416 [15, 16] 8 19701760 19701760 9 12124160 18186240)
          (single 6 (-1818624) [17] 10 21368832 (-32053248)))
        (branch 15
          (double 6 (-606208) [17, 18] 10 9244672 (-4622336) 11 19095552 (-9547776))
          (double 6 606208 [18, 19] 11 19095552 9547776 12 9244672 4622336)))))

def rows95_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (single 6 1818624 [19] 12 21368832 32053248)
          (double 7 (-1212416) [20, 21] 13 20156416 (-30234624) 14 13563904 (-13563904)))
        (branch 19
          (double 7 0 [21, 22] 14 13563904 0 15 13563904 0)
          (double 7 1212416 [22, 23] 15 13563904 13563904 16 20156416 30234624)))
      (branch 22
        (branch 21
          (single 8 (-1818624) [24, 25] 17 26332160 (-39498240))
          (double 8 (-606208) [25, 26] 17 6175744 (-3087872) 18 12957696 (-6478848)))
        (branch 23
          (double 8 606208 [26, 27] 18 12957696 6478848 19 6175744 3087872)
          (single 8 1818624 [27, 28] 19 26332160 39498240))))
    (branch 28
      (branch 26
        (branch 25
          (single 9 (-2424832) [29] 20 12559872 (-25119744))
          (double 9 (-1212416) [29, 30] 20 12559872 (-12559872) 21 8960512 (-8960512)))
        (branch 27
          (double 9 0 [30, 31] 21 8960512 0 22 8960512 0)
          (double 9 1212416 [31, 32] 22 8960512 8960512 23 12559872 12559872)))
      (branch 30
        (branch 29
          (single 9 2424832 [32] 23 12559872 25119744)
          (double 10 (-1818624) [33, 34] 24 11347456 (-22694912) 25 10153984 (-15230976)))
        (branch 31
          (double 10 (-606208) [34, 35] 25 10153984 (-5076992) 26 8354304 (-4177152))
          (double 10 606208 [35, 36] 26 8354304 4177152 27 10153984 5076992)))))

def rows95_32 : ℕ → Row :=
  (branch 40
    (branch 36
      (branch 34
        (branch 33
          (double 10 1818624 [36, 37] 27 10153984 15230976 28 11347456 22694912)
          (single 11 (-2424832) [38, 39] 29 15818240 (-31636480)))
        (branch 35
          (double 11 (-1212416) [39, 40] 29 4470784 (-4470784) 30 8647936 (-8647936))
          (double 11 0 [40, 41] 30 8647936 0 31 8647936 0)))
      (branch 38
        (branch 37
          (double 11 1212416 [41, 42] 31 8647936 8647936 32 4470784 4470784)
          (single 11 2424832 [42, 43] 32 15818240 31636480))
        (branch 39
          (single 12 (-3031040) [44] 33 7302912 (-18257280))
          (double 12 (-1818624) [44, 45] 33 7302912 (-10954368) 34 5953152 (-8929728)))))
    (branch 44
      (branch 42
        (branch 41
          (double 12 (-606208) [45, 46] 34 5953152 (-2976576) 35 8041728 (-4020864))
          (double 12 606208 [46, 47] 35 8041728 4020864 36 5953152 2976576))
        (branch 43
          (double 12 1818624 [47, 48] 36 5953152 8929728 37 7302912 10954368)
          (single 12 3031040 [48] 37 7302912 18257280)))
      (branch 46
        (branch 45
          (double 13 (-2424832) [49, 50] 38 6090496 (-15226240) 39 6021824 (-12043648))
          (double 13 (-1212416) [50, 51] 39 6021824 (-6021824) 40 6391232 (-6391232)))
        (branch 47
          (double 13 0 [51, 52] 40 6391232 0 41 8639296 2248064)
          (double 13 1212416 [52, 53] 41 4143168 4143168 42 6021824 6021824)))))

def rows95_48 : ℕ → Row :=
  (branch 56
    (branch 52
      (branch 50
        (branch 49
          (double 13 2424832 [53, 54] 42 6021824 12043648 43 6090496 15226240)
          (single 14 (-3031040) [55, 56] 44 8495200 (-21238000)))
        (branch 51
          (double 14 (-1818624) [56, 57] 44 2404704 (-3607056) 45 5600320 (-8400480))
          (double 14 (-606208) [57, 58] 45 5600320 (-2800160) 46 4660992 (-2330496))))
      (branch 54
        (branch 53
          (double 14 606208 [58, 59] 46 9157120 4578560 47 4476288 2238144)
          (double 14 1818624 [59, 60] 47 4476288 6714432 48 2404704 3607056))
        (branch 55
          (single 14 3031040 [60, 61] 48 8495200 21238000)
          (single 15 (-3637248) [62, 63] 49 3641392 (-10924176)))))
    (branch 60
      (branch 58
        (branch 57
          (double 15 (-2424832) [63, 64] 49 3641392 (-7282784) 50 3396304 (-6792608))
          (double 15 (-1212416) [64, 65] 50 3396304 (-3396304) 51 4524448 (-4524448)))
        (branch 59
          (double 15 0 [65, 66] 51 4524448 0 52 6210496 0)
          (double 15 1212416 [66, 67] 52 6210496 6210496 53 2834288 2834288)))
      (branch 62
        (branch 61
          (double 15 2424832 [67, 68] 53 2834288 5668576 54 3641392 7282784)
          (single 15 3637248 [68, 69] 54 3641392 10924176))
        (branch 63
          (single 16 (-4243456) [70] 55 1214488 (-4250708))
          (double 16 (-3031040) [70, 71] 55 1214488 (-3036220) 56 2912640 (-7281600))))))

def rows95_64 : ℕ → Row :=
  (branch 72
    (branch 68
      (branch 66
        (branch 65
          (double 16 (-1818624) [71, 72] 56 2912640 (-4368960) 57 3354168 (-5031252))
          (double 16 (-606208) [72, 73] 57 3354168 (-1677084) 58 4761264 (-2380632)))
        (branch 67
          (double 16 606208 [73, 74] 58 4761264 2380632 59 2578384 1289192)
          (double 16 1818624 [74, 75] 59 5253984 6543176 60 2631632 3947448)))
      (branch 70
        (branch 69
          (double 16 3031040 [75, 76] 60 2631632 6579080 61 1214488 3036220)
          (single 16 4243456 [76] 61 1214488 4250708))
        (branch 71
          (double 17 (-3637248) [77] 62 2072 (-7252) 63 1458392 (-4374140))
          (double 17 (-2424832) [77, 78] 63 1456320 (-2912640) 64 2527196 (-5054392)))))
    (branch 76
      (branch 74
        (branch 73
          (double 17 (-1212416) [78, 79] 64 2527196 (-2527196) 65 3451508 (-3451508))
          (double 17 0 [79, 80] 65 3451508 0 66 3063616 0))
        (branch 75
          (double 17 1212416 [80, 81] 66 3063616 3063616 67 4674400 4674400)
          (double 17 2424832 [81, 82] 67 1998800 3997600 68 1315816 2631632)))
      (branch 78
        (branch 77
          (double 17 3637248 [82] 68 1317888 3952628 69 2072 7252)
          (double 18 (-3031040) [83] 70 248048 (-744144) 71 1509574 (-3649911)))
        (branch 79
          (double 18 (-1818624) [83, 84] 71 1261526 (-1892289) 72 2383144 (-3574716))
          (double 18 (-606208) [84, 85] 72 2383144 (-1191572) 73 1010096 (-505048))))))

def rows95_80 : ℕ → Row :=
  (branch 87
    (branch 83
      (branch 81
        (double 18 606208 [85, 86] 73 4292612 505048 74 3262800 1631400)
        (branch 82
          (double 18 1818624 [86, 87] 74 3262800 4894200 75 997328 1495992)
          (double 18 3031040 [] 75 1104872 2708408 76 107544 322632)))
      (branch 85
        (branch 84
          (double 19 (-2424832) [88] 77 545206 (-1363015) 78 1488730 (-2704857))
          (double 19 (-1212416) [88] 78 943524 (-943524) 79 1090412 (-1090412)))
        (branch 86
          (double 19 0 [89, 90] 79 1090412 0 80 4812756 0)
          (double 19 1212416 [90, 91] 80 1530240 1530240 81 1523856 1523856))))
    (branch 91
      (branch 89
        (branch 88
          (single 19 2424832 [91] 81 1523856 3047712)
          (double 20 (-1818624) [92] 83 821520 (-1643040) 84 821520 (-821520)))
        (branch 90
          (single 20 (-606208) [92, 93] 85 2345376 (-1172688))
          (double 20 606208 [93, 94] 85 2345376 1172688 86 765120 382560)))
      (branch 93
        (branch 92
          (double 20 1818624 [94] 86 1076560 1459120 87 311440 622880)
          (double 21 (-1212416) [] 88 430624 (-645936) 89 781792 (-566480)))
        (branch 94
          (double 21 0 [] 89 351168 0 90 861248 0)
          (double 21 1212416 [] 90 1036832 949040 91 175584 263376)))))

def cert95 : Cert 95 :=
  ⟨1212416, 69, (branch 48 (branch 16 rows95_0 (branch 32 rows95_16 rows95_32)) (branch 64 rows95_48 (branch 80 rows95_64 rows95_80)))⟩

theorem part95_0 : run cert95 0 11 = true := by decide +kernel

theorem part95_11 : run cert95 11 12 = true := by decide +kernel

theorem part95_23 : run cert95 23 12 = true := by decide +kernel

theorem part95_35 : run cert95 35 12 = true := by decide +kernel

theorem part95_47 : run cert95 47 12 = true := by decide +kernel

theorem part95_59 : run cert95 59 12 = true := by decide +kernel

theorem part95_71 : run cert95 71 12 = true := by decide +kernel

theorem part95_83 : run cert95 83 12 = true := by decide +kernel

theorem ok95 : check cert95 4 1 = true :=
  combine cert95 4 1 (by decide +kernel)
    (run_add cert95 0 47 48
      (run_add cert95 0 23 24
        (run_add cert95 0 11 12
          part95_0
          part95_11)
        (run_add cert95 23 12 12
          part95_23
          part95_35))
      (run_add cert95 47 24 24
        (run_add cert95 47 12 12
          part95_47
          part95_59)
        (run_add cert95 71 12 12
          part95_71
          part95_83)))

theorem seed95 : Realized 95 4 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using realize cert95 4 1 ok95

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows131_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 0 [1, 2] 131 8035762176 0)
          (single 2 (-30670848) [3, 4] 0 3987210240 (-1993605120)))
        (branch 3
          (single 2 30670848 [4, 5] 0 3987210240 1993605120)
          (single 3 (-61341696) [6, 7] 1 1962934272 (-1962934272))))
      (branch 6
        (branch 5
          (double 3 0 [7, 8] 1 1962934272 0 2 1962934272 0)
          (single 3 61341696 [8, 9] 2 1962934272 1962934272))
        (branch 7
          (single 4 (-92012544) [10] 3 950796288 (-1426194432))
          (double 4 (-30670848) [10, 11] 3 950796288 (-475398144) 4 1932263424 (-966131712)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 30670848 [11, 12] 4 1932263424 966131712 5 950796288 475398144)
          (single 4 92012544 [12] 5 950796288 1426194432))
        (branch 11
          (double 5 (-61341696) [13, 14] 6 889454592 (-1334181888) 7 1410859008 (-1410859008))
          (double 5 0 [14, 15] 7 1410859008 0 8 1410859008 0)))
      (branch 14
        (branch 13
          (double 5 61341696 [15, 16] 8 1410859008 1410859008 9 889454592 1334181888)
          (single 6 (-92012544) [17] 10 1696333824 (-2412380160)))
        (branch 15
          (double 6 (-30670848) [17, 18] 10 542638080 (-271319040) 11 1380188160 (-690094080))
          (double 6 30670848 [18, 19] 11 1380188160 690094080 12 674758656 337379328)))))

def rows131_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (single 6 92012544 [19] 12 1564213248 2346319872)
          (double 7 (-61341696) [20, 21] 13 1634992128 (-2320367616) 14 930742272 (-930742272)))
        (branch 19
          (double 7 0 [21, 22] 14 930742272 0 15 996802560 0)
          (double 7 61341696 [22, 23] 15 996802560 996802560 16 1502871552 2254307328)))
      (branch 22
        (branch 21
          (single 8 (-92012544) [24] 17 1937571840 (-2906357760))
          (double 8 (-30670848) [24, 25] 17 566820864 (-283410432) 18 933101568 (-466550784)))
        (branch 23
          (double 8 30670848 [25, 26] 18 933101568 466550784 19 467730432 233865216)
          (single 8 92012544 [26] 19 1970601984 2955902976))))
    (branch 28
      (branch 26
        (branch 25
          (double 9 (-61341696) [27, 28] 20 1876230144 (-2814345216) 21 719290368 (-719290368))
          (double 9 0 [28, 29] 21 719290368 0 22 669745152 0))
        (branch 27
          (double 9 61341696 [29, 30] 22 669745152 669745152 23 1909260288 2863890432)
          (single 10 (-92012544) [31, 32] 24 2205204480 (-3307806720))))
      (branch 30
        (branch 29
          (double 10 (-30670848) [32, 33] 24 328974336 (-164487168) 25 663846912 (-331923456))
          (double 10 30670848 [33, 34] 25 663846912 331923456 26 304201728 152100864))
        (branch 31
          (single 10 92012544 [34, 35] 26 2213462016 3320193024)
          (single 11 (-122683392) [36] 27 1071931392 (-2143862784))))))

def rows131_32 : ℕ → Row :=
  (branch 40
    (branch 36
      (branch 34
        (branch 33
          (double 11 (-61341696) [36, 37] 27 1071931392 (-1071931392) 28 465739776 (-465739776))
          (double 11 0 [37, 38] 28 465739776 0 29 453353472 0))
        (branch 35
          (double 11 61341696 [38, 39] 29 453353472 453353472 30 1076060160 1076060160)
          (single 11 122683392 [39] 30 1076060160 2152120320)))
      (branch 38
        (branch 37
          (double 12 (-92012544) [40, 41] 31 1010589696 (-2021179392) 32 738164736 (-1107247104))
          (double 12 (-30670848) [41, 42] 32 738164736 (-369082368) 33 428875776 (-214437888)))
        (branch 39
          (double 12 30670848 [42, 43] 33 428875776 214437888 34 734035968 367017984)
          (double 12 92012544 [43, 44] 34 734035968 1101053952 35 1014718464 2029436928))))
    (branch 44
      (branch 42
        (branch 41
          (single 13 (-122683392) [45, 46] 36 1349001216 (-2698002432))
          (double 13 (-61341696) [46, 47] 36 338411520 (-338411520) 37 552849408 (-552849408)))
        (branch 43
          (double 13 0 [47, 48] 37 552849408 0 38 550785024 0)
          (double 13 61341696 [48, 49] 38 550785024 550785024 39 336347136 336347136)))
      (branch 46
        (branch 45
          (single 13 122683392 [49, 50] 39 1351065600 2702131200)
          (single 14 (-153354240) [51] 40 643829760 (-1609574400)))
        (branch 47
          (double 14 (-92012544) [51, 52] 40 643829760 (-965744640) 41 414959616 (-622439424))
          (double 14 (-30670848) [52, 53] 41 414959616 (-207479808) 42 521146368 (-260573184))))))

def rows131_48 : ℕ → Row :=
  (branch 56
    (branch 52
      (branch 50
        (branch 49
          (double 14 30670848 [53, 54] 42 521146368 260573184 43 412895232 206447616)
          (double 14 92012544 [54, 55] 43 412895232 619342848 44 644861952 967292928))
        (branch 51
          (single 14 153354240 [55] 44 644861952 1612154880)
          (double 15 (-122683392) [56, 57] 45 582488064 (-1456220160) 46 498723840 (-997447680))))
      (branch 54
        (branch 53
          (double 15 (-61341696) [57, 58] 46 498723840 (-498723840) 47 437382144 (-437382144))
          (double 15 0 [58, 59] 47 437382144 0 48 436349952 0))
        (branch 55
          (double 15 61341696 [59, 60] 48 436349952 436349952 49 498207744 498207744)
          (double 15 122683392 [60, 61] 49 498207744 996415488 50 583520256 1458800640))))
    (branch 60
      (branch 58
        (branch 57
          (single 16 (-153354240) [62, 63] 51 801179136 (-2002947840))
          (double 16 (-92012544) [63, 64] 51 218691072 (-328036608) 52 437382144 (-656073216)))
        (branch 59
          (double 16 (-30670848) [64, 65] 52 437382144 (-218691072) 53 146492416 (-73246208))
          (double 16 30670848 [65, 66] 53 665897984 73246208 54 436608000 218304000)))
      (branch 62
        (branch 61
          (double 16 92012544 [66, 67] 54 436608000 654912000 55 218433024 327649536)
          (single 16 153354240 [67, 68] 55 801953280 2004883200))
        (branch 63
          (single 17 (-184025088) [69] 56 369918720 (-1109756160))
          (double 17 (-122683392) [69, 70] 56 369918720 (-739837440) 57 297365760 (-594731520))))))

def rows131_64 : ℕ → Row :=
  (branch 72
    (branch 68
      (branch 66
        (branch 65
          (double 17 (-61341696) [70, 71] 57 297365760 (-297365760) 58 261266432 (-261266432))
          (double 17 0 [71, 72] 58 261266432 0 59 780284928 0))
        (branch 67
          (double 17 61341696 [72, 73] 59 260879360 260879360 60 296849664 296849664)
          (double 17 122683392 [73, 74] 60 296849664 593699328 61 370305792 740611584)))
      (branch 70
        (branch 69
          (single 17 184025088 [74] 61 370305792 1110917376)
          (double 18 (-153354240) [75, 76] 62 308577024 (-925731072) 63 302971392 (-757428480)))
        (branch 71
          (double 18 (-92012544) [76, 77] 63 302971392 (-454457088) 64 248645248 (-372967872))
          (double 18 (-30670848) [77, 78] 64 248645248 (-124322624) 65 490104832 (-245052416)))))
    (branch 76
      (branch 74
        (branch 73
          (double 18 30670848 [78, 79] 65 490104832 245052416 66 248193664 124096832)
          (double 18 92012544 [79, 80] 66 248193664 372290496 67 302906880 454360320))
        (branch 75
          (double 18 153354240 [80, 81] 67 302906880 757267200 68 308964096 926892288)
          (single 19 (-184025088) [82, 83] 69 429391872 (-1288175616))))
      (branch 78
        (branch 77
          (double 19 (-122683392) [83, 84] 69 120814848 (-241629696) 70 245137472 (-490274944))
          (double 19 (-61341696) [84, 85] 70 245137472 (-245137472) 71 338704192 (-338704192)))
        (branch 79
          (double 19 0 [85, 86] 71 338704192 0 72 338478400 0)
          (double 19 61341696 [86, 87] 72 338478400 338478400 73 244879424 244879424)))))

def rows131_80 : ℕ → Row :=
  (branch 88
    (branch 84
      (branch 82
        (branch 81
          (double 19 122683392 [87, 88] 73 244879424 489758848 74 120782592 241565184)
          (single 19 184025088 [88, 89] 74 429746688 1289240064))
        (branch 83
          (single 20 (-214695936) [90, 91] 75 184025088 (-644087808))
          (double 20 (-153354240) [91, 92] 75 184025088 (-460062720) 76 152305312 (-380763280))))
      (branch 86
        (branch 85
          (double 20 (-92012544) [92, 93] 76 152305312 (-228457968) 77 261249984 (-391874976))
          (double 20 (-30670848) [93, 94] 77 261249984 (-130624992) 78 307920448 (-153960224)))
        (branch 87
          (double 20 30670848 [94, 95] 78 307920448 153960224 79 261008064 130504032)
          (double 20 92012544 [95, 96] 79 261008064 391512096 80 152160160 228240240))))
    (branch 92
      (branch 90
        (branch 89
          (double 20 153354240 [96, 97] 80 152160160 380400400 81 184202496 460506240)
          (single 20 214695936 [97, 98] 81 184202496 644708736))
        (branch 91
          (single 21 (-245366784) [] 82 61341696 (-245366784))
          (double 21 (-184025088) [99, 100] 82 61341696 (-184025088) 83 137494352 (-412483056))))
      (branch 94
        (branch 93
          (double 21 (-122683392) [100, 101] 83 137494352 (-274988704) 84 176106800 (-352213600))
          (double 21 (-61341696) [101, 102] 84 176106800 (-176106800) 85 253914368 (-253914368)))
        (branch 95
          (double 21 0 [102, 103] 85 253914368 0 86 253793408 0)
          (double 21 61341696 [103, 104] 86 253793408 253793408 87 175913264 175913264)))))

def rows131_96 : ℕ → Row :=
  (branch 104
    (branch 100
      (branch 98
        (branch 97
          (double 21 122683392 [104, 105] 87 175913264 351826528 88 137510480 275020960)
          (double 21 184025088 [105, 106] 88 137510480 412531440 89 61430400 184291200))
        (branch 99
          (single 21 245366784 [106] 89 61430400 245721600)
          (single 22 (-214695936) [107] 91 68747176 (-240615116))))
      (branch 102
        (branch 101
          (double 22 (-153354240) [107, 108] 91 68747176 (-171867940) 92 126129728 (-315324320))
          (double 22 (-92012544) [108, 109] 92 126129728 (-189194592) 93 184339736 (-276509604)))
        (branch 103
          (double 22 (-30670848) [109, 110] 93 184339736 (-92169868) 94 223183040 (-111591520))
          (double 22 30670848 [110, 111] 94 223183040 111591520 95 184182488 92091244))))
    (branch 108
      (branch 106
        (branch 105
          (double 22 92012544 [111, 112] 95 184182488 276273732 96 126041024 189061536)
          (double 22 153354240 [112, 113] 96 126041024 315102560 97 68755240 171888100))
        (branch 107
          (double 22 214695936 [113] 97 68843944 240909452 98 88704 354816)
          (double 23 (-184025088) [114] 99 7405480 (-25919180) 100 70470344 (-207708292))))
      (branch 110
        (branch 109
          (double 23 (-122683392) [114, 115] 100 63064864 (-126129728) 101 124563884 (-249127768))
          (double 23 (-61341696) [115, 116] 101 124563884 (-124563884) 102 173090540 (-173090540)))
        (branch 111
          (double 23 0 [116, 117] 102 173090540 0 103 173011916 0)
          (double 23 61341696 [117, 118] 103 173011916 173011916 104 124440908 124440908)))))

def rows131_112 : ℕ → Row :=
  (branch 120
    (branch 116
      (branch 114
        (branch 113
          (double 23 122683392 [118, 119] 104 124440908 248881816 105 62931808 125863616)
          (double 23 184025088 [119] 105 70522760 207772804 106 7590952 26568332))
        (branch 115
          (double 24 (-153354240) [120] 107 16534128 (-49602384) 108 71410590 (-170259411))
          (double 24 (-92012544) [120, 121] 108 54876462 (-82314693) 109 118156364 (-177234546))))
      (branch 118
        (branch 117
          (double 24 (-30670848) [121, 122] 109 118156364 (-59078182) 110 142380380 (-71190190))
          (double 24 30670848 [122, 123] 110 142380380 71190190 111 118055564 59027782))
        (branch 119
          (double 24 92012544 [123, 124] 111 118055564 177083346 112 54629502 81944253)
          (double 24 153354240 [124] 112 71401518 170117787 113 16772016 50316048))))
    (branch 124
      (branch 122
        (branch 121
          (double 25 (-122683392) [125] 114 26603022 (-66507555) 115 69147076 (-124992641))
          (double 25 (-61341696) [125, 126] 115 42544054 (-42544054) 116 99597524 (-99597524)))
        (branch 123
          (double 25 0 [126, 127] 116 99597524 0 117 99547124 0)
          (double 25 61341696 [127, 128] 117 99547124 99547124 118 42255766 42255766)))
      (branch 126
        (branch 125
          (double 25 122683392 [128] 118 69087604 124759289 119 26831838 67079595)
          (double 26 (-92012544) [129] 120 34408402 (-68816804) 121 57604142 (-69202012)))
        (branch 127
          (double 26 (-30670848) [129] 121 23195740 (-11597870) 122 68816804 (-34408402))
          (double 26 30670848 [130] 122 68986148 34408402 123 45883448 45883448)))))

def rows131_128 : ℕ → Row :=
  (branch 129
    (double 26 92012544 [130] 123 34577746 34577746 124 34577746 69155492)
    (branch 130
      (double 27 (-61341696) [] 125 30670848 (-46006272) 126 30670848 (-15335424))
      (double 27 61341696 [] 127 53527900 49621002 128 7813796 11720694)))

def cert131 : Cert 131 :=
  ⟨61341696, 98, (branch 64 (branch 32 (branch 16 rows131_0 rows131_16) (branch 48 rows131_32 rows131_48)) (branch 96 (branch 80 rows131_64 rows131_80) (branch 112 rows131_96 (branch 128 rows131_112 rows131_128))))⟩

theorem part131_0 : run cert131 0 8 = true := by decide +kernel

theorem part131_8 : run cert131 8 8 = true := by decide +kernel

theorem part131_16 : run cert131 16 8 = true := by decide +kernel

theorem part131_24 : run cert131 24 8 = true := by decide +kernel

theorem part131_32 : run cert131 32 8 = true := by decide +kernel

theorem part131_40 : run cert131 40 8 = true := by decide +kernel

theorem part131_48 : run cert131 48 8 = true := by decide +kernel

theorem part131_56 : run cert131 56 9 = true := by decide +kernel

theorem part131_65 : run cert131 65 8 = true := by decide +kernel

theorem part131_73 : run cert131 73 8 = true := by decide +kernel

theorem part131_81 : run cert131 81 8 = true := by decide +kernel

theorem part131_89 : run cert131 89 9 = true := by decide +kernel

theorem part131_98 : run cert131 98 8 = true := by decide +kernel

theorem part131_106 : run cert131 106 8 = true := by decide +kernel

theorem part131_114 : run cert131 114 8 = true := by decide +kernel

theorem part131_122 : run cert131 122 9 = true := by decide +kernel

theorem ok131 : check cert131 9 2 = true :=
  combine cert131 9 2 (by decide +kernel)
    (run_add cert131 0 65 66
      (run_add cert131 0 32 33
        (run_add cert131 0 16 16
          (run_add cert131 0 8 8
            part131_0
            part131_8)
          (run_add cert131 16 8 8
            part131_16
            part131_24))
        (run_add cert131 32 16 17
          (run_add cert131 32 8 8
            part131_32
            part131_40)
          (run_add cert131 48 8 9
            part131_48
            part131_56)))
      (run_add cert131 65 33 33
        (run_add cert131 65 16 17
          (run_add cert131 65 8 8
            part131_65
            part131_73)
          (run_add cert131 81 8 9
            part131_81
            part131_89))
        (run_add cert131 98 16 17
          (run_add cert131 98 8 8
            part131_98
            part131_106)
          (run_add cert131 114 8 9
            part131_114
            part131_122))))

theorem seed131 : Realized 131 (9/2) := by
  simpa only [Nat.cast_ofNat] using realize cert131 9 2 ok131

end OMA.Stk.PB
end

section
namespace OMA.Stk.PB

def rows283_0 : ℕ → Row :=
  (branch 8
    (branch 4
      (branch 2
        (branch 1
          (single 1 0 [1, 2] 283 19447611916288 0)
          (single 2 (-34359738368) [3, 4] 0 9689446219776 (-4844723109888)))
        (branch 3
          (single 2 34359738368 [4, 5] 0 9689446219776 4844723109888)
          (single 3 (-68719476736) [6, 7] 1 4810363371520 (-4810363371520))))
      (branch 6
        (branch 5
          (double 3 0 [7, 8] 1 4810363371520 0 2 4810363371520 0)
          (single 3 68719476736 [8, 9] 2 4810363371520 4810363371520))
        (branch 7
          (single 4 (-103079215104) [10] 3 2370821947392 (-3556232921088))
          (double 4 (-34359738368) [10, 11] 3 2370821947392 (-1185410973696) 4 4776003633152 (-2388001816576)))))
    (branch 12
      (branch 10
        (branch 9
          (double 4 34359738368 [11, 12] 4 4776003633152 2388001816576 5 2370821947392 1185410973696)
          (single 4 103079215104 [12] 5 2370821947392 3556232921088))
        (branch 11
          (double 5 (-68719476736) [13, 14] 6 2302102470656 (-3453153705984) 7 3539053051904 (-3539053051904))
          (double 5 0 [14, 15] 7 3539053051904 0 8 3539053051904 0)))
      (branch 14
        (branch 13
          (double 5 68719476736 [15, 16] 8 3539053051904 3539053051904 9 2302102470656 3453153705984)
          (single 6 (-103079215104) [17] 10 4037269258240 (-6055903887360)))
        (branch 15
          (double 6 (-34359738368) [17, 18] 10 1735166787584 (-867583393792) 11 3504693313536 (-1752346656768))
          (double 6 34359738368 [18, 19] 11 3504693313536 1752346656768 12 1735166787584 867583393792)))))

def rows283_16 : ℕ → Row :=
  (branch 24
    (branch 20
      (branch 18
        (branch 17
          (single 6 103079215104 [19] 12 4037269258240 6055903887360)
          (double 7 (-68719476736) [20, 21] 13 3968549781504 (-5952824672256) 14 2585570312192 (-2585570312192)))
        (branch 19
          (double 7 0 [21, 22] 14 2585570312192 0 15 2585570312192 0)
          (double 7 68719476736 [22, 23] 15 2585570312192 2585570312192 16 3968549781504 5952824672256)))
      (branch 22
        (branch 21
          (single 8 (-103079215104) [24, 25] 17 5226975199232 (-7840462798848))
          (double 8 (-34359738368) [25, 26] 17 1258425417728 (-629212708864) 18 2551210573824 (-1275605286912)))
        (branch 23
          (double 8 34359738368 [26, 27] 18 2551210573824 1275605286912 19 1258425417728 629212708864)
          (single 8 103079215104 [27, 28] 19 5226975199232 7840462798848))))
    (branch 28
      (branch 26
        (branch 25
          (single 9 (-137438953472) [29] 20 2579127861248 (-5158255722496))
          (double 9 (-68719476736) [29, 30] 20 2579127861248 (-2579127861248) 21 1870458257408 (-1870458257408)))
        (branch 27
          (double 9 0 [30, 31] 21 1870458257408 0 22 1870458257408 0)
          (double 9 68719476736 [31, 32] 22 1870458257408 1870458257408 23 2579127861248 2579127861248)))
      (branch 30
        (branch 29
          (single 9 137438953472 [32] 23 2579127861248 5158255722496)
          (double 10 (-103079215104) [33, 34] 24 2510408384512 (-5020816769024) 25 2190433320960 (-3285649981440)))
        (branch 31
          (double 10 (-34359738368) [34, 35] 25 2190433320960 (-1095216660480) 26 1836098519040 (-918049259520))
          (double 10 34359738368 [35, 36] 26 1836098519040 918049259520 27 2190433320960 1095216660480)))))

def rows283_32 : ℕ → Row :=
  (branch 40
    (branch 36
      (branch 34
        (branch 33
          (double 10 103079215104 [36, 37] 27 2190433320960 3285649981440 28 2510408384512 5020816769024)
          (single 11 (-137438953472) [38] 29 3571265306624 (-7142530613248)))
        (branch 35
          (double 11 (-68719476736) [38, 39] 29 1060856922112 (-1060856922112) 30 1978906181632 (-1978906181632))
          (double 11 0 [39, 40] 30 1978906181632 0 31 1978906181632 0)))
      (branch 38
        (branch 37
          (double 11 68719476736 [40, 41] 31 1978906181632 1978906181632 32 1060856922112 1060856922112)
          (single 11 137438953472 [41] 32 3571265306624 7142530613248))
        (branch 39
          (double 12 (-103079215104) [42, 43] 33 3502545829888 (-7005091659776) 34 1485521813504 (-2228282720256))
          (double 12 (-34359738368) [43, 44] 34 1485521813504 (-742760906752) 35 1944546443264 (-972273221632)))))
    (branch 44
      (branch 42
        (branch 41
          (double 12 34359738368 [44, 45] 35 1944546443264 972273221632 36 1485521813504 742760906752)
          (double 12 103079215104 [45, 46] 36 1485521813504 2228282720256 37 3502545829888 7005091659776))
        (branch 43
          (single 13 (-137438953472) [47, 48] 38 4210946998272 (-8421893996544))
          (double 13 (-68719476736) [48, 49] 38 708401168384 (-708401168384) 39 1680674390016 (-1680674390016))))
      (branch 46
        (branch 45
          (double 13 0 [49, 50] 39 1680674390016 0 40 1680674390016 0)
          (double 13 68719476736 [50, 51] 40 1680674390016 1680674390016 41 708401168384 708401168384))
        (branch 47
          (single 13 137438953472 [51, 52] 41 4210946998272 8421893996544)
          (single 14 (-171798691840) [53] 42 2071113760768 (-5177784401920))))))

def rows283_48 : ℕ → Row :=
  (branch 56
    (branch 52
      (branch 50
        (branch 49
          (double 14 (-103079215104) [53, 54] 42 2071113760768 (-3106670641152) 43 1160178040832 (-1740267061248))
          (double 14 (-34359738368) [54, 55] 43 1160178040832 (-580089020416) 44 1646314651648 (-823157325824)))
        (branch 51
          (double 14 34359738368 [55, 56] 44 1646314651648 823157325824 45 1160178040832 580089020416)
          (double 14 103079215104 [56, 57] 45 1160178040832 1740267061248 46 2071113760768 3106670641152)))
      (branch 54
        (branch 53
          (single 14 171798691840 [57] 46 2071113760768 5177784401920)
          (double 15 (-137438953472) [58, 59] 47 2002394284032 (-5005985710080) 48 1581286162432 (-3162572324864)))
        (branch 55
          (double 15 (-68719476736) [59, 60] 48 1581286162432 (-1581286162432) 49 1368886607872 (-1368886607872))
          (double 15 0 [60, 61] 49 1368886607872 0 50 1368886607872 0))))
    (branch 60
      (branch 58
        (branch 57
          (double 15 68719476736 [61, 62] 50 1368886607872 1368886607872 51 1581286162432 1581286162432)
          (double 15 137438953472 [62, 63] 51 1581286162432 3162572324864 52 2002394284032 5005985710080))
        (branch 59
          (single 16 (-171798691840) [64] 53 2758677626880 (-6896694067200))
          (double 16 (-103079215104) [64, 65] 53 756283342848 (-1134425014272) 54 1440726646784 (-2161089970176))))
      (branch 62
        (branch 61
          (double 16 (-34359738368) [65, 66] 54 1440726646784 (-720363323392) 55 1334526869504 (-667263434752))
          (double 16 34359738368 [66, 67] 55 1334526869504 667263434752 56 1440726646784 720363323392))
        (branch 63
          (double 16 103079215104 [67, 68] 56 1440726646784 2161089970176 57 756283342848 1134425014272)
          (single 16 171798691840 [68] 57 2758677626880 6896694067200)))))

def rows283_64 : ℕ → Row :=
  (branch 72
    (branch 68
      (branch 66
        (branch 65
          (double 17 (-137438953472) [69, 70] 58 2689958150144 (-6724895375360) 59 1064145256448 (-2128290512896))
          (double 17 (-68719476736) [70, 71] 59 1064145256448 (-1064145256448) 60 1353267019776 (-1353267019776)))
        (branch 67
          (double 17 0 [71, 72] 60 1353267019776 0 61 1353267019776 0)
          (double 17 68719476736 [72, 73] 61 1353267019776 1353267019776 62 1064145256448 1064145256448)))
      (branch 70
        (branch 69
          (double 17 137438953472 [73, 74] 62 1064145256448 2128290512896 63 2689958150144 6724895375360)
          (single 18 (-171798691840) [75] 64 3187671040000 (-7969177600000)))
        (branch 71
          (double 18 (-103079215104) [75, 76] 64 497712889856 (-746569334784) 65 1174346399744 (-1761519599616))
          (double 18 (-34359738368) [76, 77] 65 1174346399744 (-587173199872) 66 1318907281408 (-659453640704)))))
    (branch 76
      (branch 74
        (branch 73
          (double 18 34359738368 [77, 78] 66 1318907281408 659453640704 67 1174346399744 587173199872)
          (double 18 103079215104 [78, 79] 67 1174346399744 1761519599616 68 497712889856 746569334784))
        (branch 75
          (single 18 171798691840 [79] 68 3187671040000 7969177600000)
          (double 19 (-137438953472) [80, 81] 69 3118951563264 (-7797378908160) 70 801669906432 (-1603339812864))))
      (branch 78
        (branch 77
          (double 19 (-68719476736) [81, 82] 70 801669906432 (-801669906432) 71 1212267102208 (-1212267102208))
          (double 19 0 [82, 83] 71 1212267102208 0 72 1212267102208 0))
        (branch 79
          (double 19 68719476736 [83, 84] 72 1212267102208 1212267102208 73 801669906432 801669906432)
          (double 19 137438953472 [84, 85] 73 801669906432 1603339812864 74 3118951563264 7797378908160)))))

def rows283_80 : ℕ → Row :=
  (branch 88
    (branch 84
      (branch 82
        (branch 81
          (single 20 (-171798691840) [86] 75 3485426778112 (-8713566945280))
          (double 20 (-103079215104) [86, 87] 75 366475214848 (-549712822272) 76 972608765952 (-1458913148928)))
        (branch 83
          (double 20 (-34359738368) [87, 88] 76 972608765952 (-486304382976) 77 1177907363840 (-588953681920))
          (double 20 34359738368 [88, 89] 77 1177907363840 588953681920 78 972608765952 486304382976)))
      (branch 86
        (branch 85
          (double 20 103079215104 [89, 90] 78 972608765952 1458913148928 79 366475214848 549712822272)
          (single 20 171798691840 [90] 79 3485426778112 8713566945280))
        (branch 87
          (double 21 (-137438953472) [91, 92] 80 3416707301376 (-8541768253440) 81 635182252032 (-1270364504064))
          (double 21 (-68719476736) [92, 93] 81 635182252032 (-635182252032) 82 1040898326528 (-1040898326528)))))
    (branch 92
      (branch 90
        (branch 89
          (double 21 0 [93, 94] 82 1040898326528 0 83 1040898326528 0)
          (double 21 68719476736 [94, 95] 83 1040898326528 1040898326528 84 635182252032 635182252032))
        (branch 91
          (double 21 137438953472 [95, 96] 84 635182252032 1270364504064 85 3416707301376 8541768253440)
          (single 22 (-171798691840) [97, 98] 86 3699938689024 (-9249846722560))))
      (branch 94
        (branch 93
          (double 22 (-103079215104) [98, 99] 86 283231387648 (-424847081472) 87 803680550912 (-1205520826368))
          (double 22 (-34359738368) [99, 100] 87 803680550912 (-401840275456) 88 1006538588160 (-503269294080)))
        (branch 95
          (double 22 34359738368 [100, 101] 88 1006538588160 503269294080 89 803680550912 401840275456)
          (double 22 103079215104 [101, 102] 89 803680550912 1205520826368 90 283231387648 424847081472)))))

def rows283_96 : ℕ → Row :=
  (branch 104
    (branch 100
      (branch 98
        (branch 97
          (single 22 171798691840 [102, 103] 90 3699938689024 9249846722560)
          (single 23 (-206158430208) [104] 91 1815609606144 (-5446828818432)))
        (branch 99
          (double 23 (-137438953472) [104, 105] 91 1815609606144 (-3631219212288) 92 509096230912 (-1018192461824))
          (double 23 (-68719476736) [105, 106] 92 509096230912 (-509096230912) 93 870749831168 (-870749831168))))
      (branch 102
        (branch 101
          (double 23 0 [106, 107] 93 870749831168 0 94 870749831168 0)
          (double 23 68719476736 [107, 108] 94 870749831168 870749831168 95 509096230912 509096230912))
        (branch 103
          (double 23 137438953472 [108, 109] 95 509096230912 1018192461824 96 1815609606144 3631219212288)
          (single 23 206158430208 [109] 96 1815609606144 5446828818432))))
    (branch 108
      (branch 106
        (branch 105
          (double 24 (-171798691840) [110, 111] 97 1746890129408 (-5240670388224) 98 1127993180160 (-2819982950400))
          (double 24 (-103079215104) [111, 112] 98 1127993180160 (-1691989770240) 99 655563292672 (-983344939008)))
        (branch 107
          (double 24 (-34359738368) [112, 113] 99 655563292672 (-327781646336) 100 836390092800 (-418195046400))
          (double 24 34359738368 [113, 114] 100 836390092800 418195046400 101 655563292672 327781646336)))
      (branch 110
        (branch 109
          (double 24 103079215104 [114, 115] 101 655563292672 983344939008 102 1127993180160 1691989770240)
          (double 24 171798691840 [115, 116] 102 1127993180160 2819982950400 103 1746890129408 5240670388224))
        (branch 111
          (single 25 (-206158430208) [117] 104 2276526981120 (-6829580943360))
          (double 25 (-137438953472) [117, 118] 104 529636851712 (-1059273703424) 105 857418498048 (-1714836996096))))))

def rows283_112 : ℕ → Row :=
  (branch 120
    (branch 116
      (branch 114
        (branch 113
          (double 25 (-68719476736) [118, 119] 105 857418498048 (-857418498048) 106 711616954368 (-711616954368))
          (double 25 0 [119, 120] 106 711616954368 0 107 711616954368 0))
        (branch 115
          (double 25 68719476736 [120, 121] 107 711616954368 711616954368 108 857418498048 857418498048)
          (double 25 137438953472 [121, 122] 108 857418498048 1714836996096 109 529636851712 1059273703424)))
      (branch 118
        (branch 117
          (single 25 206158430208 [122] 109 2276526981120 6829580943360)
          (double 26 (-171798691840) [123, 124] 110 2207807504384 (-6623422513152) 111 659167936512 (-1647919841280)))
        (branch 119
          (double 26 (-103079215104) [124, 125] 111 659167936512 (-988751904768) 112 750157987840 (-1125236981760))
          (double 26 (-34359738368) [125, 126] 112 750157987840 (-375078993920) 113 677257216000 (-338628608000)))))
    (branch 124
      (branch 122
        (branch 121
          (double 26 34359738368 [126, 127] 113 677257216000 338628608000 114 750157987840 375078993920)
          (double 26 103079215104 [127, 128] 114 750157987840 1125236981760 115 659167936512 988751904768))
        (branch 123
          (double 26 171798691840 [128, 129] 115 659167936512 1647919841280 116 2207807504384 6623422513152)
          (single 27 (-206158430208) [130, 131] 117 2503031734272 (-7509095202816))))
      (branch 126
        (branch 125
          (double 27 (-137438953472) [131, 132] 117 295224229888 (-590448459776) 118 670303223808 (-1340606447616))
          (double 27 (-68719476736) [132, 133] 118 670303223808 (-670303223808) 119 679347863552 (-679347863552)))
        (branch 127
          (double 27 0 [133, 134] 119 679347863552 0 120 679347863552 0)
          (double 27 68719476736 [134, 135] 120 679347863552 679347863552 121 670303223808 670303223808)))))

def rows283_128 : ℕ → Row :=
  (branch 136
    (branch 132
      (branch 130
        (branch 129
          (double 27 137438953472 [135, 136] 121 670303223808 1340606447616 122 295224229888 590448459776)
          (single 27 206158430208 [136, 137] 122 2503031734272 7509095202816))
        (branch 131
          (single 28 (-240518168576) [138] 123 1217156128768 (-4260046450688))
          (double 28 (-171798691840) [138, 139] 123 1217156128768 (-3042890321920) 124 448403988480 (-1121009971200))))
      (branch 134
        (branch 133
          (double 28 (-103079215104) [139, 140] 124 448403988480 (-672605982720) 125 640465805312 (-960698707968))
          (double 28 (-34359738368) [140, 141] 125 640465805312 (-320232902656) 126 644988125184 (-322494062592)))
        (branch 135
          (double 28 34359738368 [141, 142] 126 644988125184 322494062592 127 640465805312 320232902656)
          (double 28 103079215104 [142, 143] 127 640465805312 960698707968 128 448403988480 672605982720))))
    (branch 140
      (branch 138
        (branch 137
          (double 28 171798691840 [143, 144] 128 448403988480 1121009971200 129 1217156128768 3042890321920)
          (single 28 240518168576 [144] 129 1217156128768 4260046450688))
        (branch 139
          (double 29 (-206158430208) [145, 146] 130 1148436652032 (-4019528282112) 131 798420320256 (-2395260960768))
          (double 29 (-137438953472) [146, 147] 131 798420320256 (-1596840640512) 132 510075158528 (-1020150317056))))
      (branch 142
        (branch 141
          (double 29 (-68719476736) [147, 148] 132 510075158528 (-510075158528) 133 608367226880 (-608367226880))
          (double 29 0 [148, 149] 133 608367226880 0 134 608367226880 0))
        (branch 143
          (double 29 68719476736 [149, 150] 134 608367226880 608367226880 135 510075158528 510075158528)
          (double 29 137438953472 [150, 151] 135 510075158528 1020150317056 136 798420320256 1596840640512)))))

def rows283_144 : ℕ → Row :=
  (branch 152
    (branch 148
      (branch 146
        (branch 145
          (double 29 206158430208 [151, 152] 136 798420320256 2395260960768 137 1148436652032 4019528282112)
          (single 30 (-240518168576) [153] 138 1513287073792 (-5296504758272)))
        (branch 147
          (double 30 (-171798691840) [153, 154] 138 364850421760 (-912126054400) 139 619888001024 (-1549720002560))
          (double 30 (-103079215104) [154, 155] 139 619888001024 (-929832001536) 140 524861454336 (-787292181504))))
      (branch 150
        (branch 149
          (double 30 (-34359738368) [155, 156] 140 524861454336 (-262430727168) 141 574007488512 (-287003744256))
          (double 30 34359738368 [156, 157] 141 574007488512 287003744256 142 524861454336 262430727168))
        (branch 151
          (double 30 103079215104 [157, 158] 142 524861454336 787292181504 143 619888001024 929832001536)
          (double 30 171798691840 [158, 159] 143 619888001024 1549720002560 144 364850421760 912126054400))))
    (branch 156
      (branch 154
        (branch 153
          (single 30 240518168576 [159] 144 1513287073792 5296504758272)
          (double 31 (-206158430208) [160, 161] 145 1444567597056 (-5055986589696) 146 458009473024 (-1374028419072)))
        (branch 155
          (double 31 (-137438953472) [161, 162] 146 458009473024 (-916018946048) 147 538014989312 (-1076029978624))
          (double 31 (-68719476736) [162, 163] 147 538014989312 (-538014989312) 148 515074733056 (-515074733056))))
      (branch 158
        (branch 157
          (double 31 0 [163, 164] 148 515074733056 0 149 515074733056 0)
          (double 31 68719476736 [164, 165] 149 515074733056 515074733056 150 538014989312 538014989312))
        (branch 159
          (double 31 137438953472 [165, 166] 150 538014989312 1076029978624 151 458009473024 916018946048)
          (double 31 206158430208 [166, 167] 151 458009473024 1374028419072 152 1444567597056 5055986589696)))))

def rows283_160 : ℕ → Row :=
  (branch 168
    (branch 164
      (branch 162
        (branch 161
          (single 32 (-240518168576) [168, 169] 153 1639212595200 (-5737244083200))
          (double 32 (-171798691840) [169, 170] 153 194644998144 (-486612495360) 154 463652492800 (-1159131232000)))
        (branch 163
          (double 32 (-103079215104) [170, 171] 154 463652492800 (-695478739200) 155 492185122816 (-738277684224))
          (double 32 (-34359738368) [171, 172] 155 492185122816 (-246092561408) 156 480714994688 (-240357497344))))
      (branch 166
        (branch 165
          (double 32 34359738368 [172, 173] 156 480714994688 240357497344 157 492185122816 246092561408)
          (double 32 103079215104 [173, 174] 157 492185122816 738277684224 158 463652492800 695478739200))
        (branch 167
          (double 32 171798691840 [174, 175] 158 463652492800 1159131232000 159 194644998144 486612495360)
          (single 32 240518168576 [175, 176] 159 1639212595200 5737244083200))))
    (branch 172
      (branch 170
        (branch 169
          (single 33 (-274877906944) [177] 160 785246559232 (-3140986236928))
          (double 33 (-206158430208) [177, 178] 160 785246559232 (-2355739677696) 161 294789007104 (-884367021312)))
        (branch 171
          (double 33 (-137438953472) [178, 179] 161 294789007104 (-589578014208) 162 443559069440 (-887118138880))
          (double 33 (-68719476736) [179, 180] 162 443559069440 (-443559069440) 163 452090320384 (-452090320384))))
      (branch 174
        (branch 173
          (double 33 0 [180, 181] 163 452090320384 0 164 452090320384 0)
          (double 33 68719476736 [181, 182] 164 452090320384 452090320384 165 443559069440 443559069440))
        (branch 175
          (double 33 137438953472 [182, 183] 165 443559069440 887118138880 166 294789007104 589578014208)
          (double 33 206158430208 [183, 184] 166 294789007104 884367021312 167 785246559232 2355739677696)))))

def rows283_176 : ℕ → Row :=
  (branch 184
    (branch 180
      (branch 178
        (branch 177
          (single 33 274877906944 [184] 167 785246559232 3140986236928)
          (double 34 (-240518168576) [185, 186] 168 716527082496 (-2866108329984) 169 505658044800 (-1769803156800)))
        (branch 179
          (double 34 (-171798691840) [186, 187] 169 505658044800 (-1264145112000) 170 334814299904 (-837035749760))
          (double 34 (-103079215104) [187, 188] 170 334814299904 (-502221449856) 171 413464956544 (-620197434816))))
      (branch 182
        (branch 181
          (double 34 (-34359738368) [188, 189] 171 413464956544 (-206732478272) 172 417730582016 (-208865291008))
          (double 34 34359738368 [189] 172 417730582016 208865291008 173 413464956544 206732478272))
        (branch 183
          (double 34 103079215104 [190, 191] 173 413464956544 620197434816 174 334814299904 502221449856)
          (double 34 171798691840 [191, 192] 174 334814299904 837035749760 175 505658044800 1264145112000))))
    (branch 188
      (branch 186
        (branch 185
          (double 34 240518168576 [192, 193] 175 505658044800 1769803156800 176 716527082496 2866108329984)
          (single 35 (-274877906944) [194, 195] 177 934996366528 (-3739985466112)))
        (branch 187
          (double 35 (-206158430208) [195, 196] 177 218469284032 (-655407852096) 178 385876433984 (-1157629301952))
          (double 35 (-137438953472) [196, 197] 178 385876433984 (-771752867968) 179 339779889856 (-679559779712))))
      (branch 190
        (branch 189
          (double 35 (-68719476736) [197, 198] 179 339779889856 (-339779889856) 180 381238030912 (-381238030912))
          (double 35 0 [198, 199] 180 381238030912 0 181 762476061824 381238030912))
        (branch 191
          (single 35 68719476736 [199, 200] 182 339779889856 339779889856)
          (double 35 137438953472 [200, 201] 182 339779889856 679559779712 183 385876433984 771752867968)))))

def rows283_192 : ℕ → Row :=
  (branch 200
    (branch 196
      (branch 194
        (branch 193
          (double 35 206158430208 [201, 202] 183 385876433984 1157629301952 184 218469284032 655407852096)
          (single 35 274877906944 [202, 203] 184 934996366528 3739985466112))
        (branch 195
          (single 36 (-309237645312) [204] 185 433138444896 (-1949123002032))
          (double 36 (-240518168576) [204, 205] 185 433138444896 (-1515984557136) 186 267813120640 (-937345922240))))
      (branch 198
        (branch 197
          (double 36 (-171798691840) [205, 206] 186 267813120640 (-669532801600) 187 328468423552 (-821171058880))
          (double 36 (-103079215104) [206, 207] 187 328468423552 (-492702635328) 188 326149222016 (-489223833024)))
        (branch 199
          (double 36 (-34359738368) [207, 208] 188 326149222016 (-163074611008) 189 156259277088 (-78129638544))
          (double 36 34359738368 [208, 209] 189 918735338912 459367669456 190 257685729792 250998388128))))
    (branch 204
      (branch 202
        (branch 201
          (double 36 103079215104 [209, 210] 190 13374683328 20062024992 191 328468423552 492702635328)
          (double 36 171798691840 [210, 211] 191 328468423552 821171058880 192 267813120640 669532801600))
        (branch 203
          (double 36 240518168576 [211, 212] 192 267813120640 937345922240 193 433138444896 1515984557136)
          (single 36 309237645312 [212] 193 433138444896 1949123002032)))
      (branch 206
        (branch 205
          (double 37 (-274877906944) [213, 214] 194 364418968160 (-1639885356720) 195 316116044400 (-1264464177600))
          (double 37 (-206158430208) [214, 215] 195 316116044400 (-948348133200) 196 263781033728 (-791343101184)))
        (branch 207
          (double 37 (-137438953472) [215, 216] 196 263781033728 (-527562067456) 197 292949084416 (-585898168832))
          (double 37 (-68719476736) [216, 217] 197 292949084416 (-292949084416) 198 206844511184 (-206844511184))))))

def rows283_208 : ℕ → Row :=
  (branch 216
    (branch 212
      (branch 210
        (branch 209
          (double 37 0 [217, 218] 198 206844511184 0 199 431695272752 0)
          (double 37 68719476736 [218, 219] 199 676006319216 676006319216 200 136561815072 136561815072))
        (branch 211
          (double 37 137438953472 [219, 220] 200 136561815072 273123630144 201 263781033728 527562067456)
          (double 37 206158430208 [220, 221] 201 263781033728 791343101184 202 316116044400 948348133200)))
      (branch 214
        (branch 213
          (double 37 274877906944 [221, 222] 202 316116044400 1264464177600 203 364418968160 1639885356720)
          (single 38 (-309237645312) [223, 224] 204 488117251992 (-2196527633964)))
        (branch 215
          (double 38 (-240518168576) [224, 225] 204 123698283832 (-432943993412) 205 255588800696 (-894560802436))
          (double 38 (-171798691840) [225, 226] 205 255588800696 (-638972001740) 206 244005320704 (-610013301760)))))
    (branch 220
      (branch 218
        (branch 217
          (double 38 (-103079215104) [226, 227] 206 244005320704 (-366007981056) 207 215537059432 (-323305589148))
          (double 38 (-34359738368) [227, 228] 207 215537059432 (-107768529716) 208 284910153600 (-142455076800)))
        (branch 219
          (double 38 34359738368 [228, 229] 208 284910153600 142455076800 209 371924328776 185962164388)
          (double 38 103079215104 [229, 230] 209 371924328776 557886493164 210 165811686032 248717529048)))
      (branch 222
        (branch 221
          (double 38 171798691840 [230, 231] 210 165811686032 414529215080 211 255588800696 638972001740)
          (double 38 240518168576 [231, 232] 211 255588800696 894560802436 212 123698283832 432943993412))
        (branch 223
          (single 38 309237645312 [232, 233] 212 488117251992 2196527633964)
          (single 39 (-343597383680) [234, 235] 213 209698887628 (-1048494438140))))))

def rows283_224 : ℕ → Row :=
  (branch 232
    (branch 228
      (branch 226
        (branch 225
          (double 39 (-274877906944) [235, 236] 213 209698887628 (-838795550512) 214 155283803896 (-621135215584))
          (double 39 (-206158430208) [236, 237] 214 155283803896 (-465851411688) 215 215437322332 (-646311966996)))
        (branch 227
          (double 39 (-137438953472) [237, 238] 215 215437322332 (-430874644664) 216 195411451700 (-390822903400))
          (double 39 (-68719476736) [238, 239] 216 195411451700 (-195411451700) 217 215863868148 (-215863868148))))
      (branch 230
        (branch 229
          (double 39 0 [239, 240] 217 215863868148 0 218 294057502820 0)
          (double 39 68719476736 [240, 241] 218 294057502820 294057502820 219 234508269036 234508269036))
        (branch 231
          (double 39 137438953472 [241, 242] 219 234508269036 469016538072 220 176340504996 352681009992)
          (double 39 206158430208 [242, 243] 220 176340504996 529021514988 221 155283803896 465851411688))))
    (branch 236
      (branch 234
        (branch 233
          (double 39 274877906944 [243, 244] 221 155283803896 621135215584 222 209698887628 838795550512)
          (single 39 343597383680 [244, 245] 222 209698887628 1048494438140))
        (branch 235
          (single 40 (-377957122048) [246] 223 70489705446 (-387693379953))
          (double 40 (-309237645312) [246, 247] 223 70489705446 (-317203674507) 224 148131607394 (-666592233273))))
      (branch 238
        (branch 237
          (double 40 (-240518168576) [247, 248] 224 148131607394 (-518460625879) 225 151000824746 (-528502886611))
          (double 40 (-171798691840) [248, 249] 225 151000824746 (-377502061865) 226 171064648648 (-427661621620)))
        (branch 239
          (double 40 (-103079215104) [249, 250] 226 171064648648 (-256596972972) 227 171277921556 (-256916882334))
          (double 40 (-34359738368) [250, 251] 227 171277921556 (-85638960778) 228 220600947116 (-110300473558))))))

def rows283_240 : ℕ → Row :=
  (branch 248
    (branch 244
      (branch 242
        (branch 241
          (double 40 34359738368 [251, 252] 228 220600947116 110300473558 229 229923147560 114961573780)
          (double 40 103079215104 [252, 253] 229 229923147560 344884721340 230 171064648648 256596972972))
        (branch 243
          (double 40 171798691840 [253, 254] 230 171064648648 427661621620 231 131452416078 328631040195)
          (double 40 240518168576 [254, 255] 231 131452416078 460083456273 232 148131607394 518460625879)))
      (branch 246
        (branch 245
          (double 40 309237645312 [255, 256] 232 148131607394 666592233273 233 70489705446 317203674507)
          (single 40 377957122048 [256] 233 70489705446 387693379953))
        (branch 247
          (double 41 (-343597383680) [257] 234 1770228710 (-9736257905) 235 75836032407 (-378295047680))
          (double 41 (-274877906944) [257, 258] 235 74065803697 (-296263214788) 236 115206477702 (-460825910808)))))
    (branch 252
      (branch 250
        (branch 249
          (double 41 (-206158430208) [258, 259] 236 115206477702 (-345619433106) 237 106653831573 (-319961494719))
          (double 41 (-137438953472) [259, 260] 237 146692165085 (-313403496926) 238 129073161812 (-238127156868)))
        (branch 251
          (double 41 (-68719476736) [260, 261] 238 144549931656 (-172307483334) 239 189337247646 (-161579695968))
          (double 41 0 [261, 262] 239 133822144290 0 240 190902308970 0)))
      (branch 254
        (branch 253
          (double 41 68719476736 [262, 263] 240 190902308970 190902308970 241 166134159736 166134159736)
          (double 41 137438953472 [263, 264] 241 166134159736 332268319472 242 166243770362 381832517091))
        (branch 255
          (double 41 206158430208 [264, 265] 242 67553817628 202661452884 243 105432273368 316296820104)
          (double 41 274877906944 [265, 266] 243 105432273368 421729093472 244 74065803697 296263214788)))))

def rows283_256 : ℕ → Row :=
  (branch 264
    (branch 260
      (branch 258
        (branch 257
          (double 41 343597383680 [266] 244 75836032407 378295047680 245 1770228710 9736257905)
          (double 42 (-309237645312) [] 246 8886784381 (-44433921905) 247 59832692355 (-264803723407)))
        (branch 259
          (double 42 (-240518168576) [267] 247 60720112308 (-217407495245) 248 42359102796 (-143369757619))
          (double 42 (-171798691840) [267, 268] 248 110781729743 (-316052739998) 249 78196831281 (-156393662562))))
      (branch 262
        (branch 261
          (double 42 (-103079215104) [268, 269] 249 128849018880 (-257698037760) 250 128849018880 (-128849018880))
          (double 42 (-34359738368) [269, 270] 250 136318683686 (-136318683686) 251 138559223258 (-1120269786)))
        (branch 263
          (double 42 34359738368 [270, 271] 251 117445753266 1120269786 252 157432153678 136318683686)
          (double 42 103079215104 [271, 272] 252 130884838292 151998308284 253 126813199468 234548748356))))
    (branch 268
      (branch 266
        (branch 265
          (double 42 171798691840 [272, 273] 253 136845253894 342113134735 254 52133307130 130333267825)
          (double 42 240518168576 [273] 254 52133307130 182466574955 255 50945907974 178310677909))
        (branch 267
          (double 42 309237645312 [] 255 59832692355 264803723407 256 8886784381 44433921905)
          (double 43 (-206158430208) [] 258 34359738368 (-120259084288) 259 34359738368 (-85899345920))))
      (branch 270
        (branch 269
          (double 43 (-137438953472) [274] 259 85899345920 (-214748364800) 260 85899345920 (-128849018880))
          (double 43 (-68719476736) [275] 260 103079215104 (-154618822656) 261 103079215104 (-51539607552)))
        (branch 271
          (double 43 0 [276] 261 103079215104 (-51539607552) 262 103079215104 51539607552)
          (double 43 68719476736 [277] 262 103079215104 51539607552 263 103079215104 154618822656)))))

def rows283_272 : ℕ → Row :=
  (branch 277
    (branch 274
      (branch 273
        (double 43 137438953472 [278] 263 85899345920 128849018880 264 85899345920 214748364800)
        (double 43 206158430208 [] 264 34359738368 85899345920 265 34359738368 120259084288))
      (branch 275
        (single 44 (-137438953472) [279] 268 103079215104 (-206158430208))
        (branch 276
          (single 44 (-68719476736) [279, 280] 269 137438953472 (-137438953472))
          (single 44 0 [280, 281] 270 137438953472 0))))
    (branch 280
      (branch 278
        (single 44 68719476736 [281, 282] 271 137438953472 137438953472)
        (branch 279
          (single 44 137438953472 [282] 272 103079215104 206158430208)
          (double 45 (-103079215104) [] 274 34359738368 (-68719476736) 275 34359738368 (-34359738368))))
      (branch 281
        (double 45 (-34359738368) [] 275 34359738368 (-34359738368) 276 34359738368 0)
        (branch 282
          (double 45 34359738368 [] 276 34359738368 0 277 34359738368 34359738368)
          (double 45 103079215104 [] 277 34359738368 34359738368 278 34359738368 68719476736)))))

def cert283 : Cert 283 :=
  ⟨68719476736, 245, (branch 144 (branch 64 (branch 32 (branch 16 rows283_0 rows283_16) (branch 48 rows283_32 rows283_48)) (branch 96 (branch 80 rows283_64 rows283_80) (branch 112 rows283_96 (branch 128 rows283_112 rows283_128)))) (branch 208 (branch 176 (branch 160 rows283_144 rows283_160) (branch 192 rows283_176 rows283_192)) (branch 240 (branch 224 rows283_208 rows283_224) (branch 256 rows283_240 (branch 272 rows283_256 rows283_272)))))⟩

theorem part283_0 : run cert283 0 8 = true := by decide +kernel

theorem part283_8 : run cert283 8 9 = true := by decide +kernel

theorem part283_17 : run cert283 17 9 = true := by decide +kernel

theorem part283_26 : run cert283 26 9 = true := by decide +kernel

theorem part283_35 : run cert283 35 8 = true := by decide +kernel

theorem part283_43 : run cert283 43 9 = true := by decide +kernel

theorem part283_52 : run cert283 52 9 = true := by decide +kernel

theorem part283_61 : run cert283 61 9 = true := by decide +kernel

theorem part283_70 : run cert283 70 8 = true := by decide +kernel

theorem part283_78 : run cert283 78 9 = true := by decide +kernel

theorem part283_87 : run cert283 87 9 = true := by decide +kernel

theorem part283_96 : run cert283 96 9 = true := by decide +kernel

theorem part283_105 : run cert283 105 9 = true := by decide +kernel

theorem part283_114 : run cert283 114 9 = true := by decide +kernel

theorem part283_123 : run cert283 123 9 = true := by decide +kernel

theorem part283_132 : run cert283 132 9 = true := by decide +kernel

theorem part283_141 : run cert283 141 8 = true := by decide +kernel

theorem part283_149 : run cert283 149 9 = true := by decide +kernel

theorem part283_158 : run cert283 158 9 = true := by decide +kernel

theorem part283_167 : run cert283 167 9 = true := by decide +kernel

theorem part283_176 : run cert283 176 9 = true := by decide +kernel

theorem part283_185 : run cert283 185 9 = true := by decide +kernel

theorem part283_194 : run cert283 194 9 = true := by decide +kernel

theorem part283_203 : run cert283 203 9 = true := by decide +kernel

theorem part283_212 : run cert283 212 8 = true := by decide +kernel

theorem part283_220 : run cert283 220 9 = true := by decide +kernel

theorem part283_229 : run cert283 229 9 = true := by decide +kernel

theorem part283_238 : run cert283 238 9 = true := by decide +kernel

theorem part283_247 : run cert283 247 9 = true := by decide +kernel

theorem part283_256 : run cert283 256 9 = true := by decide +kernel

theorem part283_265 : run cert283 265 9 = true := by decide +kernel

theorem part283_274 : run cert283 274 9 = true := by decide +kernel

theorem ok283 : check cert283 6 1 = true :=
  combine cert283 6 1 (by decide +kernel)
    (run_add cert283 0 141 142
      (run_add cert283 0 70 71
        (run_add cert283 0 35 35
          (run_add cert283 0 17 18
            (run_add cert283 0 8 9
              part283_0
              part283_8)
            (run_add cert283 17 9 9
              part283_17
              part283_26))
          (run_add cert283 35 17 18
            (run_add cert283 35 8 9
              part283_35
              part283_43)
            (run_add cert283 52 9 9
              part283_52
              part283_61)))
        (run_add cert283 70 35 36
          (run_add cert283 70 17 18
            (run_add cert283 70 8 9
              part283_70
              part283_78)
            (run_add cert283 87 9 9
              part283_87
              part283_96))
          (run_add cert283 105 18 18
            (run_add cert283 105 9 9
              part283_105
              part283_114)
            (run_add cert283 123 9 9
              part283_123
              part283_132))))
      (run_add cert283 141 71 71
        (run_add cert283 141 35 36
          (run_add cert283 141 17 18
            (run_add cert283 141 8 9
              part283_141
              part283_149)
            (run_add cert283 158 9 9
              part283_158
              part283_167))
          (run_add cert283 176 18 18
            (run_add cert283 176 9 9
              part283_176
              part283_185)
            (run_add cert283 194 9 9
              part283_194
              part283_203)))
        (run_add cert283 212 35 36
          (run_add cert283 212 17 18
            (run_add cert283 212 8 9
              part283_212
              part283_220)
            (run_add cert283 229 9 9
              part283_229
              part283_238))
          (run_add cert283 247 18 18
            (run_add cert283 247 9 9
              part283_247
              part283_256)
            (run_add cert283 265 9 9
              part283_265
              part283_274)))))

theorem seed283 : Realized 283 6 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using realize cert283 6 1 ok283

end OMA.Stk.PB
end

section
namespace OMA.Stk

theorem seeds : Realized 12 (192507/100000) ∧ Realized 14 (407639/200000) ∧ Realized 16 (214361/100000) ∧
    Realized 18 (111717/50000) ∧ Realized 20 (231987/100000) ∧ Realized 22 (120511/50000) ∧ Realized 24 (49807/20000) ∧
    Realized 25 (252909/100000) ∧ Realized 26 (128509/50000) ∧ Realized 27 (260759/100000) ∧ Realized 28 (2643127/1000000) ∧
    Realized 29 (13383/5000) ∧ Realized 30 (270883/100000) ∧ Realized 31 (27401941/10000000) ∧ Realized 32 (2772393/1000000) ∧
    Realized 33 (28074391/10000000) ∧ Realized 34 (28406693/10000000) ∧ Realized 35 (2872349/1000000) ∧
    Realized 36 (3628431/1250000) ∧ Realized 38 (295939879/100000000) ∧ Realized 41 (304504889/100000000) ∧
    Realized 43 (2479367/800000) ∧ Realized 46 (31700727/10000000) ∧ Realized 53 (16647457/5000000) ∧
    Realized 70 (367592393/100000000) ∧ Realized 95 4 ∧ Realized 131 (9/2) ∧ Realized 283 6 :=
  ⟨PB.seed12,
   PB.seed14, PB.seed16, PB.seed18, PB.seed20, PB.seed22, PB.seed24, PB.seed25, PB.seed26, PB.seed27, PB.seed28, PB.seed29, PB.seed30,
   PB.seed31, PB.seed32, PB.seed33, PB.seed34, PB.seed35, PB.seed36, PB.seed38,
   PB.seed41, PB.seed43, PB.seed46, PB.seed53,
   PB.seed70,
   PB.seed95,
   PB.seed131,
   PB.seed283⟩

end OMA.Stk
end

section
namespace OMA.Stk

open Finset

namespace PC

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

-- The inner none is the new bottom block. The outer none is the table.
private def route (t : ℝ) (g : ι → Option ι → ℝ) : Option ι → Option (Option ι) → ℝ
  | none, none => t
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => g i j

omit [DecidableEq ι] in
private theorem balance (t : ℝ) (g : ι → Option ι → ℝ) (b : Option ι → ℝ)
    (fresh : t = b none + ∑ k, g k none)
    (old : ∀ i, ∑ j, g i j = b (some i) + ∑ k, g k (some i)) :
    ∀ i, ∑ j, route t g i j = b i + ∑ k, route t g k (some i) := by
  intro i
  rw [Fintype.sum_option, Fintype.sum_option (fun k => route t g k (some i))]
  cases i with
  | none => simpa only [route, sum_const_zero, add_zero, zero_add] using fresh
  | some i => simpa only [route, zero_add] using old i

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
  f := route ((Fintype.card ι : ℝ) + 1) p.f
  m := route 0 (fun i j => p.m i j + a * p.f i j)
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
    · simp [route]
    · simp [route]
    · exact translatedBound a (p.source i j)
  table := by
    rintro (_ | i) <;> exact le_rfl
  target := by
    rintro (_ | i) j
    · simp [route]
    · cases j with
      | none =>
        change |p.m i none + a * p.f i none - p.f i none * (s - 1 / 2)| ≤ p.f i none / 2
        rw [ha, show s * p.f i none - p.f i none * (s - 1 / 2) = p.f i none / 2 by ring1,
          abs_of_nonneg (div_nonneg (p.nonneg i none) zero_le_two)]
      | some j => exact translatedBound a (p.target i j)
  force := by
    refine balance _ p.f (fun _ => 1) ?_ p.force
    rw [totalForce, add_comm]
  moment := by
    refine balance 0 (fun i j => p.m i j + a * p.f i j)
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

end PC

theorem extend {a n : ℕ} {h : ℝ} (r : Realized a h) (hle : a ≤ n) :
    Realized n (h + (C n - C a)) := by
  induction n, hle using Nat.le_induction with
  | base => simpa only [sub_self, add_zero] using r
  | succ n _ ih =>
    have hc : C (n + 1) = C n + (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      rw [C, C, sum_range_succ]
    rw [hc, add_sub_right_comm, ← add_assoc]
    exact PC.extendOne ih

end OMA.Stk
end

section
noncomputable section
namespace OMA.Stk.PD

open Finset

abbrev Load := ℝ → ℝ

def point (x a : ℝ) : Load := fun p => if p = x then a else 0

theorem if_nn {p : Prop} [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if p then a else 0 := by
  split
  · exact ha
  · exact le_rfl

def twin (x a : ℝ) : Load := point (x - 1/2) a + point (x + 1/2) a

def axis {k : ℕ} (i : Fin k) : ℝ := i.val + (1 - (k : ℝ)) / 2

def centers (k : ℕ) (a : ℝ) : Load := ∑ i : Fin k, point (axis i) a

def ends (k : ℕ) (a : ℝ) : Load := ∑ i : Fin k, twin (axis i) a

def rim (k : ℕ) (a : ℝ) : Load := point (-(k : ℝ)/2) a + point ((k : ℝ)/2) a

theorem point_zero (x : ℝ) : point x 0 = 0 := by
  funext p
  simp [point]

theorem point_add (x a b : ℝ) : point x a + point x b = point x (a+b) := by
  funext p
  by_cases h : p = x <;> simp [point, h]

theorem centers_add (k : ℕ) (a b : ℝ) :
    centers k a + centers k b = centers k (a+b) := by
  simp only [centers, ← sum_add_distrib, point_add]

theorem rim_add (k : ℕ) (a b : ℝ) :
    rim k a + rim k b = rim k (a+b) := by
  unfold rim
  rw [add_add_add_comm, point_add, point_add]

theorem axis_zero (k : ℕ) : axis (0 : Fin (k+1)) = -(k:ℝ)/2 := by
  simp [axis]

theorem axis_last (k : ℕ) : axis (Fin.last k) = (k:ℝ)/2 := by
  simp [axis]
  ring

theorem axis_left {k : ℕ} (i : Fin k) : axis i.succ - 1/2 = axis i := by
  simp [axis]
  ring

theorem axis_right {k : ℕ} (i : Fin k) : axis i.castSucc + 1/2 = axis i := by
  simp [axis]
  ring

theorem axis_mid {k : ℕ} (i : Fin k) : axis i.castSucc.succ = axis i := by
  linarith [axis_left i.castSucc, axis_right i]

theorem axis_far (k : ℕ) : axis (Fin.last k).succ = ((k:ℝ)+1)/2 := by
  simp [axis]
  ring

theorem centers_split (k : ℕ) (a : ℝ) :
    centers (k+2) a = centers k a + rim (k+1) a := by
  unfold centers rim
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [axis_zero, axis_mid, axis_far, Nat.cast_add, Nat.cast_one]
  exact add_left_comm _ _ _

theorem ends_split (k : ℕ) (a : ℝ) :
    ends (k+1) a = centers k (2*a) + rim (k+1) a := by
  have h₁ : axis (0 : Fin (k+1)) - 1/2 = -((k:ℝ)+1)/2 := by rw [axis_zero]; ring
  have h₂ : axis (Fin.last k) + 1/2 = ((k:ℝ)+1)/2 := by rw [axis_last]; ring
  unfold ends twin rim
  rw [sum_add_distrib, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc (fun i : Fin (k+1) => point (axis i + 1/2) a)]
  simp only [axis_left, axis_right, h₁, h₂, Nat.cast_add, Nat.cast_one]
  rw [two_mul, ← centers_add]
  unfold centers
  rw [add_comm (point _ a) (∑ i : Fin k, point (axis i) a), add_add_add_comm]

/-- The local operations used to balance a block. -/
inductive Block (x : ℝ) : Load → Load → Prop
  | center (g : ℝ) (hg : 0 ≤ g) : Block x (twin x g) (point x (2*g+1))
  | carry {A B : Load} (h : Block x A B) {p a : ℝ}
      (hp : p = x-1/2 ∨ p = x ∨ p = x+1/2) (ha : 0 ≤ a) :
      Block x (A + point p a) (B + point p a)

theorem Block.plain (x a : ℝ) (ha : 0 ≤ a) :
    Block x (point x a) (point x (a+1)) := by
  have h := (Block.center (x := x) 0 le_rfl).carry (p := x) (Or.inr (Or.inl rfl)) ha
  simpa only [twin, point_zero, add_zero, zero_add, mul_zero, point_add, add_comm 1 a] using h

def Row (k : ℕ) (A B : Load) : Prop :=
  ∃ u v : Fin k → Load, (∀ i, Block (axis i) (u i) (v i)) ∧
    (∑ i, u i) = A ∧ (∑ i, v i) = B

theorem Row.basic (k : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    Row k (ends k g) (centers k (2*g+1)) :=
  ⟨_, _, fun i => Block.center (x := axis i) g hg, rfl, rfl⟩

variable {k : ℕ} {A B : Load}

theorem Row.pass (r : Row k A B) (w : Fin k → Load)
    (hw : ∀ i U V, Block (axis i) U V → Block (axis i) (U + w i) (V + w i)) :
    Row k (A + ∑ i, w i) (B + ∑ i, w i) := by
  obtain ⟨u, v, h, rfl, rfl⟩ := r
  exact ⟨fun i => u i + w i, fun i => v i + w i,
    fun i => hw i _ _ (h i), sum_add_distrib, sum_add_distrib⟩

theorem Row.passCenters (r : Row k A B) {b : ℝ} (hb : 0 ≤ b) :
    Row k (A + centers k b) (B + centers k b) :=
  r.pass (fun i => point (axis i) b) fun _ _ _ h => h.carry (Or.inr (Or.inl rfl)) hb

theorem Row.passEnds (r : Row k A B) {g : ℝ} (hg : 0 ≤ g) :
    Row k (A + ends k g) (B + ends k g) := by
  apply r.pass (fun i => twin (axis i) g)
  intro i U V h
  unfold twin
  rw [← add_assoc, ← add_assoc]
  exact (h.carry (Or.inl rfl) hg).carry (Or.inr (Or.inr rfl)) hg

theorem Row.passOne (r : Row k A B) (i : Fin k) {p a : ℝ}
    (hp : p = axis i - 1/2 ∨ p = axis i ∨ p = axis i + 1/2) (ha : 0 ≤ a) :
    Row k (A + point p a) (B + point p a) := by
  have h := r.pass (fun j => if j = i then point p a else 0) (by
    intro j U V h
    by_cases e : j = i
    · subst j
      simpa using h.carry hp ha
    · simpa [e] using h)
  simpa using h

theorem Row.passRim (r : Row (k+1) A B) {a : ℝ} (ha : 0 ≤ a) :
    Row (k+1) (A + rim (k+1) a) (B + rim (k+1) a) := by
  unfold rim
  rw [← add_assoc, ← add_assoc]
  refine Row.passOne ?_ (Fin.last k) (Or.inr (Or.inr (by rw [axis_last]; push_cast; ring))) ha
  exact r.passOne 0 (Or.inl (by rw [axis_zero]; push_cast; ring)) ha

def frame (w : Fin k → Load) (a : ℝ) : Fin (k+2) → Load :=
  Fin.cons (point (-((k+1:ℕ):ℝ)/2) a) (Fin.snoc w (point (((k+1:ℕ):ℝ)/2) a))

theorem sum_frame (w : Fin k → Load) (a : ℝ) :
    (∑ i, frame w a i) = (∑ i, w i) + rim (k+1) a := by
  unfold frame rim
  rw [Fin.sum_cons, Fin.sum_snoc]
  exact add_left_comm _ _ _

theorem Row.widen (r : Row k A B) {a : ℝ} (ha : 0 ≤ a) :
    Row (k+2) (A + rim (k+1) a) (B + rim (k+1) (a+1)) := by
  obtain ⟨u, v, h, rfl, rfl⟩ := r
  refine ⟨frame u a, frame v (a+1), ?_, sum_frame u a, sum_frame v (a+1)⟩
  intro i
  cases i using Fin.cases
  · simp only [frame, Fin.cons_zero, axis_zero]
    exact Block.plain _ a ha
  · rename_i i
    cases i using Fin.lastCases
    · simp only [frame, Fin.cons_succ, Fin.snoc_last, axis_far, Nat.cast_add, Nat.cast_one]
      exact Block.plain _ a ha
    · rename_i j
      simpa only [frame, Fin.cons_succ, Fin.snoc_castSucc, axis_mid] using h j

end OMA.Stk.PD
end

noncomputable section
namespace OMA.Stk.PD

open Finset

def Contact (x : ℝ) (A : Load) : Prop := ∀ p, 0 ≤ A p ∧ (A p ≠ 0 → |p-x| ≤ 1/2)

variable {x y c : ℝ} {A B : Load}

theorem point_contact (hy : y = x-1/2 ∨ y = x ∨ y = x+1/2) (hc : 0 ≤ c) :
    Contact x (point y c) := by
  intro p
  refine ⟨if_nn hc, ?_⟩
  intro h
  have he : p = y := by
    by_contra hne
    simp [point, hne] at h
  rw [he, abs_le]
  rcases hy with h' | h' | h' <;> constructor <;> linarith

theorem Contact.add (ha : Contact x A) (hb : Contact x B) : Contact x (A+B) := by
  intro p
  refine ⟨add_nonneg (ha p).1 (hb p).1, ?_⟩
  intro h
  by_cases e : A p = 0
  · exact (hb p).2 (by simpa [e] using h)
  · exact (ha p).2 e

theorem Block.contact (h : Block x A B) : Contact x A ∧ Contact x B := by
  induction h with
  | center a ha =>
    exact ⟨(point_contact (Or.inl rfl) ha).add (point_contact (Or.inr (Or.inr rfl)) ha),
      point_contact (Or.inr (Or.inl rfl)) (by linarith)⟩
  | carry _ hp ha ih =>
    exact ⟨ih.1.add (point_contact hp ha), ih.2.add (point_contact hp ha)⟩

theorem sum_point (S : Finset ℝ) (g : ℝ → ℝ) (a : ℝ) (hx : x ∈ S) :
    (∑ p ∈ S, point x a p * g p) = a * g x := by
  simp [point, ite_mul, hx]

/-- Test with the constant function for force and the identity for moment. -/
theorem Block.balance (h : Block x A B) (S : Finset ℝ)
    (hl : x-1/2 ∈ S) (hm : x ∈ S) (hr : x+1/2 ∈ S)
    (g : ℝ → ℝ) (hg : g (x-1/2) + g (x+1/2) = 2*g x) :
    (∑ p ∈ S, B p * g p) = g x + ∑ p ∈ S, A p * g p := by
  induction h with
  | center a _ =>
    simp only [twin, Pi.add_apply, add_mul, sum_add_distrib, sum_point S g _ hl,
      sum_point S g _ hr, sum_point S g _ hm]
    linarith [congrArg (fun z => a*z) hg]
  | carry _ _ _ ih =>
    simp only [Pi.add_apply, add_mul, sum_add_distrib, ih, add_assoc]

end OMA.Stk.PD
end
end

section
noncomputable section
namespace OMA.Stk.PD

variable {k n : ℕ} {A B : Load} {a b : ℝ}

/-- Load on the k internal positions and two outside ends of a (k+1)-row. -/
def extra (k : ℕ) (a b : ℝ) : Load := centers k b + rim (k+1) a

theorem Row.narrow (r : Row (k+1) A B) (ha : b/2 ≤ a) (hb : 0 ≤ b) :
    Row (k+1) (A + extra k a b) (B + extra k a b) := by
  have h := (r.passEnds (show 0 ≤ b/2 by linarith)).passRim (sub_nonneg.mpr ha)
  rw [ends_split, show 2*(b/2) = b by ring, add_assoc A, add_assoc B,
    add_assoc (centers k b), rim_add, show b/2+(a-b/2) = a by ring] at h
  exact h

theorem Row.wide (r : Row k A B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Row (k+2) (A + extra k a b) (B + extra k (a+1) b) := by
  unfold extra
  rw [← add_assoc, ← add_assoc]
  exact (r.passCenters hb).widen ha

/-- Alternating rows, beginning and ending at width k+1, with n rows of width k. -/
inductive Alt (k : ℕ) : ℕ → Load → Load → Prop
  | one {U V} (r : Row (k+1) U V) : Alt k 0 U V
  | more {n U V W Z} (r : Row (k+1) U V) (s : Row k V W) (t : Alt k n W Z) :
      Alt k (n+1) U Z

/-- Widen every second row while threading the extra loads through the slab.
Only the two outer loads increase, by exactly one per widened row. -/
theorem Alt.surround {Q R : Load} (h : Alt k n A B) (hb : 0 ≤ b) (ha : b/2 ≤ a)
    (top : Row (k+2) Q (A + extra k a b))
    (bot : Row (k+2) (B + extra k (a+n) b) R) :
    Alt (k+1) (n+1) Q R := by
  induction h generalizing a Q with
  | one r =>
    refine Alt.more top (r.narrow ha hb) (.one ?_)
    simpa using bot
  | @more n U V W Z r s t ih =>
    refine Alt.more top (r.narrow ha hb) (ih (a := a+1) (by linarith)
      (s.wide (by linarith) hb) ?_)
    rw [show a+1+(n:ℝ) = a+(↑(n+1:ℕ) : ℝ) by push_cast; ring]
    exact bot

theorem top_row (k : ℕ) (f : ℝ) (hf : 0 ≤ f) :
    Row (k+2) (ends (k+2) (((k:ℝ)+1)*f))
      (ends (k+1) (k*f) + extra k (((k:ℝ)+2)*f+1) (2*f+1)) := by
  have h := Row.basic (k+2) (show 0 ≤ ((k:ℝ)+1)*f from
    mul_nonneg (add_nonneg (Nat.cast_nonneg k) zero_le_one) hf)
  rw [centers_split] at h
  unfold extra
  rw [ends_split k, add_add_add_comm, centers_add, rim_add,
    show 2*((k:ℝ)*f)+(2*f+1) = 2*(((k:ℝ)+1)*f)+1 by ring,
    show (k:ℝ)*f+(((k:ℝ)+2)*f+1) = 2*(((k:ℝ)+1)*f)+1 by ring]
  exact h

theorem bottom_row (k : ℕ) (f : ℝ) (hf : 0 ≤ f) :
    Row (k+3)
      (ends (k+1) (((k:ℝ)+2)*f+k+1) + extra (k+1) ((((k:ℝ)+3)*f+1)+k) (2*f+1))
      (ends (k+2) (((k:ℝ)+3)*f+k+2)) := by
  have hk : 0 ≤ (k:ℝ)*f := mul_nonneg (Nat.cast_nonneg k) hf
  have hn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have h := (Row.basic (k+1) (show 0 ≤ ((k:ℝ)+2)*f+k+1 by linarith)).wide
    (show 0 ≤ (((k:ℝ)+3)*f+1)+k by linarith) (show 0 ≤ 2*f+1 by linarith)
  unfold extra at h ⊢
  rw [← add_assoc (centers (k+1) _), centers_add,
    show 2*(((k:ℝ)+2)*f+k+1)+1+(2*f+1) = 2*(((k:ℝ)+3)*f+k+2) by ring,
    show (((k:ℝ)+3)*f+1)+k+1 = ((k:ℝ)+3)*f+k+2 by ring] at h
  rw [ends_split (k+1)]
  exact h

/-- The slab of width n+2, with load (n+1)f at each end of each top block. -/
theorem slab (n : ℕ) (f : ℝ) (hf : 0 ≤ f) :
    Alt (n+1) n (ends (n+2) (((n:ℝ)+1)*f))
      (ends (n+1) (((n:ℝ)+2)*f+n+1)) := by
  induction n with
  | zero =>
    apply Alt.one
    have h := Row.basic 2 hf
    rw [centers_split 0] at h
    rw [ends_split 0]
    simpa [centers] using h
  | succ n ih =>
    have hs := top_row (n+1) f hf
    push_cast at hs ⊢
    rw [show (n:ℝ)+1+2 = n+3 by ring] at hs ⊢
    rw [show ((n:ℝ)+3)*f+(n+1)+1 = (n+3)*f+n+2 by ring]
    have hn : 0 ≤ (n:ℝ)*f := mul_nonneg (Nat.cast_nonneg n) hf
    exact ih.surround (by linarith) (by linarith) hs (bottom_row n f hf)

end OMA.Stk.PD
end

noncomputable section
namespace OMA.Stk.PD

open Finset

/-- A stack under load A. At each level the two descriptions of the interface
are equal as functions of horizontal position. -/
structure Tower (ι : Type) [Fintype ι] (A : Load) where
  x : ι → ℝ
  L : ι → ℕ
  H : ℕ
  u : ι → Load
  v : ι → Load
  t : ℝ
  pos : 1 ≤ H
  height : H ≤ Fintype.card ι
  bounds : ∀ i, 1 ≤ L i ∧ L i ≤ H
  gap : ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i - x j|
  base : ∃! i, L i = 1
  block : ∀ i, Block (x i) (u i) (v i)
  table : 0 ≤ t
  flow : ∀ l : ℕ,
    (∑ i, if L i - 1 = l then v i else 0) + (if H = l then A else 0) =
    (if 0 = l then point 0 t else 0) + (∑ i, if L i = l then u i else 0)

variable {ι : Type} [Fintype ι] {A B : Load} {k n : ℕ}

theorem axis_gap (i j : Fin k) (h : i ≠ j) : 1 ≤ |axis i - axis j| := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with hij | hji
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    apply le_trans _ (neg_le_abs _)
    unfold axis
    linarith
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hji
    apply le_trans _ (le_abs_self _)
    unfold axis
    linarith

def Tower.put (s : Tower ι B) (hk : 1 ≤ k) (u v : Fin k → Load)
    (bl : ∀ i, Block (axis i) (u i) (v i))
    (inflow : (∑ i, u i) = A) (outflow : (∑ i, v i) = B) :
    Tower (ι ⊕ Fin k) A where
  x := Sum.elim s.x axis
  L := Sum.elim s.L (fun _ => s.H + 1)
  H := s.H + 1
  u := Sum.elim s.u u
  v := Sum.elim s.v v
  t := s.t
  pos := Nat.succ_pos _
  height := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add s.height hk
  bounds := by
    rintro (i | i)
    · exact ⟨(s.bounds i).1, Nat.le_succ_of_le (s.bounds i).2⟩
    · exact ⟨Nat.succ_pos _, le_rfl⟩
  gap := by
    rintro (i | i) (j | j) h e
    · exact s.gap i j (fun h' => h (congrArg Sum.inl h')) e
    · exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le (s.bounds i).2)) e)
    · exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le (s.bounds j).2)) e.symm)
    · exact axis_gap i j (fun h' => h (congrArg Sum.inr h'))
  base := by
    obtain ⟨i, hi, hu⟩ := s.base
    refine ⟨Sum.inl i, hi, ?_⟩
    rintro (j | j) hj
    · exact congrArg Sum.inl (hu j hj)
    · change s.H + 1 = 1 at hj
      have := s.pos
      omega
  block := by
    rintro (i | i)
    · exact s.block i
    · exact bl i
  table := s.table
  flow := by
    intro l
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change ((∑ i, if s.L i - 1 = l then s.v i else 0) +
        (∑ i, if s.H = l then v i else 0)) + (if s.H+1 = l then A else 0) =
      (if 0 = l then point 0 s.t else 0) + ((∑ i, if s.L i = l then s.u i else 0) +
        (∑ i, if s.H+1 = l then u i else 0))
    simp only [sum_ite_irrel, sum_const_zero, inflow, outflow]
    rw [s.flow l, add_assoc]

/-- Existence with a marked right end and a prescribed load. -/
def Built (n : ℕ) (A : Load) (h : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : Tower ι A),
    Fintype.card ι = n ∧ ∃ i, h ≤ s.x i + 1/2

theorem base_built {g : ℝ} (hg : 0 ≤ g) : Built 1 (ends 1 g) (1/2) := by
  have h : ends 1 g = twin 0 g := by simp [ends, axis]
  rw [h]
  let s : Tower (Fin 1) (twin 0 g) := {
    x := fun _ => 0
    L := fun _ => 1
    H := 1
    u := fun _ => twin 0 g
    v := fun _ => point 0 (2*g+1)
    t := 2*g+1
    pos := le_rfl
    height := by simp
    bounds := fun _ => ⟨le_rfl, le_rfl⟩
    gap := fun _ _ hne => False.elim (hne (Subsingleton.elim _ _))
    base := ⟨0, rfl, fun _ _ => Subsingleton.elim _ _⟩
    block := fun _ => Block.center _ hg
    table := by linarith
    flow := fun _ => by rw [Fin.sum_univ_one, Fin.sum_univ_one] }
  exact ⟨Fin 1, inferInstance, s, Fintype.card_fin 1, 0, by change (1:ℝ)/2 ≤ 0 + 1/2; simp⟩

theorem Row.put {h : ℝ} (r : Row (k+1) A B) (s : Built n B h) :
    Built (n+(k+1)) A (((k+1:ℕ):ℝ)/2) := by
  obtain ⟨ι, fi, t, hn, _⟩ := s
  obtain ⟨u, v, bl, hu, hv⟩ := r
  refine ⟨ι ⊕ Fin (k+1), inferInstance, t.put (Nat.succ_pos _) u v bl hu hv,
    by rw [Fintype.card_sum, Fintype.card_fin, hn], Sum.inr (Fin.last k), ?_⟩
  change ((k+1:ℕ):ℝ)/2 ≤ axis (Fin.last k) + 1/2
  rw [axis_last]
  push_cast
  exact le_of_eq (by ring)

end OMA.Stk.PD
end
end

section
noncomputable section
namespace OMA.Stk.PD

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The contribution at a fixed point for blocks at the indicated interfaces. -/
def share (T : ℕ → ℝ) (l k : ℕ) (a b : ℝ) : ℝ :=
  if l = k then a*b / T l else 0

theorem share_flip (T : ℕ → ℝ) (l k : ℕ) (a b : ℝ) :
    share T l k a b = share T k l b a := by
  by_cases h : l = k
  · simp [share, h, mul_comm]
  · simp [share, h, Ne.symm h]

theorem margin_le (s : ι → ℕ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (i : ι) :
    u i ≤ ∑ j, if s j = s i then u j else 0 := by
  have h : ∀ j ∈ (univ : Finset ι), 0 ≤ (if s j = s i then u j else 0) :=
    fun j _ => if_nn (hu j)
  simpa using single_le_sum h (mem_univ i)

theorem share_sum (T : ℕ → ℝ) (l : ℕ) (a : ℝ) (s : ι → ℕ) (v : ι → ℝ)
    (ha : 0 ≤ a) (hle : a ≤ T l)
    (hT : T l = ∑ j, if s j = l then v j else 0) :
    ∑ j, share T l (s j) a (v j) = a := by
  calc
    _ = a * (∑ j, if s j = l then v j else 0) / T l := by
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro j _
      by_cases h : l = s j
      · simp [share, h]
      · simp [share, h, Ne.symm h]
    _ = a := by
      rw [← hT]
      by_cases hz : T l = 0
      · have : a = 0 := le_antisymm (hle.trans hz.le) ha
        simp [this]
      · exact mul_div_cancel_right₀ a hz

/-- Match two nonnegative families with the same total on each level. -/
theorem couple (s : ι → ℕ) (t : κ → ℕ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (eq : ∀ l, (∑ i, if s i = l then u i else 0) = ∑ j, if t j = l then v j else 0) :
    ∃ w : ι → κ → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≠ 0 → s i = t j ∧ u i ≠ 0 ∧ v j ≠ 0) ∧
      (∀ i, ∑ j, w i j = u i) ∧ (∀ j, ∑ i, w i j = v j) := by
  let T := fun l => ∑ i, if s i = l then u i else 0
  refine ⟨fun i j => share T (s i) (t j) (u i) (v j), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact if_nn (div_nonneg (mul_nonneg (hu i) (hv j))
      ((hu i).trans (margin_le s u hu i)))
  · intro i j h
    refine ⟨?_, ?_, ?_⟩
    · by_contra e
      simp [share, e] at h
    · intro e
      simp [share, e] at h
    · intro e
      simp [share, e] at h
  · intro i
    exact share_sum T _ _ t v (hu i) (margin_le s u hu i) (eq _)
  · intro j
    have h : v j ≤ T (t j) := (margin_le t v hv j).trans_eq (eq _).symm
    calc
      _ = ∑ i, share T (t j) (s i) (v j) (u i) :=
        sum_congr rfl fun i _ => share_flip _ _ _ _ _
      _ = _ := share_sum T _ _ s u (hv j) h rfl

theorem weighted_bound (S : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) (hw : ∀ p, 0 ≤ w p)
    (hx : ∀ p, w p ≠ 0 → |p - x| ≤ 1/2) :
    |(∑ p ∈ S, w p * p) - (∑ p ∈ S, w p) * x| ≤ (∑ p ∈ S, w p) / 2 := by
  rw [sum_mul, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  by_cases h : w p = 0
  · simp [h]
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw p)]
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hx p h) (hw p)

end OMA.Stk.PD
end

noncomputable section
namespace OMA.Stk.PD

open Finset

variable {ι : Type} [Fintype ι] (s : Tower ι 0)

def Tower.level : Option ι → ℕ
  | none => 0
  | some j => s.L j

def Tower.receive : Option ι → Load
  | none => point 0 s.t
  | some j => s.u j

theorem Tower.paired (p : ℝ) :
    ∃ w : ι → Option ι → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≠ 0 → s.L i - 1 = s.level j ∧ s.v i p ≠ 0 ∧ s.receive j p ≠ 0) ∧
      (∀ i, ∑ j, w i j = s.v i p) ∧ (∀ j, ∑ i, w i j = s.receive j p) := by
  refine couple (fun i => s.L i - 1) s.level (fun i => s.v i p)
    (fun j => s.receive j p) (fun i => ((s.block i).contact.2 p).1) ?_ ?_
  · rintro (_ | j)
    · exact if_nn s.table
    · exact ((s.block j).contact.1 p).1
  · intro l
    rw [Fintype.sum_option]
    change (∑ i, if s.L i - 1 = l then s.v i p else 0) =
      (if 0 = l then point 0 s.t p else 0) + ∑ j, if s.L j = l then s.u j p else 0
    have h := congrFun (s.flow l) p
    simpa only [ite_self, add_zero, Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply] using h

def Tower.sites : Finset ℝ :=
  univ.biUnion fun i => {s.x i - 1/2, s.x i, s.x i + 1/2}

def Tower.w (p : ℝ) := (s.paired p).choose

theorem Tower.integrate (i : ι) (g : ℝ → ℝ)
    (hg : g (s.x i - 1/2) + g (s.x i + 1/2) = 2*g (s.x i)) :
    (∑ j, ∑ p ∈ s.sites, s.w p i j * g p) =
      g (s.x i) + ∑ k, ∑ p ∈ s.sites, s.w p k (some i) * g p := by
  have h₁ (p : ℝ) : ∑ j, s.w p i j = s.v i p := (s.paired p).choose_spec.2.2.1 i
  have h₂ (p : ℝ) : ∑ k, s.w p k (some i) = s.u i p := (s.paired p).choose_spec.2.2.2 (some i)
  rw [sum_comm, sum_comm (s := univ) (t := s.sites)]
  simp only [← sum_mul, h₁, h₂]
  refine (s.block i).balance s.sites ?_ ?_ ?_ g hg <;>
    exact mem_biUnion.mpr ⟨i, mem_univ _, by simp⟩

theorem Tower.edge (i : ι) (j : Option ι) (h : (∑ p ∈ s.sites, s.w p i j) ≠ 0) :
    s.L i = s.level j + 1 := by
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero h
  have hl := ((s.paired p).choose_spec.2.1 i j hp).1
  exact (Nat.sub_add_cancel (s.bounds i).1).symm.trans (congrArg (· + 1) hl)

def Tower.pile [DecidableEq ι] : Pile ι where
  x := s.x
  L := s.L
  f := fun i j => ∑ p ∈ s.sites, s.w p i j
  m := fun i j => ∑ p ∈ s.sites, s.w p i j * p
  low := fun i => (s.bounds i).1
  high := fun i => (s.bounds i).2.trans s.height
  gap := s.gap
  nonneg := fun i j => sum_nonneg fun p _ => (s.paired p).choose_spec.1 i j
  onTable := fun i h => s.edge i none h
  onBlock := fun i j h => s.edge i (some j) h
  source := by
    intro i j
    exact weighted_bound _ _ _ (fun p => (s.paired p).choose_spec.1 i j)
      (fun p h => ((s.block i).contact.2 p).2 ((s.paired p).choose_spec.2.1 i j h).2.1)
  table := by
    intro i
    apply sum_nonpos
    intro p _
    by_cases h : s.w p i none = 0
    · simp [h]
    have he := ((s.paired p).choose_spec.2.1 i none h).2.2
    have hz : p = 0 := by
      by_contra hn
      simp [receive, point, hn] at he
    simp [hz]
  target := by
    intro i j
    exact weighted_bound _ _ _ (fun p => (s.paired p).choose_spec.1 i (some j))
      (fun p h => ((s.block j).contact.1 p).2 ((s.paired p).choose_spec.2.1 i (some j) h).2.2)
  force := fun i => by simpa only [mul_one] using s.integrate i (fun _ => 1) (by norm_num)
  moment := fun i => s.integrate i (fun p => p) (by ring)
  base := s.base

theorem Built.realized {n : ℕ} {h : ℝ} (b : Built n 0 h) : Realized n h := by
  classical
  obtain ⟨ι, fi, t, hn, e⟩ := b
  exact ⟨ι, fi, inferInstance, t.pile, hn, e⟩

end OMA.Stk.PD
end

namespace OMA.Stk

namespace PD

theorem Alt.put {k n m : ℕ} {A B : Load} {h : ℝ}
    (r : Alt (k+1) n A B) (base : Built m B h) :
    Built (m + (n+1)*(k+2) + n*(k+1)) A (((k+2:ℕ):ℝ)/2) := by
  induction r with
  | one t =>
    rw [zero_add, one_mul, zero_mul, add_zero]
    exact t.put base
  | @more n U V W Z t u _ ih =>
    rw [show m + (n+1+1)*(k+2) + (n+1)*(k+1) =
      m + (n+1)*(k+2) + n*(k+1) + (k+1) + (k+2) by ring]
    exact t.put (u.put (ih base))

theorem build (n : ℕ) (g : ℝ) (hg : 0 ≤ g) :
    Built (size (n+1)) (ends (n+1) g) (((n+1:ℕ):ℝ)/2) := by
  induction n generalizing g with
  | zero => simpa [size] using base_built hg
  | succ n ih =>
    have hp : 0 < (n:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    let f := g / ((n:ℝ)+1)
    have hf : 0 ≤ f := div_nonneg hg hp.le
    have hr : ((n:ℝ)+1)*f = g := mul_div_cancel₀ g hp.ne'
    have h := slab n f hf
    rw [hr] at h
    have hb : 0 ≤ ((n:ℝ)+2)*f+n+1 :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) hf) (Nat.cast_nonneg n)) zero_le_one
    rw [size, show size (n+1) + 2*(n+1)^2 =
      size (n+1) + (n+1)*(n+2) + n*(n+1) by ring]
    exact h.put (ih _ hb)

end PD

theorem parabolic (d : ℕ) (hd : 1 ≤ d) : Realized (size d) ((d : ℝ) / 2) := by
  cases d with
  | zero => omega
  | succ n =>
    have h := PD.build n 0 le_rfl
    have h0 : PD.ends (n+1) 0 = 0 := by simp [PD.ends, PD.twin, PD.point_zero]
    rw [h0] at h
    exact h.realized

end OMA.Stk
end

section
namespace OMA.Stk

theorem pe_weaken {n : ℕ} {x y : ℝ} (r : Realized n y) (h : x ≤ y) : Realized n x := by
  obtain ⟨ι, f, e, s, hc, i, hi⟩ := r
  exact ⟨ι, f, e, s, hc, i, h.trans hi⟩

theorem pe_C_succ (k : ℕ) : C (k + 1) = C k + (1 / 2 : ℝ) / ((k : ℝ) + 1) :=
  Finset.sum_range_succ _ _

private theorem pe_C_mono {b n : ℕ} (h : b ≤ n) : C b ≤ C n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pe_C_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private theorem pe_log_increment (x : ℝ) (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 2 * ((1 / 2) / x) := by
  rw [← Real.log_div (by positivity) hx.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  rw [add_div, div_self hx.ne']
  ring

private theorem pe_harmonic {b n : ℕ} (h : b ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log ((b : ℝ) + 1) ≤ 2 * (C n - C b) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pe_C_succ, Nat.cast_succ]
    linarith only [ih, pe_log_increment ((k : ℝ) + 1) (by positivity)]

private theorem pe_exp {x t : ℝ} (ht : 0 ≤ t)
    (h : x ≤ (1 + t / 16 + (t / 16)^2 / 2 + (t / 16)^3 / 6 + (t / 16)^4 / 24)^16) :
    x ≤ Real.exp t := by
  have hp (z : ℝ) (hz : 0 ≤ z) :
      1 + z + z^2 / 2 + z^3 / 6 + z^4 / 24 ≤ Real.exp z := by
    have hs := Real.sum_le_exp_of_nonneg hz 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  refine h.trans ((pow_le_pow_left₀ (by positivity) (hp (t / 16) (by positivity)) 16).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

private theorem pe_interval {n b u : ℕ} {y : ℝ} (hn : 0 < n) (hb : b ≤ n) (hu : n ≤ u)
    (hexp : (u : ℝ) * ((b : ℝ) + 1) ≤ Real.exp (2 * (y + 39 / 50))) :
    Real.log n - 39 / 50 ≤ y + (C n - C b) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu' : (n : ℝ) ≤ u := by exact_mod_cast hu
  have ht : Real.log n + Real.log ((b : ℝ) + 1) ≤ 2 * (y + 39 / 50) := by
    rw [← Real.log_mul hn'.ne' (by positivity), Real.log_le_iff_le_exp (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu' (by positivity)).trans hexp
  have hl : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn' (le_add_of_nonneg_right zero_le_one)
  linarith only [pe_harmonic hb, hl, ht]

private theorem pe_size_succ (d : ℕ) : size (d + 1) = size d + 2 * d^2 := rfl

private theorem pe_size_lower (d : ℕ) (hd : 14 ≤ d) :
    4 * ((d : ℝ) + 1)^2 ≤ (size (d + 1) : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show size (14 + 1) = 2031 by decide]
    norm_num
  | succ d hd ih =>
    rw [pe_size_succ (d + 1)]
    push_cast
    have h : (14 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [ih, h, sq_nonneg ((d : ℝ) - 14)]

private theorem pe_size_exp (d : ℕ) (hd : 14 ≤ d) :
    (size (d + 1) : ℝ) ≤ Real.exp ((d : ℝ) / 2 + 39 / 50) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show size (14 + 1) = 2031 by decide]
    apply pe_exp <;> norm_num
  | succ d hd ih =>
    rw [pe_size_succ (d + 1)]
    push_cast
    calc
      _ ≤ (size (d + 1) : ℝ) * (1 / 2 + 1) := by linarith only [pe_size_lower d hd]
      _ ≤ Real.exp ((d : ℝ) / 2 + 39 / 50) * Real.exp (1 / 2) :=
        mul_le_mul ih (Real.add_one_le_exp _) (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem pe_bracket (n : ℕ) (hn : 1639 ≤ n) :
    ∃ d : ℕ, 14 ≤ d ∧ size d ≤ n ∧ n < size (d + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨14, le_rfl, by decide, by decide⟩
  | succ n _ ih =>
    obtain ⟨d, hd, hl, hu⟩ := ih
    by_cases h : n + 1 < size (d + 1)
    · exact ⟨d, hd, hl.trans (Nat.le_succ n), h⟩
    refine ⟨d + 1, hd.trans (Nat.le_succ d), Nat.le_of_not_gt h, ?_⟩
    rw [pe_size_succ (d + 1)]
    exact lt_of_le_of_lt (Nat.succ_le_of_lt hu) (Nat.lt_add_of_pos_right (by positivity))

theorem pe_log
    (X : ∀ {a n : ℕ} {h : ℝ}, Realized a h → a ≤ n → Realized n (h + (C n - C a)))
    (P : ∀ d : ℕ, 1 ≤ d → Realized (size d) ((d : ℝ) / 2))
    (r70 : Realized 70 (3669 / 1000)) (r95 : Realized 95 4)
    (r131 : Realized 131 (9 / 2)) (r283 : Realized 283 6)
    (n : ℕ) (hn : 70 ≤ n) : Realized n (Real.log n - 39 / 50) := by
  have hn' : 0 < n := by omega
  by_cases h95 : n < 95
  · refine pe_weaken (X r70 hn) (pe_interval (u := 94) hn' hn (by omega) ?_)
    apply pe_exp <;> norm_num
  by_cases h131 : n < 131
  · have hb : 95 ≤ n := by omega
    refine pe_weaken (X r95 hb) (pe_interval (u := 130) hn' hb (by omega) ?_)
    apply pe_exp <;> norm_num
  by_cases h283 : n < 283
  · have hb : 131 ≤ n := by omega
    refine pe_weaken (X r131 hb) (pe_interval (u := 282) hn' hb (by omega) ?_)
    apply pe_exp <;> norm_num
  by_cases h1639 : n < 1639
  · have hb : 283 ≤ n := by omega
    refine pe_weaken (X r283 hb) (pe_interval (u := 1638) hn' hb (by omega) ?_)
    apply pe_exp <;> norm_num
  obtain ⟨d, hd, hl, hu⟩ := pe_bracket n (by omega)
  refine pe_weaken (X (P d (by omega)) hl) ?_
  have hcast : (n : ℝ) ≤ size (d + 1) := by exact_mod_cast hu.le
  have hlog := (Real.log_le_iff_le_exp (show (0 : ℝ) < n by positivity)).2
    (hcast.trans (pe_size_exp d hd))
  linarith only [hlog, pe_C_mono hl]

end OMA.Stk
end

section
open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

namespace OMA.Stk

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x : ℝ),
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    let E : List (ℕ × ℝ) := [
    (12, 77/40), (14, 1019/500), (16, 2143/1000), (18, 1117/500),
    (20, 1159/500), (22, 479/200), (23, 243/100), (24, 493/200),
    (25, 25269/10000), (26, 25689/10000), (27, 26067/10000), (28, 26431/10000),
    (29, 13381/5000), (30, 6771/2500), (31, 27401/10000), (32, 13857/5000),
    (33, 28019/10000), (34, 28313/10000), (35, 5719/2000), (36, 7217/2500),
    (37, 364/125), (38, 29389/10000), (39, 14783/5000), (40, 7453/2500),
    (41, 15147/5000), (42, 30529/10000), (43, 123/40), (44, 6193/2000),
    (45, 1247/400), (46, 15687/5000), (47, 7891/2500), (48, 317/100),
    (53, 33/10), (70, 3669/1000), (95, 4), (131, 9/2)]
    ((70 ≤ n ∧ x ≤ Real.log n - 39/50) ∨
      ∃ b ∈ E, b.1 ≤ n ∧ x ≤ b.2 + (C n-C b.1)) →
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ x ≤ overhang hn t

private theorem pe_next
    (X : ∀ {a n : ℕ} {h : ℝ}, Realized a h → a ≤ n → Realized n (h + (C n - C a)))
    {a : ℕ} {h : ℝ} (r : Realized a h) :
    Realized (a + 1) (h + (1 / 2 : ℝ) / ((a : ℝ) + 1)) := by
  have hr := X r (Nat.le_succ a)
  rwa [pe_C_succ, add_sub_cancel_left] at hr

theorem step
    (A : ∀ {n : ℕ} (hn : 0 < n) {h : ℝ}, Realized n h → ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ h ≤ overhang hn t)
    (X : ∀ {a n : ℕ} {h : ℝ}, Realized a h → a ≤ n → Realized n (h + (C n - C a)))
    (S :
    Realized 12 (192507/100000) ∧ Realized 14 (407639/200000) ∧ Realized 16 (214361/100000) ∧
    Realized 18 (111717/50000) ∧ Realized 20 (231987/100000) ∧ Realized 22 (120511/50000) ∧ Realized 24 (49807/20000) ∧
    Realized 25 (252909/100000) ∧ Realized 26 (128509/50000) ∧ Realized 27 (260759/100000) ∧ Realized 28 (2643127/1000000) ∧
    Realized 29 (13383/5000) ∧ Realized 30 (270883/100000) ∧ Realized 31 (27401941/10000000) ∧ Realized 32 (2772393/1000000) ∧
    Realized 33 (28074391/10000000) ∧ Realized 34 (28406693/10000000) ∧ Realized 35 (2872349/1000000) ∧
    Realized 36 (3628431/1250000) ∧ Realized 38 (295939879/100000000) ∧ Realized 41 (304504889/100000000) ∧
    Realized 43 (2479367/800000) ∧ Realized 46 (31700727/10000000) ∧ Realized 53 (16647457/5000000) ∧
    Realized 70 (367592393/100000000) ∧ Realized 95 4 ∧ Realized 131 (9/2) ∧ Realized 283 6)
    (P : ∀ d : ℕ, 1 ≤ d → Realized (size d) ((d : ℝ) / 2)) : H2 := by
  obtain ⟨r12, r14, r16, r18, r20, r22, r24, r25, r26, r27,
    r28, r29, r30, r31, r32, r33, r34, r35, r36, r38,
    r41, r43, r46, r53, r70, r95, r131, r283⟩ := S
  have r70' : Realized 70 (3669 / 1000) := pe_weaken r70 (by norm_num)
  intro n hn x c E h
  apply A hn
  rcases h with ⟨hn70, hx⟩ | ⟨b, hb, hbn, hx⟩
  · exact pe_weaken (pe_log X P r70' r95 r131 r283 n hn70) hx
  · have hall : ∀ p ∈ E, Realized p.1 p.2 := by
      simp only [E, List.forall_mem_cons]
      exact ⟨pe_weaken r12 (by norm_num),
        pe_weaken r14 (by norm_num),
        pe_weaken r16 (by norm_num),
        pe_weaken r18 (by norm_num),
        pe_weaken r20 (by norm_num),
        pe_weaken r22 (by norm_num),
        pe_weaken (pe_next X r22) (by norm_num),
        pe_weaken r24 (by norm_num),
        pe_weaken r25 (by norm_num),
        pe_weaken r26 (by norm_num),
        pe_weaken r27 (by norm_num),
        pe_weaken r28 (by norm_num),
        pe_weaken r29 (by norm_num),
        pe_weaken r30 (by norm_num),
        pe_weaken r31 (by norm_num),
        pe_weaken r32 (by norm_num),
        pe_weaken r33 (by norm_num),
        pe_weaken r34 (by norm_num),
        pe_weaken r35 (by norm_num),
        pe_weaken r36 (by norm_num),
        pe_weaken (pe_next X r36) (by norm_num),
        pe_weaken r38 (by norm_num),
        pe_weaken (pe_next X r38) (by norm_num),
        pe_weaken (pe_next X (pe_next X r38)) (by norm_num),
        pe_weaken r41 (by norm_num),
        pe_weaken (pe_next X r41) (by norm_num),
        pe_weaken r43 (by norm_num),
        pe_weaken (pe_next X r43) (by norm_num),
        pe_weaken (pe_next X (pe_next X r43)) (by norm_num),
        pe_weaken r46 (by norm_num),
        pe_weaken (pe_next X r46) (by norm_num),
        pe_weaken (pe_next X (pe_next X r46)) (by norm_num),
        pe_weaken r53 (by norm_num),
        r70',
        r95,
        r131, by simp⟩
    exact pe_weaken (X (hall b hb) hbn) hx

end OMA.Stk
end

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H2 :=
  OMA.Stk.step OMA.Stk.to_stack OMA.Stk.extend OMA.Stk.seeds OMA.Stk.parabolic
