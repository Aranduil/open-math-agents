import OMAReductions.R_oeis_a291123_R1_H4_R1_H2_R2_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A291123, part (iii)
-- Related work: @retiredrats uses a single union of shifted bitmaps
-- for a representation with one shift and no lower bound on that shift.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/874d694b28caf40b1383b13a99059ea19d53ab9c/proofs/oeis-a291123.R1.H4.R2.H1.lean
-- The valuation test in the statement is due to @op200.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/874d694b28caf40b1383b13a99059ea19d53ab9c/reductions/oeis-a291123.R1.H4.R1.H2.R2.lean (via LTS Wiki)

/-!
# Four distinct prime shifts for the ternary form in A291123

For every n in 17308..65535 there are at least four distinct t > 5
with 4t+3 prime and 4(n−2t(t+1))+1 a sum of two squares. This holds
even if a smaller t works, and includes all residue classes modulo 3.
We also obtain at least one such t throughout 3331..65535.

First mark the integers j(j+1)+w². For each distinct eligible label t
translate this set by 2t(t+1). The four rows of Counts maintain thresholds
one through four. A new label can raise a threshold by one exactly when
it covers this n. Updating all rows from their previous values ensures
that two representations for the same t never count as two shifts.
-/

namespace DistinctShifts

/-- Add one translated set for each label in the list. -/
def layer (base : ℕ) (d : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: ts => layer base d ts ||| (base <<< d t)

theorem layer_sound {base : ℕ} {d : ℕ → ℕ} {ts : List ℕ} {n : ℕ}
    (h : (layer base d ts).testBit n = true) :
    ∃ t ∈ ts, ∃ r : ℕ, base.testBit r = true ∧ n = d t + r := by
  induction ts with
  | nil => simp [layer] at h
  | cons t ts ih =>
    rw [layer, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with old | ⟨le,bit⟩
    · obtain ⟨u,hu,r,b,e⟩ := ih old
      exact ⟨u,List.mem_cons_of_mem _ hu,r,b,e⟩
    · exact ⟨t,by simp,n-d t,bit,(Nat.add_sub_of_le le).symm⟩

/-- The j-th bit in row k certifies k distinct labels covering j. -/
structure Counts where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def Counts.add (c : Counts) (b : ℕ) : Counts :=
  ⟨c.one ||| b, c.two ||| (c.one &&& b), c.three ||| (c.two &&& b),
    c.four ||| (c.three &&& b)⟩

def compute (base : ℕ) (d : ℕ → ℕ) : List ℕ → Counts
  | [] => ⟨0,0,0,0⟩
  | t :: ts => (compute base d ts).add (base <<< d t)

def Covers (base : ℕ) (d : ℕ → ℕ) (ts : List ℕ) (n k : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ ∀ t ∈ S, t ∈ ts ∧
    ∃ r : ℕ, base.testBit r = true ∧ n = d t + r

variable {base : ℕ} {d : ℕ → ℕ} {ts : List ℕ} {t n k : ℕ}

theorem Covers.keep (h : Covers base d ts n k) : Covers base d (t::ts) n k := by
  obtain ⟨S,sz,good⟩ := h
  refine ⟨S,sz,fun u hu => ?_⟩
  exact ⟨List.mem_cons_of_mem _ (good u hu).1,(good u hu).2⟩

theorem Covers.add (h : Covers base d ts n k) (fresh : t ∉ ts)
    (b : (base <<< d t).testBit n = true) : Covers base d (t::ts) n (k+1) := by
  obtain ⟨S,sz,good⟩ := h
  have ht : t ∉ S := fun u => fresh (good _ u).1
  refine ⟨insert t S,by rw [Finset.card_insert_of_notMem ht,sz],fun u hu => ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | old
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    exact ⟨by simp,n-d u,b.2,(Nat.add_sub_of_le b.1).symm⟩
  · exact ⟨List.mem_cons_of_mem _ (good u old).1,(good u old).2⟩

theorem Covers.step {a e : ℕ} (fresh : t ∉ ts)
    (prev : a.testBit n = true → Covers base d ts n (k+1))
    (prior : e.testBit n = true → Covers base d ts n k)
    (hit : (a ||| (e &&& (base <<< d t))).testBit n = true) :
    Covers base d (t::ts) n (k+1) := by
  rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_land,Bool.and_eq_true] at hit
  rcases hit with h | ⟨old,b⟩
  · exact (prev h).keep
  · exact (prior old).add fresh b

theorem compute_sound (distinct : ts.Nodup) :
    let c := compute base d ts
    (c.one.testBit n = true → Covers base d ts n 1) ∧
    (c.two.testBit n = true → Covers base d ts n 2) ∧
    (c.three.testBit n = true → Covers base d ts n 3) ∧
    (c.four.testBit n = true → Covers base d ts n 4) := by
  induction ts with
  | nil => simp [compute]
  | cons t ts ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih nd
    refine ⟨?_,Covers.step fresh h₂ h₁,Covers.step fresh h₃ h₂,Covers.step fresh h₄ h₃⟩
    intro bit
    change ((compute base d ts).one ||| (base <<< d t)).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true] at bit
    rcases bit with old | new
    · exact (h₁ old).keep
    · have h₀ : Covers base d ts n 0 := ⟨∅,rfl,by simp⟩
      exact h₀.add fresh new

def below (m : ℕ) := (1 <<< m) - 1
theorem below_bit {n m : ℕ} : (below m).testBit n = true ↔ n < m := by
  rw [below,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem from_mask {a lo hi : ℕ} (h : (a ||| below lo) &&& below hi = below hi)
    (hn : lo ≤ n) (hn' : n < hi) : a.testBit n = true := by
  have e : ((a ||| below lo) &&& below hi).testBit n = true :=
    (congrArg (fun z => Nat.testBit z n) h).trans (below_bit.mpr hn')
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true] at e
  exact e.1.resolve_right (fun l => Nat.not_lt_of_ge hn (below_bit.mp l))

def squared : ℕ := layer (below 1) (fun w => w^2) (List.range 256)
def pairs : ℕ := layer squared (fun j => j*(j+1)) (List.range 256)

theorem pairs_sound {r : ℕ} (h : pairs.testBit r = true) :
    ∃ y z : ℕ, 4*r+1 = y^2+z^2 := by
  obtain ⟨j,_,s,hs,rfl⟩ := layer_sound h
  obtain ⟨w,_,v,hv,rfl⟩ := layer_sound hs
  have vz : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (below_bit.mp hv))
  refine ⟨2*j+1,2*w,?_⟩
  rw [vz]
  ring

def labels := (List.range 181).filter fun t => decide (5 < t ∧ (4*t+3).Prime)
def shift (t : ℕ) := 2*t*(t+1)
def rows := compute pairs shift labels

def GoodShift (n t : ℕ) : Prop :=
  5 < t ∧ 2*t*(t+1) ≤ n ∧ (4*t+3).Prime ∧
  ∃ y z : ℕ, 4*(n-2*t*(t+1))+1 = y^2+z^2

theorem extract (h : Covers pairs shift labels n k) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ t ∈ S, GoodShift n t := by
  obtain ⟨S,sz,good⟩ := h
  refine ⟨S,sz,fun t ht => ?_⟩
  obtain ⟨mem,r,bit,e⟩ := good t ht
  obtain ⟨gt,prime⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
  unfold shift at e
  refine ⟨gt,by omega,prime,?_⟩
  rw [show n - 2*t*(t+1) = r by omega]
  exact pairs_sound bit

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem checked :
    ((rows.one ||| below 3331) &&& below 65536 = below 65536) ∧
    ((rows.four ||| below 17308) &&& below 65536 = below 65536) := by
  decide +kernel

theorem distinct : labels.Nodup := List.nodup_range.filter _

theorem one_shift (n : ℕ) (lo : 3331 ≤ n) (hi : n < 65536) :
    ∃ t, GoodShift n t := by
  have bit := from_mask checked.1 lo hi
  obtain ⟨S,sz,good⟩ := extract ((compute_sound distinct).1 bit)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨t,good t ht⟩

theorem four_shifts (n : ℕ) (lo : 17308 ≤ n) (hi : n < 65536) :
    ∃ S : Finset ℕ, S.card = 4 ∧ ∀ t ∈ S, GoodShift n t := by
  have bit := from_mask checked.2 lo hi
  exact extract ((compute_sound distinct).2.2.2 bit)

end DistinctShifts

theorem OMA.solution : OMA.R_oeis_a291123_R1_H4_R1_H2_R2_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨S,sz,good⟩ := DistinctShifts.four_shifts n (by omega) (by omega)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨gt,le,prime,rep⟩ := good t ht
  exact ⟨t,gt,le,prime,fun q hq h3 _ => Nat.eq_sq_add_sq_iff.mp rep q hq h3⟩
