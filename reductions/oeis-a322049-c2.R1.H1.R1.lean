import OMAReductions.R_oeis_a322049_c2_R1
import Mathlib

-- Reduction oeis-a322049-c2.R1.H1.R1 of step oeis-a322049-c2.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a322049_c2_R1_H1_R1


/-!
# Two extremal faces and a bounded strip collision test
Uses @Valdemar1703's Corner lemmas in #406273 and the corrected
statement of the record question of M. F. Hasler (OEIS A322049).
The two characteristic faces have different two-parent recursions.
The depth assertion concerns one step *before* the power of two.
The collision assertion uses only three selected older birth masks,
only in the two thin strips and only for a single recent parent.
Together they force the desired bound with delay and radius both zero.
-/
open OMA.S_oeis_a322049_c2
open OMA.R_oeis_a322049_c2_R1.Corner

/-- Right face. -/
def H1 : Prop :=
  ∀ (k : ℕ) (y : ℤ),
    (2 * (2 : ℤ)^k, y) ∈ gen (2^k) →
    y = (2 : ℤ)^k ∨ y = -(2 : ℤ)^k

/-- Northeast diagonal face. -/
def H2 : Prop :=
  ∀ (k : ℕ) (y : ℤ),
    (3 * (2 : ℤ)^k - y, y) ∈ gen (2^k) →
    y = (2 : ℤ)^k ∨ y = 2 * (2 : ℤ)^k

/-- A bound on the depth of the preceding front. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    let t := (2 : ℕ)^k
    ∀ x y : ℤ, (x, y) ∈ gen (t-1) \ gen (t-2) →
      2 * (t : ℤ) - 22 ≤ max |x| |y| ∨
      3 * (t : ℤ) - 9 ≤ |x| + |y|

/-- A collision within the last nine steps in the two narrow strips. -/
def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    let t := (2 : ℕ)^k
    ∀ x y : ℤ, 0 ≤ y → y ≤ x → x < 2 * (t : ℤ) → x+y < 3 * (t : ℤ) →
      (2 * (t : ℤ) - 24 ≤ x ∨ 3 * (t : ℤ) - 12 ≤ x+y) →
      ((nbrs (x, y)).filter fun p => p ∈ gen (t-1) \ gen (t-2)).card = 1 →
      ∃ d : ℕ, (d = 3 ∨ d = 5 ∨ d = 9) ∧
        ∃ p ∈ nbrs (x, y), p ∈ gen (t-d) \ gen (t-d-1)


lemma included {i j : ℕ} (h : i ≤ j) : gen i ⊆ gen j := by
  induction j, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t _ ih => exact Finset.Subset.trans ih (gen_mono t)

private lemma sole_recent {t : ℕ} {c : ℤ × ℤ} (ht : 2 ≤ t)
    (hc : c ∈ gen t \ gen (t-1)) :
    ((nbrs c).filter fun p => p ∈ gen (t-1) \ gen (t-2)).card = 1 ∧
    ∀ p ∈ nbrs c, p ∉ gen (t-2) := by
  obtain ⟨n,rfl⟩ : ∃ n, t = n+2 := ⟨t-2,by omega⟩
  change c ∈ gen (n+2) \ gen (n+1) at hc
  have one := one_nbr hc
  have all (p) (hp : p ∈ nbrs c) (inP : p ∈ gen (n+1)) :
      p ∈ gen (n+1) \ gen n := parent_new hc inP (reverse_step hp)
  constructor
  · refine Eq.trans (congrArg Finset.card ?_) one
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,(Finset.mem_sdiff.mp h.2).1⟩,fun h => ⟨h.1,all p h.1 h.2⟩⟩
  · intro p hp h
    exact (Finset.mem_sdiff.mp (all p hp (gen_mono n h))).2 h

private lemma octant (right : H1) (diag : H2) (depth : H3) (block : H4)
    (k : ℕ) (hk : 5 ≤ k) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x)
    (live : (x,y) ∈ gen (2^k) \ gen (2^k-1)) :
    x = 2 * (2:ℤ)^k ∧ y = (2:ℤ)^k := by
  let t : ℕ := 2^k
  have ht : 2 ≤ t := by
    have : 2^5 ≤ t := Nat.pow_le_pow_right (by decide) hk
    omega
  have e : (t:ℤ) = (2:ℤ)^k := by simp [t]
  have on := (Finset.mem_sdiff.mp live).1
  have xmax : x ≤ 2 * (2:ℤ)^k := by rw [← e]; exact x_bound on
  have summax : x+y ≤ 3 * (2:ℤ)^k := by rw [← e]; exact sum_bound on
  rcases xmax.eq_or_lt with m|m
  · rw [m] at on
    have := right k y on
    omega
  rcases summax.eq_or_lt with s|s
  · have ex : x = 3 * (2:ℤ)^k-y := by omega
    rw [ex] at on
    have := diag k y on
    omega
  obtain ⟨one,clear⟩ := sole_recent ht live
  obtain ⟨⟨u,v⟩,h⟩ := Finset.card_eq_one.mp one
  have near : (u,v) ∈ (nbrs (x,y)).filter fun p => p ∈ gen (t-1) \ gen (t-2) := by
    rw [h]; simp
  obtain ⟨step,old⟩ := Finset.mem_filter.mp near
  have bound := depth k hk u v old
  change 2*(t:ℤ)-22 ≤ max |u| |v| ∨ 3*(t:ℤ)-9 ≤ |u|+|v| at bound
  have strip : 2*(t:ℤ)-24 ≤ x ∨ 3*(t:ℤ)-12 ≤ x+y := by
    rw [mem_nbrs'] at step
    dsimp only at step
    have A : |u| ≤ x+|u-x| := by
      have tri := abs_add_le x (u-x)
      rw [show x+(u-x) = u by abel, abs_of_nonneg (hy.trans hx)] at tri
      exact tri
    have B : |v| ≤ y+|v-y| := by
      have tri := abs_add_le y (v-y)
      rw [show y+(v-y) = v by abel, abs_of_nonneg hy] at tri
      exact tri
    have C : |u-x| ≤ 2 ∧ |v-y| ≤ 2 ∧ |u-x| + |v-y| = 3 := by
      rcases step with h|h|h|h|h|h|h|h <;> rw [h.1,h.2] <;> decide
    omega
  obtain ⟨d,hd,p,hp,u⟩ := block k hk x y hy hx (by rw [e]; exact m)
    (by rw [e]; exact s) strip one
  exact False.elim (clear p hp (included (show t-d ≤ t-2 by omega) (Finset.mem_sdiff.mp u).1))

private lemma normalize (n : ℕ) (x y : ℤ) :
    (|x|,|y|) ∈ gen n ↔ (x,y) ∈ gen n := by
  rcases abs_choice x with h|h <;> rcases abs_choice y with g|g <;>
    rw [h,g] <;> simp only [gen_nx,gen_ny]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a322049_c2_R1.H1 := by
  intro right diag depth block
  refine ⟨0,0,5,?_⟩
  intro k hk x y live
  have q : (|x|,|y|) ∈ gen (2^k) \ gen (2^k-1) := by
    simpa only [Finset.mem_sdiff,normalize,Nat.add_zero] using live
  have a : (|x|=2*(2:ℤ)^k ∧ |y|=(2:ℤ)^k) ∨ (|y|=2*(2:ℤ)^k ∧ |x|=(2:ℤ)^k) := by
    rcases le_total |y| |x| with e|e
    · exact Or.inl (octant right diag depth block k hk _ _ (abs_nonneg _) e q)
    · apply Or.inr
      apply octant right diag depth block k hk _ _ (abs_nonneg _) e
      simp only [Finset.mem_sdiff,gen_sw]
      exact Finset.mem_sdiff.mp q
  rcases a with a|a <;> rcases abs_choice x with u|u <;> rcases abs_choice y with v|v
  · refine ⟨(2,1),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(2,-1),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(-2,1),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(-2,-1),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(1,2),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(1,-2),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(-1,2),by decide,?_⟩
    norm_num <;> omega
  · refine ⟨(-1,-2),by decide,?_⟩
    norm_num <;> omega

end OMA.R_oeis_a322049_c2_R1_H1_R1
