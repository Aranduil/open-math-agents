import OMAReductions.R_oeis_a344338_R1
import Mathlib

-- Credit: @kumagi
/-!
# A344338: a finite translation and prime-power criterion
Source: https://oeis.org/A344338 (J. E. Schoenfield).
The disjoint-block viewpoint also occurs in the sibling reduction R1.
Here we hold the exponent and relative positions fixed and vary the
common translation. Each shape leaves at most one candidate. Its size
is bounded in advance, and strictness is equivalent to a small local test.
-/
namespace OMA.R_oeis_a344338_R1_H2_R2
open Finset OMA.S_oeis_a344338

/-- A first crossing exists, lies in a bounded search window, and is strict
at every subsequent translate. -/
def H1 : Prop := ∀ n g u v : ℕ, 1 ≤ n → 0 < v → v < u → u ≤ g →
  let L (x : ℕ) := ∑ i ∈ range u, (x+i)^n
  let R (x : ℕ) := ∑ j ∈ range v, (x+g+j)^n
  ∃ a : ℕ, (a+g+v)*(u-v) ≤ (n*u+1)*(g+v) ∧
    IsLeast {x | R x ≤ L x} a ∧ ∀ x > a, R x < L x

/-- For each exponent and disjoint shape, distinguish the one surviving
candidate by a prime power. The bound depends only on the shape and n. -/
def H2 : Prop := ∀ n g u v : ℕ, 4 ≤ n → 0 < v → v < u → u ≤ g → 2 ≤ g+v-u →
  let L (x : ℕ) := ∑ i ∈ range u, (x+i)^n
  let R (x : ℕ) := ∑ j ∈ range v, (x+g+j)^n
  let B := (n*u+1)*(g+v)
  let m := 2*((Nat.log 2 B + 1)*(n+1)) + 2
  ∀ a : ℕ, 0 < a → (a+g+v)*(u-v) ≤ B → IsLeast {x | R x ≤ L x} a →
    L 0 < R 0 → a ∣ R 0 - L 0 →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ L a % (p ^ Nat.log p m) ≠ R a % (p ^ Nat.log p m)

theorem strict_shift {n g u v x y : ℕ} (hn : 1 ≤ n) (hv : 0 < v)
    (vu : v < u) (ug : u ≤ g) (xy : x < y)
    (h : (∑ j ∈ range v, (x+g+j)^n) ≤ ∑ i ∈ range u, (x+i)^n) :
    (∑ j ∈ range v, (y+g+j)^n) < ∑ i ∈ range u, (y+i)^n := by
  have hxy : (∑ i ∈ range u, (x+i)^n) * (∑ j ∈ range v, (y+g+j)^n) <
      (∑ i ∈ range u, (y+i)^n) * (∑ j ∈ range v, (x+g+j)^n) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro j hj
    apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    rw [← mul_pow, ← mul_pow]
    apply Nat.pow_lt_pow_left _ (by omega)
    simp only [mem_range] at hi hj
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt (show i < g+j by omega)
    have q := Nat.mul_lt_mul_of_pos_right xy (show 0 < d+1 by omega)
    rw [add_assoc x g j, add_assoc y g j, hd]
    nlinarith
  have b := Nat.mul_le_mul_right (∑ j ∈ range v, (y+g+j)^n) h
  rw [mul_comm (∑ i ∈ range u, (y+i)^n)] at hxy
  exact lt_of_mul_lt_mul_left' (lt_of_le_of_lt b hxy)

theorem tangent (x d k : ℕ) :
    (x+d)^(k+1) ≤ x^(k+1) + (k+1)*d*(x+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (x+d) ih
    have h' := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (Nat.le_add_right x d) (k+1))
    rw [pow_succ (x+d) (k+1)]
    simp only [pow_succ] at h h' ⊢
    nlinarith

theorem cutoff {n g u v x : ℕ} (hn : 1 ≤ n)
    (vu : v < u) (h : (∑ i ∈ range u, (x+i)^n) < ∑ j ∈ range v, (x+g+j)^n) :
    (x+g+v)*(u-v) < n*u*(g+v) := by
  let d := g+v
  have up : (∑ j ∈ range v, (x+g+j)^n) ≤ v * (x+d)^n := by
    simpa using (Finset.sum_le_sum (s := range v)
      (f := fun j => (x+g+j)^n) (g := fun _ => (x+d)^n)
      (fun j hj => Nat.pow_le_pow_left (by unfold d; have := mem_range.mp hj; omega) n))
  have dn : u * x^n ≤ ∑ i ∈ range u, (x+i)^n := by
    simpa using (Finset.sum_le_sum (s := range u)
      (f := fun _ => x^n) (g := fun i => (x+i)^n)
      (fun i _ => Nat.pow_le_pow_left (Nat.le_add_right x i) n))
  have e := lt_of_le_of_lt dn (lt_of_lt_of_le h up)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have t := Nat.mul_le_mul_left u (tangent x d k)
  change (x+g+v)*(u-v) < (k+1)*u*(g+v)
  suffices (x+g+v)*(u-v) * (x+d)^k < (k+1)*u*(g+v) * (x+d)^k from lt_of_mul_lt_mul_right' this
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
  have h' := Nat.mul_le_mul_left (x+g+v) vu.le
  have h'' := Nat.mul_le_mul_right ((x+d)^k) h'
  change _ < (k+1)*u*d * (x+d)^k
  suffices (x+g+v)*u*(x+d)^k < (k+1)*u*d*(x+d)^k + (x+g+v)*v*(x+d)^k by omega
  rw [show x+g+v = x+d by unfold d; omega]
  simp only [pow_succ] at t e ⊢
  nlinarith only [t,e]

theorem H1_holds : H1 := by
  intro n g u v hn hv vu ug L R
  let z := n*u*(g+v)
  have hex : ∃ x, R x ≤ L x := by
    refine ⟨z, le_of_not_gt fun h => ?_⟩
    have b := cutoff hn vu h
    have l := Nat.mul_le_mul_left (z+g+v) (show 1 ≤ u-v by omega)
    change _ < z at b
    omega
  let a := Nat.find hex
  have ha : R a ≤ L a := Nat.find_spec hex
  have small : ∀ x, R x ≤ L x → a ≤ x := fun _ h => Nat.find_min' hex h
  refine ⟨a, ?_, ⟨ha, fun x hx => small x hx⟩, fun x ax => strict_shift hn hv vu ug ax ha⟩
  have one : u-v ≤ g+v := by omega
  have lo : (u-v)*(g+v) ≤ n*u*(g+v) := by
    gcongr
    exact le_trans (Nat.sub_le u v) (by simpa using Nat.mul_le_mul_right u hn)
  cases e : a with
  | zero => simpa [mul_comm (g+v), add_mul] using lo.trans (Nat.le_add_right _ (g+v))
  | succ x =>
    have xx : L x < R x := lt_of_not_ge fun h => by have := small x h; omega
    have b := cutoff hn vu xx
    rw [show x.succ+g+v = x+g+v+1 by omega, add_mul _ 1, one_mul, add_mul (n*u) 1, one_mul]
    exact Nat.add_le_add b.le one

theorem binary_bound (k : ℕ) : 2 ^ k ≤ Nat.lcmUpto (2*k+2) := by
  have e (i : ℕ) : 2*i+2+1 ≤ 2^(i+2) := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [show i.succ+2=i+2+1 by omega, pow_succ]
      omega
  have h := Chebyshev.two_pow_le_mul_lcmUpto (2*k+2)
  rw [show 2*k+2=k+2+k by omega, pow_add] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2^(k+2) by positivity)
  apply le_trans h
  rw [show k+2+k=2*k+2 by omega]
  exact Nat.mul_le_mul_right _ (e k)

theorem detect {k a b : ℕ} (h : b < a) (ha : a < 2 ^ k) :
    let m := 2*k+2
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ a % (p ^ Nat.log p m) ≠ b % (p ^ Nat.log p m) := by
  intro m
  by_contra! bad
  have pos : 0 < a-b := by omega
  have dv : Nat.lcmUpto m ∣ a-b := by
    rw [← Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero _) pos.ne']
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_lcmUpto m hp]
      by_cases e : p ≤ m
      · exact (hp.pow_dvd_iff_le_factorization pos.ne').mp
          ((Nat.modEq_iff_dvd' h.le).mp (bad p hp e).symm)
      · rw [Nat.log_of_lt (by omega : m < p)]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (not_lt_of_ge ((binary_bound k).trans (Nat.le_of_dvd pos dv))) (by omega)

theorem shift_mod (n a z u : ℕ) :
    (∑ i ∈ range u, (a+z+i)^n) ≡ (∑ i ∈ range u, (z+i)^n) [MOD a] := by
  induction u with
  | zero => simp [Nat.ModEq]
  | succ u ih =>
    rw [sum_range_succ, sum_range_succ, add_assoc a z u]
    exact ih.add ((show a + (z+u) ≡ z+u [MOD a] by
      simp [Nat.ModEq, Nat.add_mod]).pow n)

theorem disjoint_impossible (h₁ : H1) (h₂ : H2)
    {n g u v a : ℕ} (hn : 4 ≤ n) (hv : 0 < v) (vu : v < u)
    (ug : u ≤ g) (len : 2 ≤ g+v-u) (ha : 0 < a)
    (eq : (∑ i ∈ range u, (a+i)^n) = ∑ j ∈ range v, (a+g+j)^n) : False := by
  let L (x : ℕ) := ∑ i ∈ range u, (x+i)^n
  let R (x : ℕ) := ∑ j ∈ range v, (x+g+j)^n
  change L a = R a at eq
  obtain ⟨b,bd,least,later⟩ := h₁ n g u v (by omega) hv vu ug
  have ba : b ≤ a := least.2 (show R a ≤ L a from eq.ge)
  have same : b = a := ba.eq_or_lt.resolve_right fun lt => (later a lt).ne eq.symm
  subst b
  have first : L 0 < R 0 := lt_of_not_ge fun h => ha.not_ge (least.2 h)
  have modL : L a ≡ L 0 [MOD a] := by
    simpa only [L, add_zero] using shift_mod n a 0 u
  have modR : R a ≡ R 0 [MOD a] := by
    simpa only [R, zero_add] using shift_mod n a g v
  have dv : a ∣ R 0 - L 0 := by
    rw [eq] at modL
    exact (Nat.modEq_iff_dvd' first.le).mp (modL.symm.trans modR)
  obtain ⟨p,_,_,ne⟩ := h₂ n g u v hn hv vu ug len a ha bd least first dv
  exact ne (congrArg (fun z => z % _) eq)

theorem split_block (n a u v : ℕ) :
    (∑ i ∈ range (u+v), (a+i)^n) =
      (∑ i ∈ range u, (a+i)^n) + ∑ j ∈ range v, (a+u+j)^n := by
  simp only [Finset.sum_range_add, Nat.add_assoc]

theorem ordered (h₁ : H1) (h₂ : H2) {n a l b r : ℕ}
    (hn : 4 ≤ n) (ha : 0 < a) (hl : 2 ≤ l) (hr : 2 ≤ r) (ab : a ≤ b)
    (ne : l ≠ r)
    (eq : (∑ i ∈ range l, (a+i)^n) = ∑ j ∈ range r, (b+j)^n) : False := by
  have rl : r < l := by
    by_contra! le
    have h := Finset.sum_le_sum (s := range l) (fun i _ =>
      Nat.pow_le_pow_left (Nat.add_le_add_right ab i) n)
    have e := split_block n b l (r-l)
    rw [Nat.add_sub_of_le le] at e
    have p : 0 < ∑ j ∈ range (r-l), (b+l+j)^n :=
      Finset.sum_pos (fun i _ => pow_pos (by omega) n) (nonempty_range_iff.mpr (by omega))
    omega
  let g := b-a
  have bg : b = a+g := by unfold g; omega
  rw [bg] at eq
  by_cases sep : l ≤ g
  · exact disjoint_impossible h₁ h₂ hn (by omega : 0 < r) rl sep (by omega) ha eq
  have endlt : l < g+r := by
    by_contra! le
    have h := split_block n a g r
    have p : 0 < ∑ i ∈ range g, (a+i)^n := by
      by_cases gz : g = 0
      · rw [gz, add_zero] at eq
        have e := split_block n a r (l-r)
        rw [Nat.add_sub_of_le rl.le] at e
        have t : 0 < ∑ i ∈ range (l-r), (a+r+i)^n :=
          Finset.sum_pos (fun i _ => pow_pos (by omega) n) (nonempty_range_iff.mpr (by omega))
        omega
      exact Finset.sum_pos (fun i _ => pow_pos (by omega) n) (nonempty_range_iff.mpr gz)
    have t : (∑ i ∈ range (g+r), (a+i)^n) ≤ ∑ i ∈ range l, (a+i)^n :=
      Finset.sum_le_sum_of_subset (Finset.range_mono le)
    omega
  have e := split_block n a l (g+r-l)
  rw [Nat.add_sub_of_le endlt.le, split_block n a g r] at e
  apply disjoint_impossible h₁ h₂ hn (by omega : 0 < g+r-l) (show g+r-l < g by omega)
    (show g ≤ l by omega) (by omega) ha
  omega

/-- No added arithmetic conjecture: a missing distinguishing residue forces
an actual collision, including the case where the short disjoint block
has just one term. In that case we reinsert the common middle. -/
theorem converse (h : OMA.R_oeis_a344338_R1.H2) : H2 := by
  intro n g u v hn hv vu ug len L R B m a ha bd least _ _
  have strict : R a < L a := by
    refine lt_of_le_of_ne least.1 ?_
    intro eq
    have e := split_block n a u (g+v-u)
    rw [Nat.add_sub_of_le (show u ≤ g+v by omega), split_block n a g v] at e
    have equal : (∑ i ∈ range g, (a+i)^n) = ∑ j ∈ range (g+v-u), (a+u+j)^n := by
      unfold R L at eq
      omega
    exact h n _ a g (a+u) (g+v-u) hn
      ⟨ha, by omega, rfl⟩ ⟨by omega, len, equal⟩ (by omega)
  have lim : a+g+v ≤ B :=
    (show a+g+v ≤ (a+g+v)*(u-v) by
      simpa using Nat.mul_le_mul_left (a+g+v) (show 1 ≤ u-v by omega)).trans bd
  have lt : L a < 2 ^ ((Nat.log 2 B + 1)*(n+1)) := by
    calc
      L a ≤ u * B^n := by
        simpa [L] using Finset.sum_le_sum (s := range u)
          (f := fun i => (a+i)^n) (g := fun _ => B^n)
          (fun i hi => Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) n)
      _ ≤ B^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      _ < _ := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B) (by omega)
  exact detect strict lt

theorem main : H1 → H2 → OMA.R_oeis_a344338_R1.H2 := by
  rintro h₁ h₂ n N a l b r hn ⟨ha,hl,eq⟩ ⟨hb,hr,eq'⟩ ne
  rcases le_total a b with ab | ba
  · exact ordered h₁ h₂ hn ha hl hr ab ne (eq.symm.trans eq')
  · exact ordered h₁ h₂ hn hb hr hl ba ne.symm (eq'.symm.trans eq)

end OMA.R_oeis_a344338_R1_H2_R2
