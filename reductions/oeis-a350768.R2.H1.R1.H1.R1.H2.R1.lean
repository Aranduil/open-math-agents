import OMAReductions.R_oeis_a350768_R2_H1_R1_H1_R1
import Mathlib

-- Reduction oeis-a350768.R2.H1.R1.H1.R1.H2.R1 of step oeis-a350768.R2.H1.R1.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a350768_R2_H1_R1_H1_R1_H2_R1


/-!
# Multiplicity pairs and collisions

Source: https://oeis.org/A350768. Emission calculation adapted from
@amp2600's R2 file, which credits @mjkang-estrella.

The first clock resets every time the ordered pair (occupancy, width)
is new. For the second clock we only inspect such records, discarding
the seed product and products shared with an earlier record. Charge
the extra delay at a pair record just once, weighted by its holding time.
The deterministic sieve and moment comparison are unconditional.
Both asymptotic estimates below are open.
-/
open Finset Filter OMA.S_oeis_a350768
open scoped Classical
noncomputable section

private abbrev K (t : ℕ) := (terms t).count ((terms t).getD 0 0)
private abbrev W (t : ℕ) := ((terms t).toFinset.filter fun x => (terms t).count x = K t).card
private abbrev F (t : ℕ) := ∀ j < t, (K j,W j) ≠ (K t,W t)
private abbrev U (r : ℕ) := ((range (r+1)).filter F).sup id
private abbrev G (t : ℕ) := F t ∧ K t * W t ≠ 1 ∧ ∀ j < t, F j → K j * W j ≠ K t * W t
private abbrev V (r : ℕ) := ((range (r+1)).filter G).sup id
private abbrev A (r : ℕ) := ((range (r+1)).filter fun j => next (terms j) ∉ terms j).sup id

private lemma emission (t : ℕ) : next (terms t) = K t * W t := by
  let l := terms t
  let k := l.count (l.getD 0 0)
  let keep : ℕ → Bool := fun x => decide (l.count x = k)
  change (l.filter keep).length = k * (l.toFinset.filter fun x => l.count x = k).card
  rw [← List.sum_toFinset_count_eq_length]
  have hs : (l.filter keep).toFinset = l.toFinset.filter fun x => l.count x = k := by
    ext x
    simp [keep]
  rw [← hs, mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  rw [List.count_filter hx']
  exact of_decide_eq_true hx'


private lemma previous (i v : ℕ) (h : v ∈ terms i) (hv : v ≠ 1) :
    ∃ j < i, next (terms j) = v := by
  induction i with
  | zero => simp [terms,hv] at h
  | succ i ih =>
    rw [terms, List.mem_cons] at h
    rcases h with e|e
    · exact ⟨i, by omega, e.symm⟩
    obtain ⟨j,hj,he⟩ := ih e
    exact ⟨j,by omega,he⟩

private lemma clean (t : ℕ) (h : G t) : next (terms t) ∉ terms t := by
  rw [emission]
  intro bad
  have ex := previous t _ bad h.2.1
  let j := Nat.find ex
  have hj : j < t ∧ next (terms j) = K t * W t := Nat.find_spec ex
  rw [emission] at hj
  apply h.2.2 j hj.1 _ hj.2
  intro i hi e
  have he := Prod.mk.inj e
  exact Nat.find_min ex hi ⟨lt_trans hi hj.1, by rw [emission,he.1,he.2,hj.2]⟩

private lemma low (r : ℕ) : U r ≤ r := by
  refine Finset.sup_le_iff.mpr fun i hi => ?_
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

private lemma safe (r : ℕ) : V (U r) ≤ A r := by
  refine Finset.sup_le_iff.mpr fun i hi => ?_
  obtain ⟨hr,hg⟩ := mem_filter.mp hi
  exact Finset.le_sup (f := id) (mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hr).trans_le (Nat.succ_le_succ (low r))),clean i hg⟩)

private lemma convex (x y : ℕ) :
    16*(x+y)^5 ≤ 1296*x^5 + 81*y^5 := by
  have h : (0:ℤ) ≤ (2*(x:ℤ)-y)^2 *
      (320*x^3+300*x^2*y+180*x*y^2+65*y^3) := by positivity
  zify
  linarith only [h]

private lemma fiber (N : ℕ) :
    ∑ r ∈ range N, (U r - V (U r))^5 =
    ∑ j ∈ range N, ((range N).filter fun r => U r = j).card * (j - V j)^5 := by
  rw [← sum_fiberwise_of_maps_to (g := U) (t := range N)
    (fun r hr => mem_range.mpr ((low r).trans_lt (mem_range.mp hr)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

end

def H1 : Prop :=
  let K := fun t : ℕ => (terms t).count ((terms t).getD 0 0)
  let W := fun t : ℕ => ((terms t).toFinset.filter fun x => (terms t).count x = K t).card
  let F := fun t : ℕ => ∀ j < t, (K j, W j) ≠ (K t, W t)
  let U := fun r : ℕ => ((range (r+1)).filter F).sup id
  ∀ᶠ m : ℕ in atTop, 162 * (∑ r ∈ range (m^3), (r - U r)^5) ≤ m^11

def H2 : Prop :=
  let K := fun t : ℕ => (terms t).count ((terms t).getD 0 0)
  let W := fun t : ℕ => ((terms t).toFinset.filter fun x => (terms t).count x = K t).card
  let F := fun t : ℕ => ∀ j < t, (K j, W j) ≠ (K t, W t)
  let U := fun r : ℕ => ((range (r+1)).filter F).sup id
  let V := fun r : ℕ => ((range (r+1)).filter fun t => F t ∧ K t * W t ≠ 1 ∧
    ∀ j < t, F j → K j * W j ≠ K t * W t).sup id
  ∀ᶠ m : ℕ in atTop, 11 * (∑ j ∈ range (m^3),
    ((range (m^3)).filter fun r => U r = j).card * (j - V j)^5) ≤ m^11

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a350768_R2_H1_R1_H1_R1.H2 := by
  intro left right
  change ∀ᶠ m : ℕ in atTop, 162 * (∑ r ∈ range (m^3), (r - U r)^5) ≤ m^11 at left
  change ∀ᶠ m : ℕ in atTop, 11 * (∑ j ∈ range (m^3),
    ((range (m^3)).filter fun r => U r = j).card * (j - V j)^5) ≤ m^11 at right
  filter_upwards [left, right] with m hl hr
  rw [← fiber] at hr
  change (∑ r ∈ range (m^3), (r - A r)^5) ≤ m^11
  have step (r : ℕ) : 16 * (r - A r)^5 ≤
      1296 * (r - U r)^5 + 81 * (U r - V (U r))^5 := by
    apply le_trans _ (convex (r - U r) (U r - V (U r)))
    have := safe r
    have := low r
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h := sum_le_sum (s := range (m^3)) fun r _ => step r
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  omega

end OMA.R_oeis_a350768_R2_H1_R1_H1_R1_H2_R1
