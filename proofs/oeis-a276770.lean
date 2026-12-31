import OMAStatements.S_oeis_a276770

-- Credit: @TheWaler
-- OEIS A276770, https://oeis.org/A276770
/-!
# Mean stopping time of the largest proper divisor map

The definitions are from the statement of OEIS A276770, credited to Sudharsan Rajendiran.
This file proves a stronger statement than the negation of the proposed equivalent.
The sum of the stopping times from 5 to n is o(n log n). See Runs.mean_order.

Proof guide
* Assume the sum is at least c n log n infinitely often, with c positive.
  Weight the histories of all runs by time spent at each step. The contraction
  potential b log(b/4) bounds the mean cost of one choice of least prime.
* For each prime, maintain the set of residues still possible. An exponential
  tilt gives the exact one-step law on a stationary limit of these histories
  (stationary_of_long). Only bounded observables and finite sums are needed.
* The rank of a surviving residue is uniform at a prime hit. Together with
  elementary prime estimates this forces large deviations on dyadic blocks
  (StationaryFair.no_concentration).
* For a fixed past, count exceptional offsets using high moments of periodic
  functions (probe_estimate). A smoothing sum handles products with a singleton.
* Control the number of words inducing the same offset by assigning geometric
  weights to their letter counts (code_bound). The least-factor rule orders
  all remaining small choices once their counts are known.
* Atypical words have low probability at a fixed scale (scale_estimate).
  For the other words, adjacent scales put most weight on disjoint sets of
  letters. A deterministic interval packing argument (nested_pack) gives
  a geometric loss over scales. This contradicts the required deviations.

The OEIS conjecture is by Yuriy Sibirmovsky. Source lines for two adapted
helper arguments from the LTS Wiki are retained at their points of use.
-/

section
open OMA.S_oeis_a276770
namespace Runs

/-- The offset 4 gives the best uniform contraction. -/
theorem contract {b : ℕ} (hb : 5 ≤ b) (hc : ¬ b.Prime) :
    5 ≤ step b ∧ step b < b ∧ 2 * (step b - 4) ≤ b - 4 := by
  let p := b.minFac
  let q := b / p
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : b ≠ 1)).two_le
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have he : p * q = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have hq : 3 ≤ q := by
    by_contra! h
    have h1 : p = 2 := by omega
    have h2 : q = 2 := by omega
    rw [h1,h2] at he
    omega
  have h : 2 * (q+p) ≤ b + 4 := by nlinarith
  change 5 ≤ q + p ∧ q + p < b ∧ 2 * (q + p - 4) ≤ b - 4
  omega

theorem terminates (b : ℕ) (hb : 5 ≤ b) :
    ∃ i, Nat.Prime (step^[i] b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b.Prime
    · exact ⟨0,h⟩
    obtain ⟨h₁,h₂,_⟩ := contract hb h
    obtain ⟨i,hi⟩ := ih _ h₂ h₁
    exact ⟨i+1, by rwa [Function.iterate_succ_apply]⟩

theorem stops {b : ℕ} (hb : 5 ≤ b) : Stop (step^[a b] b) := by
  have H : {i : ℕ | Stop (step^[i] b)}.Nonempty := by
    obtain ⟨i,hi⟩ := terminates b hb
    exact ⟨i,Or.inr hi⟩
  exact Nat.sInf_mem H

theorem at_prime {b : ℕ} (hp : b.Prime) : a b = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (s := {i : ℕ | Stop (step^[i] b)}) (Or.inr hp)

theorem run_step {b : ℕ} (hb : 5 ≤ b) (hc : ¬ b.Prime) :
    a b = a (step b) + 1 := by
  apply le_antisymm
  · apply Nat.sInf_le (s := {i : ℕ | Stop (step^[i] b)})
    change Stop (step^[a (step b) + 1] b)
    rw [Function.iterate_succ_apply]
    exact stops (contract hb hc).1
  · have H := stops hb
    cases h : a b with
    | zero =>
      rw [h, Function.iterate_zero_apply] at H
      exact False.elim (H.elim (by omega) hc)
    | succ j =>
      rw [h, Function.iterate_succ_apply] at H
      exact Nat.succ_le_succ (Nat.sInf_le (s := {i : ℕ | Stop (step^[i] (step b))}) H)

end Runs
end

/- Products -/
section
open OMA.S_oeis_a276770
namespace Runs

/-- Sharp for a square with equal factors. -/
theorem log_pair {p q : ℝ} (hp : 2 ≤ p) (hq : p ≤ q) :
    (p+q) * Real.log ((p+q)/4) ≤ q * Real.log (p*q/4) := by
  let F := fun x : ℝ => x * Real.log (p*x/4) - (p+x) * Real.log ((p+x)/4)
  have hp' : 0 < p := by linarith
  have d : ∀ x ∈ Set.Ici p,
      HasDerivAt F (Real.log (p*x/4) - Real.log ((p+x)/4)) x := by
    intro x hx
    have hx' : 0 < x := hp'.trans_le hx
    have a := hasDerivAt_id' x
    have b := a.const_add p
    have c := ((a.const_mul p).div_const 4).log (by positivity)
    have e := (b.div_const 4).log (by positivity)
    convert (a.mul c).sub (b.mul e) using 1
    all_goals try rfl
    field_simp
    ring
  have mono : MonotoneOn F (Set.Ici p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici p)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : p ≤ x := interior_subset hx
      rw [(d x h).deriv]
      apply sub_nonneg.mpr
      apply Real.log_le_log (by linarith)
      nlinarith
  have fp : F p = 0 := by
    dsimp [F]
    rw [show p*p/4 = ((p+p)/4)^2 by ring, Real.log_pow]
    norm_num
    ring
  have e := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq) hq
  rw [fp] at e
  exact sub_nonneg.mp e

theorem log_step {b : ℕ} (hb : 5 ≤ b) (hc : ¬ b.Prime) :
    (b.minFac : ℝ) * ((step b : ℝ) * Real.log ((step b : ℝ)/4)) ≤
      (b : ℝ) * Real.log ((b : ℝ)/4) := by
  have hp := (Nat.minFac_prime (by omega : b ≠ 1)).two_le
  have hq := Nat.minFac_le_div (by omega : 0 < b) hc
  have h := log_pair (p := (b.minFac : ℝ)) (q := (↑(b / b.minFac) : ℝ))
    (by exact_mod_cast hp) (by exact_mod_cast hq)
  have he : (b.minFac : ℝ) * ↑(b / b.minFac) = b := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have e := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ ↑b.minFac)
  rw [← mul_assoc (↑b.minFac : ℝ) (↑(b / b.minFac) : ℝ), he] at e
  unfold step
  rw [Nat.cast_add, add_comm]
  exact e

end Runs
end

/- Dirichlet -/
section
open OMA.S_oeis_a276770
open Finset

namespace Runs
noncomputable section

theorem step_inj {b c : ℕ} (hp : b.minFac = c.minFac) (hs : step b = step c) : b = c := by
  unfold step at hs
  rw [hp] at hs
  have hd := Nat.add_right_cancel hs
  calc
    b = b.minFac * (b / b.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd b)).symm
    _ = c.minFac * (c / c.minFac) := by rw [hp, hd]
    _ = c := Nat.mul_div_cancel' (Nat.minFac_dvd c)

theorem size_pos {b : ℕ} (hb : 5 ≤ b) : 0 < (b : ℝ) * Real.log ((b:ℝ)/4) := by
  have h : (5:ℝ) ≤ b := by exact_mod_cast hb
  exact mul_pos (by linarith) (Real.log_pos (by linarith))

def weight (s t : ℝ) (b : ℕ) : ℝ :=
  Real.exp (t * (a b : ℝ)) * ((b:ℝ) * Real.log ((b:ℝ)/4)) ^ (-s)

theorem weight_nn (s t : ℝ) {b : ℕ} (hb : 5 ≤ b) : 0 ≤ weight s t b :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (size_pos hb).le _)

theorem weight_step {s : ℝ} (hs : 1 < s) (t : ℝ) {b : ℕ} (hb : 5 ≤ b) (hc : ¬ b.Prime) :
    weight s t b ≤ Real.exp t * (b.minFac : ℝ) ^ (-s) * weight s t (step b) := by
  have h₁ := size_pos (contract hb hc).1
  have hp : (0:ℝ) < b.minFac := by exact_mod_cast Nat.minFac_pos b
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hp h₁) (log_step hb hc)
    (by linarith : -s ≤ 0)
  rw [Real.mul_rpow hp.le h₁.le] at h
  unfold weight
  rw [run_step hb hc, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  exact le_of_eq (by ring)

theorem prime_mass {s : ℝ} (hs : 1 < s) (t : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ S : Finset ℕ, (∀ b ∈ S, 5 ≤ b ∧ b.Prime) →
        ∑ b ∈ S, weight s t b ≤ B := by
  have h₁ : Summable (fun b : ℕ => (b:ℝ)^(-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h₂ := h₁.mul_right (Real.log (5/4) ^ (-s))
  refine ⟨max 1 (∑' b : ℕ, (b:ℝ)^(-s) * Real.log (5/4) ^ (-s)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro S hS
  apply le_trans _ (le_max_right _ _)
  have hl : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  refine le_trans ?_ (h₂.sum_le_tsum S (fun i _ => by positivity))
  apply sum_le_sum
  intro b hb
  obtain ⟨hb',hp⟩ := hS b hb
  have hb₅ : (5:ℝ) ≤ b := by exact_mod_cast hb'
  have h : (0:ℝ) < b := by linarith
  unfold weight
  rw [at_prime hp, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul,
    ← Real.mul_rpow h.le hl.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos h hl)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) h.le)
    (by linarith)

end
end Runs
end

/- Average -/
section
open OMA.S_oeis_a276770 Finset Filter
open scoped Topology
namespace Runs

theorem exp_mean {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    Real.exp ((∑ b ∈ S, f b) / (S.card:ℝ)) ≤
      (∑ b ∈ S, Real.exp (f b)) / (S.card:ℝ) := by
  have hd : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have h := convexOn_exp.map_sum_le (t := S) (w := fun _ => (S.card:ℝ)⁻¹)
    (p := f) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  simpa only [div_eq_inv_mul] using h

end Runs
end

/- Limits -/
section
open OMA.S_oeis_a276770 Finset Filter Asymptotics
open scoped Topology
namespace Runs

theorem remainder (s B : ℝ) :
    Tendsto (fun n : ℕ => (s * Real.log (Real.log n) + Real.log (2*B)) / Real.log n)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have h' := (h.const_mul s).add (hl.const_div_atTop (Real.log (2*B)))
  simpa only [Function.comp_def, id, mul_zero, zero_add, add_div, mul_div_assoc] using h'

end Runs
end

/- Residues -/
section
open OMA.S_oeis_a276770 Finset Filter

namespace Runs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f335020fcc0acd0be2275c8300d868e0e239199/proofs/Erdos145.erdos_145.variants.le_two.lean#L234-L263 (via LTS Wiki)
-- Adapted to use the union of the tail set with an initial segment.
theorem tail_bound {s ε : ℝ} (hs : 1 < s) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, N ≤ p) →
      (∑ p ∈ P, (p:ℝ)^(-s)) ≤ ε := by
  have ha : Summable (fun p : ℕ => (p:ℝ)^(-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h := ha.hasSum.tendsto_sum_nat.eventually_const_lt
    (sub_lt_self (∑' p : ℕ, (p:ℝ)^(-s)) he)
  filter_upwards [h] with N hN
  intro P hP
  have hd : Disjoint (range N) P := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_range.mp hp).not_ge (hP p hp')
  have hm := ha.sum_le_tsum (range N ∪ P) (fun i _ => by positivity)
  rw [sum_union hd] at hm
  linarith

end Runs
end

/- Past -/
section
open OMA.S_oeis_a276770 Finset
namespace Runs

/-- Read histories from right to left. The current value follows the history. -/
inductive Ready : List ℕ → ℕ → Prop
  | init {b : ℕ} : 5 ≤ b → Ready [] b
  | advance {w : List ℕ} {b : ℕ} : Ready w b → ¬ b.Prime → Ready (b.minFac::w) (step b)

def Good (w : List ℕ) := ∃ b, Ready w b

theorem Ready.lower {w : List ℕ} {b : ℕ} (he : Ready w b) : 5 ≤ b := by
  induction he with
  | init h => exact h
  | advance _ hc ih => exact (contract ih hc).1

theorem Ready.undo {w : List ℕ} {p b : ℕ} (he : Ready (p::w) b) :
    ∃ x, Ready w x ∧ ¬ x.Prime ∧ x.minFac = p ∧ step x = b := by
  cases he with
  | advance h hc => exact ⟨_,h,hc,rfl,rfl⟩

/-- Residues are those of the *negative* of the current value. Thus an
    inverse branch is an affine map with nonnegative coefficients. -/
def negRep (q b : ℕ) := ((q-1)*b)%q
def back (p q y : ℕ) := (p*y+p*p)%q

theorem negRep_zero {q : ℕ} (hq : q.Prime) (b : ℕ) :
    negRep q b = 0 ↔ q ∣ b := by
  have h : (q-1)*b+b = q*b := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q from hq.pos)]
  have e : (q-1)*b + b ≡ 0 [MOD q] := by rw [h]; exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right q b)
  change (q-1)*b ≡ 0 [MOD q] ↔ _
  constructor
  · intro he
    have e' : 0+b ≡ 0 [MOD q] := (he.symm.add_right b).trans e
    rw [zero_add] at e'
    exact Nat.dvd_iff_mod_eq_zero.mpr e'
  · intro he
    have hb : b ≡ 0 [MOD q] := Nat.dvd_iff_mod_eq_zero.mp he
    exact Nat.ModEq.add_right_cancel hb (by simpa only [zero_add] using e)

theorem back_step {q : ℕ} (hq : q.Prime) (b : ℕ) :
    back b.minFac q (negRep q (step b)) = negRep q b := by
  let p := b.minFac
  have hp : p * (b / p) = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have aux (v : ℕ) : (q-1)*v+v = q*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q from hq.pos)]
  have hm : (q-1)*step b + step b ≡ 0 [MOD q] := by
    rw [aux]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right q _)
  have hv : p * step b = b + p*p := by
    change p * (b/p+p) = _
    rw [mul_add, hp]
  have e : negRep q (step b) ≡ (q-1)*step b [MOD q] := Nat.mod_mod _ _
  change p * negRep q (step b) + p * p ≡ (q-1)*b [MOD q]
  apply Nat.ModEq.add_right_cancel' b
  have h₁ : p * negRep q (step b) + p * p + b ≡ 0 [MOD q] := by
    rw [add_assoc, add_comm (p*p) b, ← hv, ← mul_add]
    simpa only [mul_zero] using (((e.add_right _).trans hm).mul_left p)
  have h₂ : (q-1)*b+b ≡ 0 [MOD q] := by
    rw [aux]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right q _)
  exact h₁.trans h₂.symm

theorem back_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    Set.InjOn (back p q) ↑(range q) := by
  intro x hx y hy he
  have h' : p*x+p*p ≡ p*y+p*p [MOD q] := he
  exact (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes hq hp).mpr h.symm)
    (Nat.ModEq.add_right_cancel' _ h')).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)

theorem back_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q)
    {S : Finset ℕ} (hS : S ⊆ range q) :
    ((range q).filter (fun y => back p q y ∈ S)).card = S.card := by
  let f := back p q
  let A := (range q).filter (fun y => f y ∈ S)
  have hi := back_inj hp hq h
  have full : (range q).image f = range q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hq.pos)
    · exact le_of_eq (card_image_of_injOn hi).symm
  have he : A.image f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      have hx' : x ∈ (range q).image f := by rw [full]; exact hS hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hx⟩)
  have hi' : Set.InjOn f ↑A := hi.mono (fun _ hx => (mem_filter.mp hx).1)
  exact (card_image_of_injOn hi').symm.trans (congrArg Finset.card he)

def possible (q : ℕ) : List ℕ → Finset ℕ
  | [] => range q
  | p::w => if p=q then range q else (range q).filter (fun y =>
      back p q y ∈ if q < p then (possible q w).erase 0 else possible q w)

theorem possible_sub (q : ℕ) (w : List ℕ) : possible q w ⊆ range q := by
  cases w with
  | nil => exact Subset.rfl
  | cons p w =>
    rw [possible]
    split
    · exact Subset.rfl
    · exact filter_subset _ _

def countR (q : ℕ) (w : List ℕ) := (possible q w).card

theorem countR_cons {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (w : List ℕ) :
    countR q (p::w) =
      if p = q then q else countR q w - (if q < p ∧ 0 ∈ possible q w then 1 else 0) := by
  unfold countR
  rw [possible]
  by_cases h : p=q
  · simp [h]
  rw [if_neg h, if_neg h, back_card hp hq h]
  · by_cases a : q < p
    · by_cases b : 0 ∈ possible q w
      · simp [a,b,card_erase_of_mem b]
      · simp [a,b]
    · simp [a]
  · split
    · exact (erase_subset _ _).trans (possible_sub q w)
    · exact possible_sub q w

theorem Ready.rep {b q : ℕ} {w : List ℕ} (he : Ready w b) (hq : q.Prime) :
    negRep q b ∈ possible q w := by
  induction he with
  | init h => exact mem_range.mpr (Nat.mod_lt _ hq.pos)
  | @advance w b h _ ih =>
    rw [possible]
    split
    · exact mem_range.mpr (Nat.mod_lt _ hq.pos)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq.pos),?_⟩
    rw [back_step hq]
    split
    · rename_i hl
      exact mem_erase.mpr ⟨fun hz => hl.not_ge (Nat.minFac_le_of_dvd hq.two_le
        ((negRep_zero hq b).mp hz)),ih⟩
    · exact ih

theorem Good.cons {p : ℕ} {w : List ℕ} (he : Good (p::w)) :
    p.Prime ∧ Good w ∧ 0 ∈ possible p w := by
  obtain ⟨_,h⟩ := he
  obtain ⟨b,hb,_,rfl,_⟩ := h.undo
  have hl := hb.lower
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  exact ⟨hp,⟨b,hb⟩,(negRep_zero hp b).mpr (Nat.minFac_dvd b) ▸ hb.rep hp⟩

theorem Good.widths {w : List ℕ} (hw : Good w) {q : ℕ} (hq : q.Prime) :
    0 < countR q w ∧ countR q w ≤ q := by
  obtain ⟨_,hb⟩ := hw
  exact ⟨card_pos.mpr ⟨_,hb.rep hq⟩, (card_le_card (possible_sub q w)).trans (card_range q).le⟩

end Runs
end

/- Hazard -/
section
open Finset
namespace Runs
noncomputable section

def hazard (w : List ℕ) (q : ℕ) : ℝ :=
  if q.Prime ∧ 0 ∈ possible q w then (countR q w : ℝ)⁻¹ else 0

def reach (w : List ℕ) (x : ℕ) : ℝ := ∏ q ∈ range x, (1 - hazard w q)

def branch (w : List ℕ) (p : ℕ) : ℝ := reach w p * hazard w p

def slot (w : List ℕ) (q : ℕ) : ℝ := if q.Prime then (countR q w : ℝ) else 1

def cap (K : ℕ) (w : List ℕ) : ℝ := ∏ q ∈ range K, slot w q

theorem hazard_bd (w : List ℕ) (q : ℕ) :
    0 ≤ hazard w q ∧ hazard w q ≤ 1 := by
  unfold hazard
  split
  · rename_i h
    have h₁ : 1 ≤ countR q w := card_pos.mpr ⟨_,h.2⟩
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast h₁)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem hazard_hit {p : ℕ} {w : List ℕ} (ha : Good (p::w)) :
    hazard w p * (countR p w : ℝ) = 1 := by
  obtain ⟨hp,hw,h₀⟩ := ha.cons
  have h := (hw.widths hp).1
  rw [hazard, if_pos ⟨hp,h₀⟩, inv_mul_cancel₀ (by positivity)]

theorem reach_bd (w : List ℕ) (x : ℕ) : 0 ≤ reach w x ∧ reach w x ≤ 1 := by
  have h : ∀ q ∈ range x, 0 ≤ 1 - hazard w q :=
    fun q _ => sub_nonneg.mpr (hazard_bd w q).2
  exact ⟨prod_nonneg h, prod_le_one h (fun q _ => sub_le_self _ (hazard_bd w q).1)⟩

theorem reach_succ (w : List ℕ) (x : ℕ) :
    reach w (x+1) = reach w x - branch w x := by
  unfold branch reach
  rw [prod_range_succ, mul_sub, mul_one]

theorem branches (w : List ℕ) (x : ℕ) : ∑ p ∈ range x, branch w p = 1 - reach w x := by
  induction x with
  | zero => simp [reach]
  | succ x ih => rw [sum_range_succ, ih, reach_succ]; ring

theorem branch_bd (w : List ℕ) (p : ℕ) : 0 ≤ branch w p ∧ branch w p ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := reach_bd w p
  obtain ⟨g₁,g₂⟩ := hazard_bd w p
  exact ⟨mul_nonneg h₁ g₁, mul_le_one₀ h₂ g₁ g₂⟩

theorem slot_one {w : List ℕ} (hw : Good w) (q : ℕ) : 1 ≤ slot w q := by
  unfold slot
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ countR q w from (hw.widths h).1)
  · exact le_rfl

theorem cap_one (K : ℕ) {w : List ℕ} (hw : Good w) : 1 ≤ cap K w :=
  one_le_prod (fun q _ => slot_one hw q)

theorem count_miss {p q : ℕ} {w : List ℕ} (ha : Good (p::w)) (hq : q.Prime)
    (hl : q < p) :
    (countR q (p::w) : ℝ) = (1 - hazard w q) * countR q w := by
  obtain ⟨hp,hw,_⟩ := ha.cons
  have hd : 1 ≤ countR q w := (hw.widths hq).1
  rw [countR_cons hp hq, if_neg hl.ne', hazard]
  by_cases h₀ : 0 ∈ possible q w
  · have h : (countR q w : ℝ) ≠ 0 := by exact_mod_cast (by omega : countR q w ≠ 0)
    rw [if_pos ⟨hl,h₀⟩, if_pos ⟨hq,h₀⟩, Nat.cast_sub hd, Nat.cast_one,
      sub_mul, one_mul, inv_mul_cancel₀ h]
  · simp [h₀]

theorem slot_miss {p q : ℕ} {w : List ℕ} (ha : Good (p::w)) (hl : q < p) :
    slot (p::w) q = (1 - hazard w q) * slot w q := by
  by_cases hq : q.Prime
  · simpa only [slot, if_pos hq] using count_miss ha hq hl
  · simp [slot,hazard,hq]

theorem slot_skip {p q : ℕ} {w : List ℕ} (ha : Good (p::w)) (hl : p < q) :
    slot (p::w) q = slot w q := by
  by_cases hq : q.Prime
  · simp [slot,hq,countR_cons ha.cons.1 hq,hl.ne,hl.not_gt]
  · simp [slot,hq]

theorem slot_hit {p : ℕ} {w : List ℕ} (ha : Good (p::w)) :
    slot (p::w) p = (p:ℝ) * hazard w p * slot w p := by
  have hp := ha.cons.1
  simp only [slot, if_pos hp, countR_cons hp hp, if_true, mul_assoc, hazard_hit ha, mul_one]

theorem cap_miss {p : ℕ} {w : List ℕ} (ha : Good (p::w)) {K : ℕ} (hk : K ≤ p) :
    cap K (p::w) = reach w K * cap K w := by
  unfold cap reach
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun q hq => slot_miss ha (lt_of_lt_of_le (mem_range.mp hq) hk))

theorem cap_hit {p : ℕ} {w : List ℕ} (ha : Good (p::w)) {K : ℕ} (hk : p < K) :
    cap K (p::w) = (p:ℝ) * branch w p * cap K w := by
  induction K with
  | zero => omega
  | succ k ih =>
    have he (u : List ℕ) : cap (k+1) u = cap k u * slot u k := prod_range_succ _ _
    rw [he, he]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
    · rw [ih hl,slot_skip ha hl,mul_assoc]
    · rw [cap_miss ha le_rfl,slot_hit ha,branch]
      ring

end
end Runs
end

/- Boost -/
section
open Finset Filter
namespace Runs
noncomputable section

/-- Discrepancy of a single branch, tested against a bounded history function. -/
def fault (r : ℕ) (x : ℝ) (w : List ℕ) (p : ℕ) : ℝ :=
  x * ((if p = r then 1 else 0) - branch w r)

theorem fault_bd (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) (w : List ℕ) (p : ℕ) :
    |fault r x w p| ≤ 1 := by
  rw [fault,abs_mul]
  refine mul_le_one₀ hx (abs_nonneg _) ?_
  obtain ⟨h₁,h₂⟩ := branch_bd w r
  rw [abs_le]
  split <;> constructor <;> linarith

theorem exp_boost {x z : ℝ} (hx : |x| ≤ 1) (hz : 0 < z) (hz' : z < 1/2) :
    Real.exp (z*x-3*z^2) ≤ Real.exp (-(z^2)) * (1+z*x) := by
  have hm : |z*x| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hz]
    exact (mul_le_of_le_one_right hz.le hx).trans hz'.le
  have h₀ := (abs_le.mp hm).1
  have h₁ : 0 < 1+z*x := by linarith
  have h₂ : (z*x)^2 ≤ z^2 := by
    have h : x^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using hx)
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using h)
  rw [show z*x-3*z^2 = -(z^2) + (z*x-2*z^2) by ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let y := -(z*x-2*z^2)
  have h₃ : 1 ≤ (1+z*x) * Real.exp y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h₁.le)
    dsimp [y]
    have h₄ : 0 ≤ (1+2*(z*x))*z^2 :=
      mul_nonneg (by linarith : 0 ≤ 1+2*(z*x)) (sq_nonneg _)
    nlinarith [h₂]
  rw [show z*x-2*z^2 = -y by dsimp [y]; ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by rwa [mul_comm])

theorem small_edge {p K : ℕ} {w : List ℕ} {s : ℝ} (hs : 1 < s)
    (h : Good (p::w)) (hl : p < K) :
    (p:ℝ)^(-s) * cap K (p::w) ≤ branch w p * cap K w := by
  have hp := h.cons.1
  have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p from hp.pos)
  have h₂ : 0 ≤ cap K (p::w) := zero_le_one.trans (cap_one _ h)
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₁ (neg_le_neg hs.le)
  refine (mul_le_mul_of_nonneg_right h₃ h₂).trans (le_of_eq ?_)
  rw [Real.rpow_neg_one, cap_hit h hl, mul_assoc (p:ℝ), inv_mul_cancel_left₀ (by linarith)]

theorem fair_linear (w : List ℕ) {r K : ℕ} (hr : r < K) (x z : ℝ) :
    (∑ p ∈ range K, branch w p * (1+z*fault r x w p)) +
      reach w K * (1+z*(x*(0-branch w r))) = 1 := by
  have he (p : ℕ) : branch w p * (1+z*fault r x w p) =
      branch w p * (1+z*(x*(0-branch w r))) +
        (if p=r then branch w p * (z*x) else 0) := by
    unfold fault
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, branches, sum_ite_eq', if_pos (mem_range.mpr hr)]
  ring

def RowBound (s : ℝ) (u : List ℕ → ℕ → ℝ) (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ w : List ℕ, Good w → ∀ S : Finset ℕ, (∀ p ∈ S, Good (p::w)) →
    ∑ p ∈ S, Real.exp (u w p) * (p:ℝ)^(-s) * cap K (p::w) ≤ ρ * cap K w

theorem linear_row {w : List ℕ} (hw : Good w)
    {s x z : ℝ} {r K : ℕ} (hr : r < K) (hs : 1 < s) (hx : |x| ≤ 1)
    (hz : 0 < z) (hz' : z < 1/2)
    (hK : ∀ P : Finset ℕ, (∀ p ∈ P, K ≤ p) → (∑ p ∈ P, (p:ℝ)^(-s)) ≤ 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Good (p::w)) :
    ∑ p ∈ S, ((p:ℝ)^(-s) * cap K (p::w)) * (1+z*fault r x w p) ≤ cap K w := by
  have hC := (zero_le_one.trans (cap_one K hw))
  let m (p : ℕ) := 1+z*fault r x w p
  let m₀ := 1+z*(x*(0-branch w r))
  have hm (p : ℕ) : 0 ≤ m p := by
    have hb := (abs_le.mp (fault_bd r hx w p)).1
    unfold m
    nlinarith
  have h₀ : 0 ≤ m₀ := by
    have h := hm K
    simpa only [m, m₀, fault, if_neg hr.ne'] using h
  let f (p : ℕ) := (p:ℝ)^(-s) * cap K (p::w) * m p
  have h₁ : ∑ p ∈ S with p < K, f p ≤ (∑ p ∈ range K, branch w p * m p) * cap K w := by
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (s := S.filter (· < K)) (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      (fun p _ _ => mul_nonneg (mul_nonneg (branch_bd w p).1 (hm p)) hC))
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact (mul_le_mul_of_nonneg_right (small_edge hs (hS p hp) hk) (hm p)).trans
      (le_of_eq (mul_right_comm _ _ _))
  have h₂ : ∑ p ∈ S with ¬p < K, f p ≤ reach w K * m₀ * cap K w := by
    let P := S.filter (fun p => ¬p < K)
    have hl : ∀ p ∈ P, K ≤ p := fun p hp => le_of_not_gt (mem_filter.mp hp).2
    have h := mul_le_mul_of_nonneg_right (hK P hl)
      (mul_nonneg (mul_nonneg (reach_bd w K).1 h₀) hC)
    rw [one_mul,sum_mul] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl ?_
    intro p hp
    have hn := (lt_of_lt_of_le hr (hl p hp)).ne'
    unfold f m m₀ fault
    rw [cap_miss (hS p (mem_filter.mp hp).1) (hl p hp), if_neg hn]
    ring
  have he := fair_linear w hr x z
  change (∑ p ∈ S, f p) ≤ _
  rw [← sum_filter_add_sum_filter_not S (· < K)]
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  rw [← add_mul, he, one_mul]

def gain (r : ℕ) (f : List ℕ → ℝ) (z : ℝ) (w : List ℕ) (p : ℕ) : ℝ :=
  z*fault r (f w) w p - 3*z^2

theorem gain_row {s z : ℝ} (hs : 1 < s) (hz : 0 < z) (hz' : z < 1/2)
    (r : ℕ) (f : List ℕ → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    ∃ K, RowBound s (gain r f z) K (Real.exp (-(z^2))) := by
  obtain ⟨K,hK,hr⟩ := ((tail_bound hs zero_lt_one).and (eventually_gt_atTop r)).exists
  refine ⟨K,fun w hw S hS => ?_⟩
  have h := mul_le_mul_of_nonneg_left (linear_row hw hr hs (hf w) hz hz' hK S hS)
    (Real.exp_pos (-(z^2))).le
  rw [mul_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro p hp
  have hb := exp_boost (fault_bd r (hf w) w p) hz hz'
  have hC := zero_le_one.trans (cap_one K (hS p hp))
  have hm : 0 ≤ (p:ℝ)^(-s) * cap K (p::w) := mul_nonneg (by positivity) hC
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb hm).trans (le_of_eq (by ring))

end
end Runs
end

/- Accounts -/
section
open OMA.S_oeis_a276770 Finset Filter
namespace Runs
noncomputable section

def loop (u : List ℕ → ℕ → ℝ) : ℕ → List ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | t+1, w, b => u w b.minFac + loop u t (b.minFac::w) (step b)

def score (u : List ℕ → ℕ → ℝ) (w : List ℕ) (b : ℕ) : ℝ := loop u (a b) w b

def mass (s : ℝ) (u : List ℕ → ℕ → ℝ) (w : List ℕ) (b : ℕ) : ℝ :=
  Real.exp (score u w b) * weight s 0 b

theorem score_prime (u : List ℕ → ℕ → ℝ) (w : List ℕ) {b : ℕ} (hp : b.Prime) :
    score u w b = 0 := by rw [score,at_prime hp,loop]

theorem score_step (u : List ℕ → ℕ → ℝ) (w : List ℕ) {b : ℕ} (hb : 5 ≤ b)
    (hc : ¬ b.Prime) : score u w b = u w b.minFac + score u (b.minFac::w) (step b) := by
  rw [score, run_step hb hc, loop]
  rfl

theorem loop_add (f g : List ℕ → ℕ → ℝ) (t : ℕ) (w : List ℕ) (b : ℕ) :
    loop (fun h p => f h p + g h p) t w b = loop f t w b + loop g t w b := by
  induction t generalizing w b with
  | zero => simp [loop]
  | succ t ih => simp only [loop,ih]; ring

theorem loop_mul (f : List ℕ → ℕ → ℝ) (z : ℝ) (t : ℕ) (w : List ℕ) (b : ℕ) :
    loop (fun h p => z * f h p) t w b = z * loop f t w b := by
  induction t generalizing w b with
  | zero => simp [loop]
  | succ t ih => simp only [loop,ih,mul_add]

theorem score_const (z : ℝ) (w : List ℕ) (b : ℕ) :
    score (fun _ _ => z) w b = a b * z := by
  unfold score
  generalize a b = t
  induction t generalizing w b with
  | zero => simp [loop]
  | succ t ih => rw [loop,ih,Nat.cast_succ]; ring

theorem mass_step {s : ℝ} (hs : 1 < s) (u : List ℕ → ℕ → ℝ)
    (w : List ℕ) {b : ℕ} (hb : 5 ≤ b) (hc : ¬ b.Prime) :
    mass s u w b ≤ Real.exp (u w b.minFac) * (b.minFac:ℝ)^(-s) *
       mass s u (b.minFac::w) (step b) := by
  have h := weight_step hs 0 hb hc
  rw [Real.exp_zero,one_mul] at h
  unfold mass
  rw [score_step u w hb hc, Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  exact le_of_eq (by ring)

theorem tree_bound {s ρ : ℝ} {K : ℕ} {u : List ℕ → ℕ → ℝ}
    (hs : 1 < s) (hρ : ρ < 1) (hrow : RowBound s u K ρ) :
    ∃ C > 0, ∀ (n : ℕ) (w : List ℕ), Good w → ∀ S : Finset ℕ,
      (∀ b ∈ S, Ready w b ∧ b ≤ n) → ∑ b ∈ S, mass s u w b ≤ C * cap K w := by
  obtain ⟨B,hB,hp⟩ := prime_mass hs 0
  let C := B / (1 - ρ)
  have hC : 0 < C := div_pos hB (by linarith)
  have hBC : C * (1 - ρ) = B := div_mul_cancel₀ _ (by linarith : 1 - ρ ≠ 0)
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero =>
    intro w hw S hS
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun b hb => by
      obtain ⟨h₁,h₂⟩ := hS b hb
      have := h₁.lower
      omega)
    rw [he, sum_empty]
    exact mul_nonneg hC.le (zero_le_one.trans (cap_one K hw))
  | succ n ih =>
    intro w hw S hS
    let T := S.filter (fun b => ¬ b.Prime)
    let P := T.image Nat.minFac
    have ht : ∀ b ∈ T, Ready w b ∧ b ≤ n+1 ∧ ¬ b.Prime := by
      intro b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      exact ⟨(hS b h₁).1,(hS b h₁).2,h₂⟩
    have hg : ∀ p ∈ P, Good (p::w) := by
      intro p hp'
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hp'
      exact ⟨_,(ht b hb).1.advance (ht b hb).2.2⟩
    have h₁ : ∑ b ∈ S with b.Prime, mass s u w b ≤ B := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hp (S.filter Nat.Prime) ?_)
      · intro b hb
        rw [mass,score_prime u w (mem_filter.mp hb).2,Real.exp_zero,one_mul]
      · intro b hb
        obtain ⟨hb,hb'⟩ := mem_filter.mp hb
        exact ⟨(hS b hb).1.lower,hb'⟩
    have h₂ : ∑ b ∈ T, mass s u w b ≤ ρ * cap K w * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow w hw P hg) hC.le)
      rw [sum_mul, ← sum_fiberwise_of_maps_to (s := T) (t := P)
        (g := Nat.minFac) (fun b hb => mem_image_of_mem _ hb)]
      apply sum_le_sum
      intro p hmem
      let U := T.filter (fun b => b.minFac = p)
      have hi : Set.InjOn step ↑U := by
        intro b hb c hc he
        exact step_inj ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm) he
      have hu : ∀ c ∈ U.image step, Ready (p::w) c ∧ c ≤ n := by
        intro c hc
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        obtain ⟨ha,hl,hn⟩ := ht b hb
        have h := (contract ha.lower hn).2.1
        exact ⟨he ▸ ha.advance hn, by omega⟩
      let M := Real.exp (u w p) * (p:ℝ)^(-s)
      calc
        ∑ b ∈ U, mass s u w b ≤ ∑ b ∈ U, M * mass s u (p::w) (step b) := by
          apply sum_le_sum
          intro b hb
          obtain ⟨hb,he⟩ := mem_filter.mp hb
          obtain ⟨ha,_,hc⟩ := ht b hb
          have h := mass_step hs u w ha.lower hc
          rw [he] at h
          exact h
        _ = M * (∑ c ∈ U.image step, mass s u (p::w) c) := by rw [sum_image hi, mul_sum]
        _ ≤ M * (C * cap K (p::w)) :=
          mul_le_mul_of_nonneg_left (ih _ (hg p hmem) _ hu) (by unfold M; positivity)
        _ = M * cap K (p::w) * C := by ring
    rw [← sum_filter_add_sum_filter_not S Nat.Prime]
    refine le_trans (add_le_add h₁ h₂) ?_
    have h := mul_le_mul_of_nonneg_left (cap_one K hw) hB.le
    rw [mul_one] at h
    calc
      B + ρ * cap K w * C ≤ B * cap K w + ρ * cap K w * C := add_le_add_left h _
      _ = C * cap K w := by rw [← hBC]; ring

theorem mass_bound {s ρ : ℝ} {K : ℕ} {u : List ℕ → ℕ → ℝ}
    (hs : 1 < s) (hρ : ρ < 1) (hrow : RowBound s u K ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∑ b ∈ Icc 5 n, mass s u [] b ≤ B := by
  obtain ⟨C,hC,h⟩ := tree_bound hs hρ hrow
  have hw : Good [] := ⟨5,Ready.init le_rfl⟩
  refine ⟨C * cap K [],mul_pos hC (zero_lt_one.trans_le (cap_one K hw)),?_⟩
  exact fun n => h n [] hw _ (fun _ hb =>
    ⟨Ready.init (mem_Icc.mp hb).1,(mem_Icc.mp hb).2⟩)

end
end Runs
end

/- LogScore -/
section
open OMA.S_oeis_a276770 Finset Filter
namespace Runs

theorem majorize_score {n : ℕ} (hn : 5 ≤ n) {s : ℝ} (hs : 1 < s) (u : List ℕ → ℕ → ℝ) :
    (∑ b ∈ Icc 5 n, Real.exp (score u [] b)) ≤
      ((n:ℝ) * Real.log (n:ℝ))^s * ∑ b ∈ Icc 5 n, mass s u [] b := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
  have h := size_pos h₁
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast h₁
  have hb'' : (b:ℝ) ≤ n := by exact_mod_cast h₂
  have hm : (b:ℝ) * Real.log ((b:ℝ)/4) ≤ (n:ℝ) * Real.log n :=
    mul_le_mul hb'' (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  have hpow := Real.rpow_le_rpow h.le hm (by linarith : 0 ≤ s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.exp_pos _).le (weight_nn s 0 h₁)))
  unfold mass weight
  rw [zero_mul,Real.exp_zero,one_mul,mul_left_comm, Real.rpow_neg h.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h s).ne',
      mul_one]

theorem log_score {n : ℕ} (hn : 8 ≤ n) {s B : ℝ} (u : List ℕ → ℕ → ℝ)
    (hs : 1 < s) (ht : 0 ≤ ∑ b ∈ Icc 5 n, score u [] b) (hB : 0 < B)
    (h : ∑ b ∈ Icc 5 n, mass s u [] b ≤ B) :
    (∑ b ∈ Icc 5 n, score u [] b) / (n:ℝ) ≤
      (s-1)*Real.log n + s*Real.log (Real.log n) + Real.log (2*B) := by
  let S := Icc 5 n
  let X : ℝ := ∑ b ∈ S, score u [] b
  have hx : 0 ≤ X := ht
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hd : (S.card:ℝ) = n - (4:ℝ) := by
    unfold S
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd₀ : (0:ℝ) < S.card := by linarith
  have hd₁ : (n:ℝ) / 2 ≤ S.card := by linarith
  have he := exp_mean (S := S) ⟨5,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    (score u [])
  have hsum : ∑ b ∈ S, Real.exp (score u [] b) ≤ ((n:ℝ) * Real.log n)^s * B :=
    le_trans (majorize_score (by omega : 5 ≤ n) hs u) (mul_le_mul_of_nonneg_left h (by positivity))
  have hpow : 0 < ((n:ℝ) * Real.log n)^s := by positivity
  have hbound : Real.exp (X / (n:ℝ)) ≤ ((n:ℝ) * Real.log n)^s * (2*B) / n := by
    calc
      _ ≤ Real.exp (X / (S.card:ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_left (by positivity) hd₀ (by linarith)
      _ ≤ _ := by
        refine he.trans ?_
        refine le_trans (div_le_div_of_nonneg_right hsum hd₀.le) ?_
        rw [div_le_div_iff₀ hd₀ hn₀]
        have hmul := mul_le_mul_of_nonneg_left hd₁ (mul_pos hpow hB).le
        linarith
  have ha := Real.log_le_log (Real.exp_pos _) hbound
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_mul hpow.ne' (by positivity), Real.log_rpow (mul_pos hn₀ hl),
      Real.log_mul hn₀.ne' hl.ne', Real.log_mul (by norm_num) hB.ne'] at ha
  change X / (n:ℝ) ≤ _
  rw [Real.log_mul (by norm_num) hB.ne']
  linarith

theorem score_bound {s ρ δ : ℝ} {K : ℕ} {u : List ℕ → ℕ → ℝ}
    (hs : 1 < s) (hρ : ρ < 1) (hrow : RowBound s u K ρ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (∑ b ∈ Icc 5 n, score u [] b) <
       (s-1+δ) * (n:ℝ) * Real.log n := by
  obtain ⟨B,hB,h⟩ := mass_bound hs hρ hrow
  filter_upwards [(remainder s B).eventually_lt_const hδ,eventually_ge_atTop 8] with n hn h₈
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast h₈
  have hn₀ : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  rcases lt_or_ge (∑ b ∈ Icc 5 n, score u [] b) 0 with neg|pos
  · exact neg.trans (mul_pos (mul_pos (by linarith) hn₀) hl)
  have he := (div_lt_iff₀ hl).mp hn
  have hu := log_score h₈ u hs pos hB (h n)
  have h₁ : (∑ b ∈ Icc 5 n, score u [] b) / (n:ℝ) <
      (s-1+δ)*Real.log n := by linarith
  have h₂ := (div_lt_iff₀ hn₀).mp h₁
  linarith

end Runs
end

/- Observe -/
section
open OMA.S_oeis_a276770 Finset Filter
namespace Runs
noncomputable section

def totalSteps (n : ℕ) : ℝ := ((∑ b ∈ Icc 5 n, a b : ℕ):ℝ)

def empirical (n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  (∑ b ∈ Icc 5 n, score (fun w p => f (p::w)) [] b) / totalSteps n

theorem loop_le {u v : List ℕ → ℕ → ℝ}
    (hu : ∀ w p, Good (p::w) → u w p ≤ v w p)
    {w : List ℕ} {b t : ℕ} (hw : Ready w b) (ht : t ≤ a b) :
    loop u t w b ≤ loop v t w b := by
  induction t generalizing w b with
  | zero => simp [loop]
  | succ t ih =>
    have hc : ¬ b.Prime := fun hp => by rw [at_prime hp] at ht; omega
    rw [run_step hw.lower hc] at ht
    have h := hw.advance hc
    simp only [loop]
    exact add_le_add (hu w _ ⟨_,h⟩) (ih h (by omega))

theorem empirical_le (n : ℕ) {f g : List ℕ → ℝ}
    (h : ∀ w p, Good (p::w) → f (p::w) ≤ g (p::w)) :
    empirical n f ≤ empirical n g := by
  apply div_le_div_of_nonneg_right _ (by unfold totalSteps; positivity)
  apply sum_le_sum
  intro b hb
  exact loop_le (u := fun w p => f (p::w)) (v := fun w p => g (p::w)) h
    (Ready.init (mem_Icc.mp hb).1) le_rfl

theorem empirical_add (n : ℕ) (f g : List ℕ → ℝ) :
    empirical n (f+g) = empirical n f + empirical n g := by
  unfold empirical score
  simp only [Pi.add_apply,loop_add,sum_add_distrib,add_div]

theorem empirical_mul (n : ℕ) (z : ℝ) (f : List ℕ → ℝ) :
    empirical n (z • f) = z * empirical n f := by
  unfold empirical score
  simp only [Pi.smul_apply,smul_eq_mul,loop_mul,← mul_sum,mul_div_assoc]

theorem empirical_const {n : ℕ} (h : 0 < totalSteps n) (z : ℝ) :
    empirical n (fun _ => z) = z := by
  unfold empirical
  simp only [score_const, ← sum_mul, ← Nat.cast_sum]
  exact mul_div_cancel_left₀ z h.ne'

theorem empirical_bd (n : ℕ) {f : List ℕ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ w p, Good (p::w) → |f (p::w)| ≤ M) : |empirical n f| ≤ M := by
  by_cases h : 0 < totalSteps n
  · rw [abs_le]
    constructor
    · rw [← empirical_const h (-M)]
      exact empirical_le n (fun w p hh => (abs_le.mp (hf w p hh)).1)
    · rw [← empirical_const h M]
      exact empirical_le n (fun w p hh => (abs_le.mp (hf w p hh)).2)
  · have hz : totalSteps n = 0 := le_antisymm (le_of_not_gt h) (by unfold totalSteps; positivity)
    simpa only [empirical, hz, div_zero, abs_zero] using hm

theorem loop_diff (f : List ℕ → ℝ) (w : List ℕ) (b : ℕ) :
    ∃ w', f w + score (fun w p => f (p::w) - f w) w b = f w' := by
  unfold score
  generalize a b = t
  induction t generalizing b w with
  | zero => exact ⟨w,by simp [loop]⟩
  | succ t ih =>
    obtain ⟨w',he⟩ := ih (b.minFac::w) (step b)
    refine ⟨w',?_⟩
    rw [loop, ← he]
    ring

theorem empirical_diff {f : List ℕ → ℝ} {M : ℝ} (hf : ∀ w, |f w| ≤ M) (n : ℕ) :
    |empirical n f - empirical n (fun w => f w.tail)| ≤ 2*M*n/totalSteps n := by
  have hm := (abs_nonneg _).trans (hf [])
  have hnn : 0 ≤ totalSteps n := by unfold totalSteps; positivity
  unfold empirical
  rw [← sub_div, abs_div, abs_of_nonneg hnn, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hnn
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _ ∈ Icc 5 n, 2*M := by
      apply sum_le_sum
      intro b _
      obtain ⟨w,he⟩ := loop_diff f [] b
      have h : score (fun w p => f (p::w) - f w) [] b =
          score (fun w p => f (p::w)) [] b - score (fun w _ => f w) [] b := by
        have eq : (fun (w : List ℕ) (p : ℕ) => f (p::w) - f w) =
            (fun w p => f (p::w) + (-1:ℝ) * f w) := by funext; simp [sub_eq_add_neg]
        rw [eq]
        simp only [score, loop_add, loop_mul]
        simp only [neg_one_mul, sub_eq_add_neg]
      rw [h] at he
      simp only [List.tail_cons]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hf w)).1,(abs_le.mp (hf w)).2,
        (abs_le.mp (hf [])).1,(abs_le.mp (hf [])).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm (2*M)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 5 n).card ≤ n)

end
end Runs
end

/- Converge -/
section
open Filter
open scoped Topology
namespace Runs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/392b0ab69f6dcdf0a993d1460625d6792fd023dc/proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L42-L46 (via LTS Wiki)
lemma converge {I X : Type} [TopologicalSpace X] (u : Ultrafilter I)
    {K : Set X} (hk : IsCompact K) (f : I → X) (hf : ∀ i,f i ∈ K) :
    ∃ z∈K,Tendsto f (u : Filter I) (𝓝 z) := by
  apply isCompact_iff_ultrafilter_le_nhds.mp hk (u.map f)
  exact le_principal_iff.mpr (show ∀ᶠ i in (u : Filter I), f i∈K from Eventually.of_forall hf)

/-- Only values of the extension on bounded sequences will be used. -/
theorem linear_limit {V : Type} [AddCommGroup V] [Module ℝ V]
    (F : Ultrafilter ℕ) (v : ℕ → V →ₗ[ℝ] ℝ) :
    ∃ E : V →ₗ[ℝ] ℝ, ∀ f, (∃ M, ∀ n, |v n f| ≤ M) →
      Tendsto (fun n => v n f) F (𝓝 (E f)) := by
  let S : Submodule ℝ V := {
    carrier := {f | ∃ a : ℝ, Tendsto (fun n => v n f) F (𝓝 a)}
    zero_mem' := ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
    add_mem' := by
      rintro f g ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b, by simpa only [map_add] using ha.add hb⟩
    smul_mem' := by
      rintro c f ⟨a,ha⟩
      exact ⟨c*a, by simpa only [map_smul,smul_eq_mul] using ha.const_mul c⟩
  }
  have ht : ∀ f : S, ∃ a : ℝ, Tendsto (fun n => v n f) F (𝓝 a) := fun f => f.property
  choose L hL using ht
  let T : S →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun f g => tendsto_nhds_unique (hL (f+g))
      (by simpa only [Submodule.coe_add,map_add] using (hL f).add (hL g))
    map_smul' := fun z f => tendsto_nhds_unique (hL (z • f))
      (by simpa only [Submodule.coe_smul,map_smul,smul_eq_mul,RingHom.id_apply]
        using (hL f).const_mul z)
  }
  obtain ⟨E,hE⟩ := T.exists_extend
  refine ⟨E,?_⟩
  rintro f ⟨M,hM⟩
  obtain ⟨a,_,ha⟩ := converge F (isCompact_Icc (a := -M) (b := M))
    (fun n => v n f) (fun n => abs_le.mp (hM n))
  let u : S := ⟨f, a, ha⟩
  have h : E f = L u := DFunLike.congr_fun hE u
  rw [h]
  exact hL u

theorem long_filter {c : ℝ} (h : ∃ᶠ n : ℕ in atTop, c*n*Real.log n ≤ totalSteps n) :
    ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧
      ∀ᶠ n : ℕ in (F : Filter ℕ), c*n*Real.log n ≤ totalSteps n := by
  let S := {n : ℕ | c*n*Real.log n ≤ totalSteps n}
  have : (atTop ⊓ principal S).NeBot := frequently_iff_neBot.mp h
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop ⊓ principal S)
  exact ⟨F, hF.trans inf_le_left, le_principal_iff.mp (hF.trans inf_le_right)⟩

end Runs
end

/- Cost -/
section
open Finset Filter OMA.S_oeis_a276770
open scoped Topology
namespace Runs
noncomputable section

def fee (M : ℝ) (p : ℕ) : ℝ := min (Real.log (p:ℝ)) M

theorem totalSteps_nn (n : ℕ) : 0 ≤ totalSteps n := by unfold totalSteps; positivity

theorem totalSteps_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : 8 ≤ n)
    (hb : c*n*Real.log n ≤ totalSteps n) : 0 < totalSteps n := by
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (by linarith)) (Real.log_pos (by linarith))) hb

theorem score_cost (M : ℝ) (w : List ℕ) {b : ℕ} (hb : 5 ≤ b) :
    score (fun _ p => fee M p) w b ≤ Real.log ((b:ℝ) * Real.log ((b:ℝ)/4)) -
      Real.log (5 * Real.log (5/4)) := by
  induction b using Nat.strong_induction_on generalizing w with
  | h b ih =>
    have hl : (5:ℝ) ≤ b := by exact_mod_cast hb
    by_cases hp : b.Prime
    · rw [score_prime _ _ hp]
      apply sub_nonneg.mpr
      have hp' : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
      exact Real.log_le_log (by positivity)
        (mul_le_mul hl (Real.log_le_log (by norm_num) (by linarith)) hp'.le (by linarith))
    obtain ⟨h₁,h₂,_⟩ := contract hb hp
    rw [score_step _ _ hb hp]
    have hx := size_pos h₁
    have hy : 0 < (b.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos b
    have hlog := Real.log_le_log (mul_pos hy hx) (log_step hb hp)
    rw [Real.log_mul hy.ne' hx.ne'] at hlog
    refine (add_le_add (min_le_left _ _) (ih _ h₂ (b.minFac::w) h₁)).trans ?_
    linarith

theorem cost_n (M : ℝ) {n b : ℕ} (hb : b ∈ Icc 5 n) :
    score (fun _ p => fee M p) [] b ≤ 2 * Real.log n := by
  obtain ⟨hb,hn⟩ := mem_Icc.mp hb
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (b:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 ≤ Real.log (5 * Real.log (5/4)) := by
    have hr := Real.log_le_sub_one_of_pos (show (0:ℝ) < (5/4)⁻¹ by norm_num)
    rw [Real.log_inv] at hr
    apply Real.log_nonneg
    norm_num at hr
    linarith
  have h₁ : 0 < Real.log ((b:ℝ)/4) := Real.log_pos (by linarith)
  have h₂ : Real.log ((b:ℝ)/4) ≤ (n:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (b:ℝ)/4 by linarith)]
  have hlog := Real.log_le_log (size_pos hb) (mul_le_mul hn' h₂ h₁.le (by linarith))
  rw [Real.log_mul (by linarith : (n:ℝ) ≠ 0) (by linarith : (n:ℝ) ≠ 0)] at hlog
  linarith [score_cost M [] hb]

theorem empirical_cost (M : ℝ) {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : 8 ≤ n)
    (hb : c*n*Real.log n ≤ totalSteps n) :
    empirical n (fun w => fee M (w.headD 1)) ≤ 2/c := by
  have h := totalSteps_pos hc hn hb
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  unfold empirical
  simp only [List.headD_cons]
  refine (div_le_div_iff₀ h hc).mpr ?_
  have hs : (∑ b ∈ Icc 5 n, score (fun _ p => fee M p) [] b) ≤ (n:ℝ) * (2*Real.log n) := by
    refine le_trans (sum_le_sum (fun b hb' => cost_n M hb')) ?_
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 5 n).card ≤ n)
  linarith [mul_le_mul_of_nonneg_right hs hc.le]

theorem diff_zero {F : Ultrafilter ℕ} {c : ℝ} (hc : 0 < c)
    (hF : (F : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ n : ℕ in (F : Filter ℕ), c*n*Real.log n ≤ totalSteps n)
    {f : List ℕ → ℝ} {M : ℝ} (hf : ∀ h, |f h| ≤ M) :
    Tendsto (fun n => empirical n f - empirical n (fun w => f w.tail)) F (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hlog.const_div_atTop (2*M/c)).mono_left hF
  have hm := (abs_nonneg _).trans (hf [])
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hb, (eventually_ge_atTop 8).filter_mono hF] with n hb' hn
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  refine (empirical_diff hf n).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hb').trans (le_of_eq ?_)
  field_simp

end
end Runs
end

/- Defect -/
section
open Finset Filter OMA.S_oeis_a276770
open scoped Topology
namespace Runs
noncomputable section

def defect (r : ℕ) (f : List ℕ → ℝ) (h : List ℕ) :=
  fault r (f h.tail) h.tail (h.headD 1)

theorem gain_total (n r : ℕ) (z : ℝ) (f : List ℕ → ℝ) :
    ∑ b ∈ Icc 5 n, score (gain r f z) [] b =
      z * (∑ b ∈ Icc 5 n, score (fun w p => defect r f (p::w)) [] b)
        - 3*z^2 * totalSteps n := by
  let u (w : List ℕ) (p : ℕ) := defect r f (p::w)
  have he (b : ℕ) : score (gain r f z) [] b =
      z * score u [] b + (a b:ℝ) * (-(3*z^2)) := by
    have h : gain r f z = fun w p => z*u w p + (-(3*z^2)) := rfl
    rw [h, ← score_const (-(3*z^2)) [] b]
    unfold score
    rw [loop_add, loop_mul]
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← Nat.cast_sum]
  unfold totalSteps u
  ring

theorem fault_upper {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (r : ℕ)
    (f : List ℕ → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    ∀ᶠ n : ℕ in atTop, c*n*Real.log n ≤ totalSteps n →
      empirical n (defect r f) < δ := by
  obtain ⟨z,hz,hz'⟩ := exists_between (show 0 < min (1/2:ℝ) (c*δ/(2+3*c)) by positivity)
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz'
  have hu : z * (2+3*c) < c*δ := (lt_div_iff₀ (by positivity)).mp hz₂
  have hv : 0 < δ - 3*z := by
    apply pos_of_mul_pos_left _ hc.le
    nlinarith
  have hz₀ : 0 < z^2 := by positivity
  have hs : 1 < 1 + z^2 := by linarith
  obtain ⟨K,hK⟩ := gain_row hs hz hz₁ r f hf
  have hb := score_bound hs (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz₀)) hK hz₀
  filter_upwards [hb,eventually_ge_atTop 8] with n h hn
  intro hsteps
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  rw [gain_total] at h
  unfold empirical
  apply (div_lt_iff₀ (totalSteps_pos hc hn hsteps)).mpr
  apply lt_of_mul_lt_mul_left _ hz.le
  have h₁ := mul_lt_mul_of_pos_right hu (mul_pos hz (mul_pos hp hl))
  have h₂ := mul_le_mul_of_nonneg_left hsteps (mul_pos hz hv).le
  linarith

theorem fault_zero {F : Ultrafilter ℕ} {c : ℝ} (hc : 0 < c)
    (hF : (F : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ n : ℕ in (F : Filter ℕ), c*n*Real.log n ≤ totalSteps n)
    (r : ℕ) (f : List ℕ → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    Tendsto (fun n => empirical n (defect r f)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hg : ∀ w, |-f w| ≤ 1 := fun w => by rw [abs_neg]; exact hf w
  have he : defect r (fun w => -f w) = (-1:ℝ) • defect r f := by
    funext w
    simp [defect,fault]
  filter_upwards [hb,(fault_upper hc hδ r f hf).filter_mono hF,
    (fault_upper hc hδ r _ hg).filter_mono hF] with n hb' h₁ h₂
  have h := h₂ hb'
  rw [he, empirical_mul] at h
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith,h₁ hb'⟩

end
end Runs
end

/- Stationary -/
section
open Finset Filter
open scoped Topology
namespace Runs
noncomputable section

abbrev Hist := List ℕ
abbrev Mean := (Hist → ℝ) →ₗ[ℝ] ℝ

def BoundedObs (f : Hist → ℝ) : Prop := ∃ M, ∀ w, |f w| ≤ M

theorem BoundedObs.const (c : ℝ) : BoundedObs (fun _ => c) := ⟨|c|,fun _ => le_rfl⟩

theorem BoundedObs.unit {f : Hist → ℝ} (h : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    BoundedObs f := ⟨1,fun w => by rw [abs_of_nonneg (h w).1]; exact (h w).2⟩

theorem BoundedObs.add {f g : Hist → ℝ} (hf : BoundedObs f) (hg : BoundedObs g) :
    BoundedObs (fun w => f w + g w) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun w => (abs_add_le _ _).trans (add_le_add (ha w) (hb w))⟩

theorem BoundedObs.sub {f g : Hist → ℝ} (hf : BoundedObs f) (hg : BoundedObs g) :
    BoundedObs (fun w => f w - g w) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun w => (abs_sub _ _).trans (add_le_add (ha w) (hb w))⟩

theorem BoundedObs.mul {f g : Hist → ℝ} (hf : BoundedObs f) (hg : BoundedObs g) :
    BoundedObs (fun w => f w * g w) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a*b,fun w => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha w) (hb w) (abs_nonneg _) ((abs_nonneg _).trans (ha w))

theorem BoundedObs.comp {f : Hist → ℝ} (hf : BoundedObs f) (u : Hist → Hist) :
    BoundedObs (fun w => f (u w)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun w => ha (u w)⟩

theorem BoundedObs.sum {ι : Type} (S : Finset ι) (f : ι → Hist → ℝ)
    (hf : ∀ i ∈ S, BoundedObs (f i)) :
    BoundedObs (fun w => ∑ i ∈ S, f i w) := by
  classical
  unfold BoundedObs at hf
  choose! M hM using hf
  exact ⟨∑ i ∈ S, M i,fun w => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => hM i hi w)⟩

theorem BoundedObs.ite {f : Hist → ℝ} (hf : BoundedObs f) (P : Hist → Prop)
    [DecidablePred P] : BoundedObs (fun w => if P w then f w else 0) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a,fun w => ?_⟩
  change |if P w then f w else 0| ≤ a
  split
  · exact ha w
  · rw [abs_zero]
    exact (abs_nonneg _).trans (ha w)

/-- There is no countable-additivity assumption. The values of the linear
    extension on unbounded functions are immaterial. -/
structure StationaryFair (E : Mean) (D : ℝ) : Prop where
  norm : ∀ z : ℝ, E (fun _ => z) = z
  mono : ∀ {f g : Hist → ℝ}, BoundedObs f → BoundedObs g →
    (∀ w p, Good (p::w) → f (p::w) ≤ g (p::w)) → E f ≤ E g
  shift : ∀ {f : Hist → ℝ}, BoundedObs f → E (fun w => f w.tail) = E f
  test : ∀ (r : ℕ) {f : Hist → ℝ}, BoundedObs f →
    E (fun h => if h.headD 1 = r then f h.tail else 0) = E (fun h => f h * branch h r)
  cost : ∀ M : ℝ, 0 ≤ M → E (fun w => fee M (w.headD 1)) ≤ D

theorem observation_limit (F : Ultrafilter ℕ) :
    ∃ E : Mean, ∀ f, BoundedObs f →
      Tendsto (fun n => empirical n f) F (𝓝 (E f)) := by
  let v (n : ℕ) : (Hist → ℝ) →ₗ[ℝ] ℝ := {
    toFun := empirical n
    map_add' := empirical_add n
    map_smul' := fun z f => empirical_mul n z f
  }
  obtain ⟨E,hE⟩ := linear_limit F v
  refine ⟨E,?_⟩
  rintro f ⟨M,hf⟩
  exact hE f ⟨M,fun n => empirical_bd n ((abs_nonneg _).trans (hf []))
    (fun w p _ => hf (p::w))⟩

theorem scale_defect {E : Mean} {r : ℕ} {f : Hist → ℝ}
    (h : ∀ g : Hist → ℝ, (∀ w, |g w| ≤ 1) → E (defect r g) = 0)
    (hf : BoundedObs f) : E (defect r f) = 0 := by
  obtain ⟨B,hB⟩ := hf
  let M := max B 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let g := fun w => f w / M
  have hg : ∀ w, |g w| ≤ 1 := by
    intro w
    rw [show g w = f w / M from rfl,abs_div,abs_of_pos hm,div_le_iff₀ hm,one_mul]
    exact (hB w).trans (le_max_left _ _)
  have he : defect r f = M • defect r g := by
    funext w
    simp only [defect,fault,g,Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']
  rw [he,map_smul,h g hg,smul_zero]

theorem fee_bd {M : ℝ} (hm : 0 ≤ M) (p : ℕ) : |fee M p| ≤ M := by
  have h : 0 ≤ Real.log (p:ℝ) := by
    cases p with
    | zero => simp
    | succ p => exact Real.log_nonneg (by simp)
  rw [fee, abs_of_nonneg (le_min h hm)]
  exact min_le_right _ _

theorem construct_mean {F : Ultrafilter ℕ} {c : ℝ} (hc : 0 < c)
    (hF : (F : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ n : ℕ in (F : Filter ℕ), c*n*Real.log n ≤ totalSteps n) :
    ∃ E : Mean, StationaryFair E (2/c) := by
  obtain ⟨E,hE⟩ := observation_limit F
  have hShift : ∀ {f : Hist → ℝ}, BoundedObs f → E (fun w => f w.tail) = E f := by
    intro f hf
    have h := (hE f hf).sub (hE _ (hf.comp List.tail))
    obtain ⟨M,hM⟩ := hf
    exact (sub_eq_zero.mp (tendsto_nhds_unique h (diff_zero hc hF hb hM))).symm
  refine ⟨E,?_,?_,hShift,?_,?_⟩
  · intro z
    refine tendsto_nhds_unique (hE _ (BoundedObs.const z)) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hb,(eventually_ge_atTop 8).filter_mono hF] with n h hn
    exact (empirical_const (totalSteps_pos hc hn h) z).symm
  · intro f g hf hg h
    exact le_of_tendsto_of_tendsto (hE _ hf) (hE _ hg)
      (Eventually.of_forall fun n => empirical_le n h)
  · intro r f hf
    have h₀ : E (defect r f) = 0 := by
      apply scale_defect _ hf
      intro g hg
      have h : BoundedObs (defect r g) :=
        ⟨1,fun w => fault_bd r (hg w.tail) w.tail (w.headD 1)⟩
      exact tendsto_nhds_unique (hE _ h) (fault_zero hc hF hb r g hg)
    have he : defect r f = (fun w : Hist => if w.headD 1 = r then f w.tail else 0) -
        (fun w : Hist => f w.tail * branch w.tail r) := by
      funext w
      simp only [defect,fault,Pi.sub_apply,mul_sub]
      split <;> simp
    have hh := hf.mul (BoundedObs.unit (fun w => branch_bd w r))
    rw [he,map_sub,hShift hh] at h₀
    exact sub_eq_zero.mp h₀
  · intro M hm
    apply le_of_tendsto (hE _ ⟨M,fun w => fee_bd hm (w.headD 1)⟩)
    filter_upwards [hb,(eventually_ge_atTop 8).filter_mono hF] with n h hn
    exact empirical_cost M hc hn h

theorem stationary_of_long {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, c*n*Real.log n ≤ totalSteps n) :
    ∃ E : Mean, StationaryFair E (2/c) := by
  obtain ⟨F,hF,hb⟩ := long_filter h
  exact construct_mean hc hF hb

end
end Runs
end

/- Law -/
section
open Finset
namespace Runs
noncomputable section

theorem mean_sum {ι : Type} (E : Mean) (S : Finset ι) (f : ι → Hist → ℝ) :
    E (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, E (f i) := by
  rw [← map_sum]
  congr 1
  funext w
  rw [Finset.sum_apply]

theorem mean_add (E : Mean) (f g : Hist → ℝ) :
    E (fun w => f w + g w) = E f + E g := E.map_add f g

theorem mean_sub (E : Mean) (f g : Hist → ℝ) :
    E (fun w => f w - g w) = E f - E g := E.map_sub f g

theorem mean_mul (E : Mean) (x : ℝ) (f : Hist → ℝ) :
    E (fun w => x * f w) = x * E f := E.map_smul x f

def rate (E : Mean) (q : ℕ) := E (fun w => branch w q)
def survival (E : Mean) (x : ℕ) := E (fun w => reach w x)

theorem bounded_branch (q : ℕ) : BoundedObs (fun w => branch w q) :=
  BoundedObs.unit (fun w => branch_bd w q)

theorem bounded_reach (x : ℕ) : BoundedObs (fun w => reach w x) :=
  BoundedObs.unit (fun w => reach_bd w x)

namespace StationaryFair
variable {E : Mean} {D : ℝ}


theorem eq (h : StationaryFair E D) {f g : Hist → ℝ} (hf : BoundedObs f) (hg : BoundedObs g)
    (he : ∀ w p, Good (p::w) → f (p::w) = g (p::w)) : E f = E g :=
  le_antisymm (h.mono hf hg (fun w p hw => (he w p hw).le))
    (h.mono hg hf (fun w p hw => (he w p hw).ge))

theorem nn (h : StationaryFair E D) {f : Hist → ℝ} (hf : BoundedObs f) (h₀ : ∀ w p, Good (p::w) → 0 ≤ f (p::w)) :
    0 ≤ E f := by
  rw [← h.norm 0]
  exact h.mono (BoundedObs.const 0) hf h₀

theorem drop (h : StationaryFair E D) {f : Hist → ℝ} (hf : BoundedObs f) (n : ℕ) :
    E (fun w => f (w.drop n)) = E f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := h.shift (hf.comp (fun w => w.drop n))
    simpa only [List.drop_tail] using ht.trans ih

theorem event_bd (h : StationaryFair E D) (P : Hist → Prop) [DecidablePred P] :
    0 ≤ E (fun w => if P w then 1 else 0) ∧ E (fun w => if P w then 1 else 0) ≤ 1 := by
  have hf := (BoundedObs.const 1).ite P
  refine ⟨h.nn hf (fun w p _ => by exact ite_nonneg zero_le_one le_rfl),?_⟩
  exact (h.mono hf (BoundedObs.const 1)
    (fun w p _ => by split <;> norm_num)).trans (h.norm 1).le

theorem short (h : StationaryFair E D) (n : ℕ) : E (fun w => if w.length < n then 1 else 0) = 0 := by
  induction n with
  | zero => simpa using h.norm 0
  | succ n ih =>
    let P := fun w : Hist => w.length < n
    have hb := (BoundedObs.const 1).ite P
    refine Eq.trans ?_ ((h.shift hb).trans ih)
    apply h.eq ((BoundedObs.const 1).ite (fun w => w.length < n+1)) (hb.comp List.tail)
    intro w p _
    simp [P]

theorem test_reach (h : StationaryFair E D) (x : ℕ) {f : Hist → ℝ} (hf : BoundedObs f) :
    E (fun w => if x ≤ w.headD 1 then f w.tail else 0) =
      E (fun w => f w * reach w x) := by
  induction x with
  | zero => simpa [reach] using h.shift hf
  | succ x ih =>
    have he : (fun w : Hist => if x+1 ≤ w.headD 1 then f w.tail else 0) =
        (fun w : Hist => if x ≤ w.headD 1 then f w.tail else 0) -
        (fun w : Hist => if w.headD 1 = x then f w.tail else 0) := by
      funext w
      simp only [Pi.sub_apply]
      split_ifs <;> first | omega | ring
    rw [he, map_sub, ih, h.test x hf, ← mean_sub]
    simp only [reach_succ,mul_sub]

theorem survival_ev (h : StationaryFair E D) (x : ℕ) :
    survival E x = E (fun w => if x ≤ w.headD 1 then 1 else 0) := by
  simpa only [survival,one_mul] using (h.test_reach x (BoundedObs.const 1)).symm

theorem rate_ev (h : StationaryFair E D) (q : ℕ) :
    rate E q = E (fun w => if w.headD 1 = q then 1 else 0) := by
  simpa only [rate,one_mul] using (h.test q (BoundedObs.const 1)).symm

theorem rate_bd (h : StationaryFair E D) (q : ℕ) : 0 ≤ rate E q ∧ rate E q ≤ 1 := by
  rw [h.rate_ev]
  exact h.event_bd (fun w => w.headD 1 = q)

theorem survival_bd (h : StationaryFair E D) (x : ℕ) : 0 ≤ survival E x ∧ survival E x ≤ 1 := by
  rw [h.survival_ev]
  exact h.event_bd (fun w => x ≤ w.headD 1)


theorem survival_succ (E : Mean) (x : ℕ) :
    survival E (x+1) = survival E x - rate E x := by
  simp only [survival,rate,reach_succ]
  exact mean_sub _ _ _

end StationaryFair
end
end Runs
end

/- Rank -/
section
open Finset
namespace Runs
noncomputable section

def rankMass (E : Mean) (q k : ℕ) := E (fun w => if countR q w = k then branch w q else 0)
def cumulative (E : Mean) (q k : ℕ) := E (fun w => if countR q w ≤ k then branch w q else 0)

theorem width_max (q : ℕ) (w : Hist) : countR q w ≤ q :=
  (card_le_card (possible_sub q w)).trans (le_of_eq (card_range q))

theorem width_branch {q : ℕ} (hq : q.Prime) (w : Hist) :
    (countR q w:ℝ) * branch w q = (if 0 ∈ possible q w then reach w q else 0) := by
  unfold branch hazard
  by_cases h : 0 ∈ possible q w
  · have h₀ : 0 < countR q w := card_pos.mpr ⟨_,h⟩
    rw [if_pos ⟨hq,h⟩, if_pos h, mul_left_comm, mul_inv_cancel₀ (by positivity),mul_one]
  · simp [h]

theorem flow_point {p q k : ℕ} {w : Hist} (ha : Good (p::w)) (hq : q.Prime)
    (hk : 0 < k) (h₁ : k ≤ q) :
    (if countR q (p::w) < k then (1:ℝ) else 0) - (if countR q w < k then 1 else 0) =
    (if q ≤ p then (if countR q w = k ∧ 0 ∈ possible q w then 1 else 0) else 0) -
    (if p = q then (if countR q w ≤ k then 1 else 0) else 0) := by
  rw [countR_cons ha.cons.1 hq]
  rcases lt_trichotomy p q with h|rfl|h
  · simp [h.not_ge,h.ne,h.not_gt]
  · simp only [if_true, le_refl,ha.cons.2.2,and_true,if_neg h₁.not_gt]
    split_ifs <;> first | omega | ring
  · by_cases hz : 0 ∈ possible q w
    · simp only [if_neg h.ne', h,h.le,hz, and_true, if_true,sub_zero]
      split_ifs <;> first | omega | ring
    · simp [hz,h.ne']

theorem cumulative_succ (E : Mean) (q k : ℕ) :
    cumulative E q (k+1) = cumulative E q k + rankMass E q (k+1) := by
  unfold cumulative rankMass
  rw [← mean_add]
  congr 1
  funext w
  split_ifs <;> first | omega | ring

namespace StationaryFair
variable {E : Mean} {D : ℝ} {q k : ℕ}

theorem rank_flow (h : StationaryFair E D) (hq : q.Prime) (hk : 0 < k) (h₁ : k ≤ q) :
    (k:ℝ) * rankMass E q k = cumulative E q k := by
  let A := fun w : Hist => if countR q w < k then (1:ℝ) else 0
  let B := fun w : Hist => if countR q w = k ∧ 0 ∈ possible q w then (1:ℝ) else 0
  let C := fun w : Hist => if countR q w ≤ k then (1:ℝ) else 0
  have ha : BoundedObs A := (BoundedObs.const 1).ite (fun w => countR q w < k)
  have hb : BoundedObs B := (BoundedObs.const 1).ite (fun w => countR q w = k ∧ 0 ∈ possible q w)
  have hc : BoundedObs C := (BoundedObs.const 1).ite (fun w => countR q w ≤ k)
  have he := h.eq (ha.sub (ha.comp List.tail))
    (((hb.comp List.tail).ite (fun w => q ≤ w.headD 1)).sub
     ((hc.comp List.tail).ite (fun w => w.headD 1 = q)))
    (fun w p hw => flow_point hw hq hk h₁)
  rw [mean_sub, h.shift ha, sub_self, mean_sub, h.test_reach q hb, h.test q hc] at he
  have hB : (fun w => B w * reach w q) =
      (fun w => (k:ℝ) * (if countR q w = k then branch w q else 0)) := by
    funext w
    by_cases hw : countR q w = k
    · subst k
      simp [B,width_branch hq,ite_mul]
    · simp [B,hw]
  have hC : (fun w => C w * branch w q) = (fun w => if countR q w ≤ k then branch w q else 0) := by
    funext w
    simp [C,ite_mul]
  rw [hB,hC,mean_mul] at he
  exact sub_eq_zero.mp he.symm

theorem cum_full (_h : StationaryFair E D) (q : ℕ) : cumulative E q q = rate E q := by
  simp [cumulative,rate,width_max]

theorem cum_zero (h : StationaryFair E D) (hq : q.Prime) : cumulative E q 0 = 0 := by
  refine Eq.trans ?_ (h.norm 0)
  apply h.eq ((bounded_branch q).ite (fun w => countR q w ≤ 0)) (BoundedObs.const 0)
  intro w p hw
  exact if_neg (not_le.mpr (hw.widths hq).1)

theorem cum_linear (h : StationaryFair E D) (hq : q.Prime) (hk : k ≤ q) :
    cumulative E q k = k * rankMass E q 1 := by
  induction k with
  | zero => simpa using h.cum_zero hq
  | succ k ih =>
    have he := h.rank_flow hq (Nat.succ_pos k) hk
    rw [cumulative_succ,ih (by omega)] at he
    rw [cumulative_succ,ih (by omega)]
    push_cast at he ⊢
    by_cases hk₀ : k = 0
    · subst k; simp
    have hh : (k:ℝ) ≠ 0 := by positivity
    have h' : rankMass E q (k+1) = rankMass E q 1 := by
      apply mul_left_cancel₀ hh
      linarith
    rw [h']
    ring

theorem uniform (h : StationaryFair E D) (hq : q.Prime) (hk : k ≤ q) :
    cumulative E q k = (k:ℝ)/q * rate E q := by
  have hq₀ := hq.pos
  rw [h.cum_linear hq hk, ← h.cum_full, h.cum_linear hq le_rfl]
  field_simp

end StationaryFair
end
end Runs
end

/- Uniform -/
section
open Finset
namespace Runs
noncomputable section

theorem bounded_width (q : ℕ) : BoundedObs (fun w => (countR q w:ℝ)) :=
  ⟨q,fun w => by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact Nat.cast_le.mpr (width_max q w)⟩

theorem count_below (m n : ℕ) :
    ∑ k ∈ range n, (if k < m then (1:ℝ) else 0) = (min m n : ℕ) := by
  have he : (range n).filter (· < m) = range (min m n) := by
    ext k
    simp [and_comm]
  rw [← sum_filter,he]
  simp

theorem sum_indices (q : ℕ) : ∑ k ∈ range q, (k:ℝ) = (q:ℝ)*(q-1)/2 := by
  induction q with
  | zero => simp
  | succ q h => rw [sum_range_succ,h]; push_cast; ring

theorem width_by_cuts (q : ℕ) (w : Hist) :
    (countR q w:ℝ) * branch w q =
      ∑ k ∈ range q, (branch w q - (if countR q w ≤ k then branch w q else 0)) := by
  conv_lhs => rw [← min_eq_left (width_max q w)]
  rw [← count_below, sum_mul]
  apply sum_congr rfl
  intro k _
  split_ifs <;> first | omega | ring

theorem rate_zero (E : Mean) {q : ℕ} (hq : ¬ q.Prime) : rate E q = 0 := by
  simp [rate,branch,hazard,hq,show (fun _ : Hist => (0:ℝ)) = 0 from rfl]

namespace StationaryFair
variable {E : Mean} {D : ℝ} {q k : ℕ}

theorem uniform_bound (h : StationaryFair E D) (hq : q.Prime) (k : ℕ) :
    cumulative E q k ≤ (k:ℝ)/q * rate E q := by
  rcases le_total k q with hl|hl
  · exact (h.uniform hq hl).le
  have hc : cumulative E q k = rate E q := by
    unfold cumulative rate
    congr 1
    funext w
    exact if_pos ((width_max q w).trans hl)
  rw [hc]
  exact le_mul_of_one_le_left (h.rate_bd q).1
    ((one_le_div (by exact_mod_cast hq.pos : (0:ℝ) < q)).mpr (by exact_mod_cast hl))

theorem cum_ev (h : StationaryFair E D) (q k : ℕ) :
    E (fun w => if w.headD 1 = q ∧ countR q w.tail ≤ k then 1 else 0) = cumulative E q k := by
  simpa only [ite_mul, one_mul, zero_mul, ← ite_and, cumulative] using
    h.test q ((BoundedObs.const 1).ite (fun w => countR q w ≤ k))

theorem mean_width (h : StationaryFair E D) (hq : q.Prime) :
    E (fun w => (countR q w:ℝ) * branch w q) = (q+1:ℝ)/2 * rate E q := by
  have he : (fun w => (countR q w:ℝ) * branch w q) =
      (fun w => ∑ k ∈ range q, (branch w q - (if countR q w ≤ k then branch w q else 0))) :=
    funext (width_by_cuts q)
  rw [he,mean_sum]
  calc
    _ = ∑ k ∈ range q, (rate E q - (k:ℝ)/q * rate E q) := by
      apply sum_congr rfl
      intro k hk
      rw [mean_sub,← h.uniform hq (mem_range.mp hk).le]
      rfl
    _ = _ := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul,sum_indices]
      have h₁ := hq.pos
      field_simp
      ring

theorem rate_bound (h : StationaryFair E D) (hq : q.Prime) :
    (q+1:ℝ) * rate E q ≤ 2 * survival E q := by
  have he : E (fun w => (countR q w:ℝ) * branch w q) ≤ survival E q := by
    apply h.mono ((bounded_width q).mul (bounded_branch q)) (bounded_reach q)
    intro w p _
    rw [width_branch hq]
    split
    · exact le_rfl
    · exact (reach_bd _ _).1
  rw [h.mean_width hq] at he
  linarith

theorem survival_zero (h : StationaryFair E D) : survival E 0 = 1 := by
  simpa [survival,reach] using h.norm 1

theorem survival_anti (h : StationaryFair E D) : Antitone (survival E) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [survival_succ]
  exact sub_le_self _ (h.rate_bd n).1

theorem survival_pos (h : StationaryFair E D) (q : ℕ) : 0 < survival E q := by
  induction q with
  | zero => exact h.survival_zero.symm ▸ zero_lt_one
  | succ q ih =>
    rw [survival_succ]
    by_cases hq : q.Prime
    · have hh : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
      nlinarith [h.rate_bound hq,(h.rate_bd q).1]
    · rw [rate_zero E hq,sub_zero]
      exact ih

end StationaryFair
end
end Runs
end

/- Dyadic -/
section
open Finset Real
namespace Runs
noncomputable section

def band (t : ℕ) := (Ico (2^t) (2^(t+1))).filter Nat.Prime
def bandMass (t : ℕ) := ∑ q ∈ band t, 1 / (q:ℝ)
def primeSum (n : ℕ) := ∑ p ∈ Nat.primesBelow n, 1 / (p:ℝ)

theorem mem_band {t q : ℕ} :
    q ∈ band t ↔ 2^t ≤ q ∧ q < 2^(t+1) ∧ q.Prime := by
  simp [band, and_assoc]

theorem below_split (t : ℕ) :
    Nat.primesBelow (2^(t+1)) = Nat.primesBelow (2^t) ∪ band t := by
  have he : 2^t ≤ (2:ℕ)^(t+1) := by rw [pow_succ]; omega
  ext q
  simp only [Nat.mem_primesBelow, mem_union, mem_band]
  by_cases hq : q.Prime <;> simp [hq]; omega

theorem below_disjoint (t : ℕ) : Disjoint (Nat.primesBelow (2^t)) (band t) :=
  disjoint_left.mpr (fun _ ha hb => (Nat.mem_primesBelow.mp ha).1.not_ge (mem_band.mp hb).1)

theorem dyadic_split (t : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ Nat.primesBelow (2^(t+1)), f q =
      ∑ q ∈ Nat.primesBelow (2^t), f q + ∑ q ∈ band t, f q := by
  rw [below_split,sum_union (below_disjoint t)]

theorem band_nn (t : ℕ) : 0 ≤ bandMass t := sum_nonneg (fun _ _ => by positivity)

theorem band_weight (t : ℕ) : ∑ q ∈ band t, log q / q ≤ 2 * log 4 := by
  have he : band t ⊆ Nat.primesLE (2^(t+1)) := fun q hq => by
    obtain ⟨_,hl,hp⟩ := mem_band.mp hq
    exact Nat.mem_primesLE.mpr ⟨hl.le,hp⟩
  have hnn (q : ℕ) (hq : q ∈ Nat.primesLE (2^(t+1))) : 0 ≤ log (q:ℝ) :=
    log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le)
  have hu : ∑ q ∈ band t, log q ≤ log 4 * (↑((2:ℕ)^(t+1)):ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg he (fun q h _ => hnn q h)).trans ?_
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑((2:ℕ)^t) by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ band t, log q := by
      refine sum_le_sum (fun q hq => ?_)
      have h₁ : (↑((2:ℕ)^t):ℝ) ≤ q := by exact_mod_cast (mem_band.mp hq).1
      have hq₀ := (mem_band.mp hq).2.2.pos
      exact (mul_le_mul_of_nonneg_left h₁ (div_nonneg (hnn q (he hq)) (by positivity))).trans
        (div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)).le
    _ ≤ _ := hu.trans (by push_cast; rw [pow_succ]; exact le_of_eq (by ring))

theorem dyadic_weight (t : ℕ) :
    ∑ q ∈ Nat.primesBelow (2^t), log q / q ≤ 2 * log 4 * t := by
  induction t with
  | zero => simp [Nat.primesBelow, Finset.filter_singleton,Nat.not_prime_zero]
  | succ t ih =>
    rw [dyadic_split, Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih (band_weight t)

theorem band_bound {t : ℕ} (ht : 0 < t) : bandMass t ≤ 4 / (t:ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < t)]
  apply le_of_mul_le_mul_right _ h₂
  unfold bandMass
  rw [mul_assoc, sum_mul]
  calc
    _ ≤ ∑ q ∈ band t, log q / q := by
      refine sum_le_sum (fun q hq => ?_)
      rw [div_mul_eq_mul_div,one_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast (mem_band.mp hq).1)
    _ ≤ _ := (band_weight t).trans (by rw [show (4:ℝ) = 2^2 by norm_num, log_pow];norm_num;linarith)

end
end Runs
end

/- Euler -/
section
open Finset Real Filter
open scoped Topology
namespace Runs
noncomputable section

theorem euler_basic {s : ℝ} (hs : 1 < s) (N : ℕ) :
    (∏ q ∈ Nat.primesBelow N, (1 - (q:ℝ)^(-s))⁻¹) ≤ ∑' n : ℕ, 1 / (n:ℝ)^s := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^(-s)
    map_one' := by simp
    map_mul' := fun m n => by
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) }
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ = ∑' m : N.smoothNumbers, f m := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hf N
    _ ≤ ∑' n : ℕ, f n := Summable.tsum_subtype_le f _ (fun n => Real.rpow_nonneg (by positivity) _) hf
    _ = _ := by
      refine tsum_congr (fun n => ?_)
      change (n:ℝ)^(-s) = _
      rw [rpow_neg (by positivity),one_div]

theorem euler_pos {q : ℕ} (hq : q.Prime) {s : ℝ} (hs : 1 < s) :
    0 < 1 - (q:ℝ)^(-s) :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by linarith))

theorem power_sum_log {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ q ∈ Nat.primesBelow N, (q:ℝ)^(-s) ≤ log (∑' n : ℕ, 1 / (n:ℝ)^s) := by
  have h₁ : ∀ q ∈ Nat.primesBelow N, 0 < (1 - (q:ℝ)^(-s))⁻¹ :=
    fun _ h => inv_pos.mpr (euler_pos (Nat.mem_primesBelow.mp h).2 hs)
  refine le_trans ?_ (log_le_log (prod_pos h₁) (euler_basic hs N))
  rw [log_prod (fun q hq => (h₁ q hq).ne')]
  refine sum_le_sum fun q hq => ?_
  rw [log_inv]
  linarith [log_le_sub_one_of_pos (euler_pos (Nat.mem_primesBelow.mp hq).2 hs)]

theorem zeta_tail : ∀ᶠ t : ℕ in atTop, (∑' n : ℕ, 1 / (n:ℝ)^(1+(t:ℝ)⁻¹)) ≤ 2*t := by
  have hu : Tendsto (fun t : ℕ => 1+(t:ℝ)⁻¹) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [add_zero,Pi.inv_apply] using
        (tendsto_const_nhds (x := (1:ℝ))).add
          (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact show 1 < 1 + (t:ℝ)⁻¹ by simp [ht]
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp hu).eventually_lt_const
    (show (1:ℝ) < 2 by norm_num), eventually_gt_atTop 0] with t he ht
  simp only [Function.comp_apply,add_sub_cancel_left,inv_mul_eq_div] at he
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < t)).mp he).le

theorem prime_weight_approx {p : ℕ} (hp : p.Prime) (u : ℝ) :
    1 / (p:ℝ) ≤ (p:ℝ)^(-(1+u)) + u * (log p / p) := by
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [neg_add,rpow_add h₀,rpow_neg_one,inv_mul_eq_div,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ h₀.le
  rw [rpow_def_of_pos h₀]
  linarith [add_one_le_exp (log p * -u)]

theorem mertens : ∀ᶠ t : ℕ in atTop, primeSum (2^t) ≤ log t + 5 := by
  filter_upwards [zeta_tail,eventually_gt_atTop 0] with t hz ht
  have hu : (0:ℝ) < t := by positivity
  have hs : (1:ℝ) < 1+(t:ℝ)⁻¹ := lt_add_of_pos_right _ (by positivity)
  have hp : 0 < ∑' n : ℕ, 1 / (n:ℝ)^(1+(t:ℝ)⁻¹) := by
    refine (prod_pos (s := Nat.primesBelow (2^t)) ?_).trans_le (euler_basic hs _)
    exact fun _ h => inv_pos.mpr (euler_pos (Nat.mem_primesBelow.mp h).2 hs)
  calc
    _ ≤ ∑ p ∈ Nat.primesBelow (2^t), ((p:ℝ)^(-(1+(t:ℝ)⁻¹)) + (t:ℝ)⁻¹ * (log p / p)) :=
      sum_le_sum (fun _ h => prime_weight_approx (Nat.mem_primesBelow.mp h).2 _)
    _ ≤ log (2*t) + (t:ℝ)⁻¹ * (2 * log 4 * t) := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add ((power_sum_log hs _).trans (log_le_log hp hz))
        (mul_le_mul_of_nonneg_left (dyadic_weight t) (by positivity))
    _ ≤ _ := by
      rw [log_mul (by norm_num) hu.ne',inv_mul_eq_div,mul_div_cancel_right₀ _ hu.ne',
        show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end
end Runs
end

/- Lower -/
section
open Finset Real Filter
namespace Runs
noncomputable section
namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem log_drop (h : StationaryFair E D) {q : ℕ} (hq : q.Prime) :
    log (survival E q) - 4 / q ≤ log (survival E (q+1)) := by
  have hp := h.survival_pos q
  have hn := h.survival_pos (q+1)
  have ht : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq₀ : (0:ℝ) < q := by linarith
  have ha : (q:ℝ) * rate E q ≤ 4 * survival E (q+1) := by
    rw [survival_succ]
    nlinarith [h.rate_bound hq,(h.rate_bd q).1]
  have hb : survival E q / survival E (q+1) - 1 ≤ 4 / q := by
    rw [div_sub_one hn.ne',div_le_div_iff₀ hn hq₀]
    rw [survival_succ] at ha ⊢
    linarith
  have hc := (log_le_sub_one_of_pos (div_pos hp hn)).trans hb
  rw [log_div hp.ne' hn.ne'] at hc
  linarith

theorem first_lower (h : StationaryFair E D) (n : ℕ) : -4 * primeSum n ≤ log (survival E n) := by
  induction n with
  | zero => simp [primeSum,Nat.primesBelow,h.survival_zero]
  | succ n ih =>
    unfold primeSum at *
    rw [Nat.primesBelow_succ,survival_succ]
    by_cases hn : n.Prime
    · rw [if_pos hn,sum_insert (by simp [Nat.mem_primesBelow]),← survival_succ]
      have hd := h.log_drop hn
      simp only [div_eq_mul_inv,one_mul] at hd ih ⊢
      linarith
    · rwa [if_neg hn,rate_zero _ hn,sub_zero]

theorem lower_pow (h : StationaryFair E D) :
    ∀ᶠ t : ℕ in atTop, exp (-20) ≤ (t:ℝ)^4 * survival E (2^t) := by
  filter_upwards [mertens,eventually_gt_atTop 0] with t hm ht
  have h₀ : (0:ℝ) < t := by positivity
  have hs := h.survival_pos (2^t)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (by positivity) hs.ne', log_pow]
  push_cast
  linarith [h.first_lower (2^t)]

theorem absorb_small (h : StationaryFair E D) :
    ∀ᶠ t : ℕ in atTop, 2 / (t:ℝ)^7 ≤ survival E (2^t) / (t:ℝ)^2 := by
  filter_upwards [h.lower_pow,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / exp (-20)))]
      with t hl ht he
  have h₀ : (0:ℝ) < t := by positivity
  have hu : (2:ℝ) ≤ t * exp (-20) := (div_le_iff₀ (exp_pos _)).mp he
  have hv := hu.trans (mul_le_mul_of_nonneg_left hl h₀.le)
  field_simp
  linarith

end StationaryFair
end
end Runs
end

/- Harmonic -/
section
open Finset Real Filter
namespace Runs
noncomputable section

theorem fee_count {p : ℕ} (hp : p.Prime) (t : ℕ) :
    log 2 * (∑ j ∈ range t, if 2^(j+1) ≤ p then (1:ℝ) else 0) ≤ fee (t*log 2) p := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  unfold fee
  induction t with
  | zero =>
    have h₁ : (0:ℝ) ≤ log p := log_nonneg (by exact_mod_cast hp.one_le)
    simpa using h₁
  | succ t ih =>
    rw [sum_range_succ,Nat.cast_succ,mul_add]
    split
    · rename_i hle
      have he : ((t:ℝ)+1)*log 2 ≤ log p := by
        have hj : (2:ℝ)^(t+1) ≤ p := by exact_mod_cast hle
        rw [← Nat.cast_succ, ← log_pow]
        exact log_le_log (by positivity) hj
      rw [min_eq_right he,mul_one]
      linarith [le_min_iff.mp ih |>.2]
    · rw [mul_zero,add_zero]
      exact ih.trans (min_le_min_left _ (by linarith))

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem dyadic_cost (h : StationaryFair E D) (t : ℕ) :
    log 2 * (∑ j ∈ range t, survival E (2^(j+1))) ≤ D := by
  have ht : 0 ≤ t * log (2:ℝ) := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  let F := fun (i : ℕ) (w : Hist) => if 2^(i+1) ≤ w.headD 1 then (1:ℝ) else 0
  have hF : ∀ i ∈ range t, BoundedObs (F i) :=
    fun i _ => (BoundedObs.const 1).ite (fun w => 2^(i+1) ≤ w.headD 1)
  have he : ∑ j ∈ range t, survival E (2^(j+1)) = E (fun w => ∑ j ∈ range t, F j w) := by
    rw [mean_sum]
    exact sum_congr rfl (fun j _ => h.survival_ev (2^(j+1)))
  rw [he,← mean_mul]
  exact (h.mono ((BoundedObs.const _).mul (BoundedObs.sum _ F hF))
    ⟨_,fun w => fee_bd ht (w.headD 1)⟩ (fun w p hw => fee_count hw.cons.1 t)).trans (h.cost _ ht)

theorem dyadic_summable (h : StationaryFair E D) :
    Summable (fun t : ℕ => survival E (2^t)) := by
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c := D / log 2) (fun _ => (h.survival_bd _).1)
  intro t
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), mul_comm]
  exact h.dyadic_cost t

theorem no_harmonic (h : StationaryFair E D) {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ᶠ t : ℕ in atTop, c / (t:ℝ) ≤ survival E (2^t)) : False := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h₁
  have hs : Summable (fun t : ℕ => 1 / (t:ℝ)^1) := by
    apply (summable_nat_add_iff u).mp
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      ((summable_nat_add_iff u).mpr (h.dyadic_summable.div_const c))
    intro t
    rw [pow_one,le_div_iff₀ hc,div_mul_eq_mul_div,one_mul]
    exact hu (t+u) (by omega)
  exact (lt_irrefl 1) (summable_one_div_nat_pow.mp hs)
end StationaryFair
end
end Runs
end

/- Loss -/
section
open Finset Real Filter
namespace Runs
noncomputable section

theorem log_small_loss {x : ℝ} (_hx : 0 ≤ x) (hx₁ : x ≤ 1/2) :
    -x - 2*x^2 ≤ log (1-x) := by
  have hp : 0 < 1-x := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem error_telescopes {x : ℝ} (hx : 1 ≤ x) :
    101 / x^2 ≤ 202/x - 202/(x+1) := by
  have hp : 0 < x := by linarith
  field_simp
  linarith

theorem block_small {t : ℕ} (ht : 14 ≤ t) :
    0 ≤ bandMass t + 3/(t:ℝ)^2 ∧ bandMass t + 3/(t:ℝ)^2 ≤ 7/(t:ℝ) := by
  have h₁ : (14:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by linarith
  refine ⟨add_nonneg (band_nn _) (by positivity), ?_⟩
  refine (add_le_add_left (band_bound (t := t) (by omega)) _).trans ?_
  field_simp
  linarith

theorem log_band {t : ℕ} (ht : 14 ≤ t) :
    0 < 1 - bandMass t - 3 / (t:ℝ)^2 ∧
      -bandMass t - 101 / (t:ℝ)^2 ≤ log (1 - bandMass t - 3 / (t:ℝ)^2) := by
  have h₁ : (14:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by linarith
  have hs := block_small ht
  have h₂ := hs.2.trans (show 7 / (t:ℝ) ≤ 1/2 from (div_le_iff₀ hp).mpr (by linarith))
  rw [sub_sub]
  refine ⟨by linarith,le_trans ?_ (log_small_loss hs.1 h₂)⟩
  have hh := pow_le_pow_left₀ hs.1 hs.2 2
  rw [div_pow] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

def logTail (E : Mean) (t : ℕ) := log (survival E (2^t)) + primeSum (2^t) - 202 / (t:ℝ)
def blockStep (E : Mean) (t : ℕ) :=
  survival E (2^t) * (1 - bandMass t - 3/(t:ℝ)^2) ≤ survival E (2^(t+1))

theorem stable_below {F : ℕ → ℝ} (hf : ∀ᶠ t in atTop, F t ≤ F (t+1)) :
    ∃ M : ℝ, ∀ᶠ t in atTop, M ≤ F t := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp hf
  refine ⟨F u,eventually_atTop.mpr ⟨u,fun t ht => ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact ih.trans (hu t ht)

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem tail_step (h : StationaryFair E D) {t : ℕ} (ht : 14 ≤ t) (hb : blockStep E t) :
    logTail E t ≤ logTail E (t+1) := by
  obtain ⟨h₁,h₂⟩ := log_band ht
  have he := log_le_log (mul_pos (h.survival_pos _) h₁) hb
  rw [log_mul (h.survival_pos _).ne' h₁.ne'] at he
  have h₃ : primeSum (2^(t+1)) = primeSum (2^t) + bandMass t := dyadic_split _ _
  have h₄ := error_telescopes (x := (t:ℝ)) (by exact_mod_cast (by omega : 1 ≤ t))
  rw [logTail,logTail,h₃,Nat.cast_succ]
  linarith

theorem final_lower (h : StationaryFair E D) (hb : ∀ᶠ t in atTop, blockStep E t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, c / t ≤ survival E (2^t) := by
  have hs : ∀ᶠ t in atTop, logTail E t ≤ logTail E (t+1) := by
    filter_upwards [hb,eventually_ge_atTop 14] with t he ht using h.tail_step ht he
  obtain ⟨M,hM⟩ := stable_below hs
  refine ⟨exp (M-5),exp_pos _,?_⟩
  filter_upwards [hM,mertens,eventually_gt_atTop 0] with t hm hp ht
  have h₀ : (0:ℝ) < t := by positivity
  rw [← log_le_log_iff (div_pos (exp_pos _) h₀) (h.survival_pos _),
    log_div (exp_pos _).ne' h₀.ne',log_exp]
  unfold logTail at hm
  linarith [show 0 ≤ 202/(t:ℝ) by positivity]

theorem impossible (h : StationaryFair E D) (hb : ∀ᶠ t in atTop, blockStep E t) : False := by
  obtain ⟨_,hc,hl⟩ := h.final_lower hb
  exact h.no_harmonic hc hl

end StationaryFair
end
end Runs
end

/- Block -/
section
open Finset Real Filter
namespace Runs
noncomputable section

def probeFloor (t : ℕ) := (2:ℝ)^t / (t:ℝ)^7

def blockHazard (t : ℕ) (Y : ℝ) (w : Hist) :=
  ∑ q ∈ band t, if Y ≤ (countR q w:ℝ) then hazard w q else 0

def badBlock (t : ℕ) (Y : ℝ) (w : Hist) : ℝ :=
  if bandMass t + 2/(t:ℝ)^2 < blockHazard t Y w then 1 else 0

def smallLoss (t : ℕ) (Y : ℝ) (w : Hist) :=
  ∑ q ∈ band t, if (countR q w:ℝ) < Y then branch w q else 0

theorem bounded_loss (t : ℕ) (Y : ℝ) : BoundedObs (smallLoss t Y) :=
  BoundedObs.sum (band t) (fun q w => if (countR q w:ℝ) < Y then branch w q else 0)
    (fun q _ => (bounded_branch q).ite _)

theorem bounded_bad (t : ℕ) (Y : ℝ) : BoundedObs (badBlock t Y) :=
  (BoundedObs.const 1).ite (fun w => bandMass t + 2/(t:ℝ)^2 < blockHazard t Y w)

theorem reach_anti (w : Hist) : Antitone (reach w) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [reach_succ]
  exact sub_le_self _ (branch_bd w n).1

theorem block_tel (t : ℕ) (w : Hist) :
    (∑ q ∈ band t, branch w q) = reach w (2^t) - reach w (2^(t+1)) := by
  have h₁ : 2^t ≤ (2:ℕ)^(t+1) := by rw [pow_succ]; omega
  rw [band,sum_filter_of_ne, sum_Ico_eq_sub _ h₁,branches,branches]
  · ring
  · intro q _ he
    by_contra hn
    exact he (by simp [branch,hazard,hn])

theorem rate_tel (E : Mean) (t : ℕ) :
    ∑ q ∈ band t, rate E q = survival E (2^t) - survival E (2^(t+1)) := by
  unfold survival rate
  rw [← mean_sum, ← mean_sub]
  exact congrArg E (funext (block_tel t))

theorem wide_part (t : ℕ) (Y : ℝ) (w : Hist) :
    ∑ q ∈ band t, (if Y ≤ (countR q w:ℝ) then branch w q else 0) ≤
      reach w (2^t) * blockHazard t Y w := by
  rw [blockHazard,mul_sum]
  refine sum_le_sum (fun q hq => ?_)
  split
  · exact mul_le_mul_of_nonneg_right (reach_anti w (mem_band.mp hq).1) (hazard_bd w q).1
  · rw [mul_zero]

theorem block_compare (t : ℕ) (Y : ℝ) (w : Hist) :
    reach w (2^t) - reach w (2^(t+1)) ≤
      (bandMass t + 2/(t:ℝ)^2) * reach w (2^t) + badBlock t Y w + smallLoss t Y w := by
  unfold badBlock
  split
  · have hs : 0 ≤ smallLoss t Y w := sum_nonneg
      (fun q _ => ite_nonneg (branch_bd w q).1 le_rfl)
    have h₁ := mul_nonneg (add_nonneg (band_nn t)
      (by positivity : 0 ≤ 2/(t:ℝ)^2)) (reach_bd w (2^t)).1
    linarith [(reach_bd w (2^t)).2,(reach_bd w (2^(t+1))).1]
  · rename_i he
    rw [← block_tel, add_zero,mul_comm]
    refine le_trans ?_ (add_le_add_left ((wide_part t Y w).trans
      (mul_le_mul_of_nonneg_left (not_lt.mp he) (reach_bd w (2^t)).1)) _)
    rw [smallLoss,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    split_ifs <;> linarith

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem loss_single (h : StationaryFair E D) {q : ℕ} (hq : q.Prime) {Y : ℝ} (hY : 0 ≤ Y) :
    E (fun w => if (countR q w:ℝ) < Y then branch w q else 0) ≤ Y/q * rate E q := by
  refine le_trans ?_ ((h.uniform_bound hq ⌊Y⌋₊).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.floor_le hY)
      (Nat.cast_nonneg q)) (h.rate_bd q).1))
  apply h.mono ((bounded_branch q).ite _) ((bounded_branch q).ite _)
  intro w p _
  split
  · rename_i he
    rw [if_pos (Nat.le_floor he.le)]
  · exact ite_nonneg (branch_bd _ q).1 le_rfl

theorem loss_total (h : StationaryFair E D) {Y : ℝ} (hY : 0 ≤ Y) (t : ℕ) :
    E (smallLoss t Y) ≤ Y / 2^t := by
  unfold smallLoss
  rw [mean_sum]
  calc
    _ ≤ ∑ q ∈ band t, (Y / 2^t * rate E q) := by
      refine sum_le_sum fun q hq => ?_
      refine (h.loss_single (mem_band.mp hq).2.2 hY).trans ?_
      apply mul_le_mul_of_nonneg_right _ (h.rate_bd q).1
      exact div_le_div_of_nonneg_left hY (by positivity) (by exact_mod_cast (mem_band.mp hq).1)
    _ ≤ _ := by
      rw [← mul_sum,rate_tel]
      apply mul_le_of_le_one_right (by positivity)
      exact (sub_le_self _ (h.survival_bd _).1).trans (h.survival_bd _).2

theorem block_bound (h : StationaryFair E D) (t : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    survival E (2^t) - survival E (2^(t+1)) ≤
      (bandMass t + 2/(t:ℝ)^2) * survival E (2^t) + E (badBlock t Y) + Y / 2^t := by
  have he := h.mono ((bounded_reach (2^t)).sub (bounded_reach (2^(t+1))))
    ((((BoundedObs.const _).mul (bounded_reach (2^t))).add (bounded_bad t Y)).add (bounded_loss t Y))
    (fun w p _ => block_compare t Y (p::w))
  rw [mean_sub,mean_add,mean_add,mean_mul] at he
  exact he.trans (add_le_add_right (h.loss_total hY t) _)

theorem no_concentration (h : StationaryFair E D)
    (hbad : ∀ᶠ t : ℕ in atTop, E (badBlock t (probeFloor t)) ≤ 1 / (t:ℝ)^7) : False := by
  apply h.impossible
  filter_upwards [hbad,h.absorb_small,eventually_gt_atTop 0] with t hb he ht
  have hY : 0 ≤ probeFloor t := by unfold probeFloor; positivity
  have hi : probeFloor t / (2:ℝ)^t = 1 / (t:ℝ)^7 := by
    unfold probeFloor
    field_simp
  have hs := h.block_bound t hY
  rw [hi] at hs
  unfold blockStep
  simp only [div_eq_mul_inv] at hb he hs ⊢
  linarith

end StationaryFair
end
end Runs
end

/- Smooth -/
section
open Finset
namespace Runs
noncomputable section

/-- Vanishing sums on every integer interval of a specified length. -/
def Cancels (R : ℕ) (f : ℤ → ℝ) := ∀ z : ℤ, ∑ i ∈ range R, f (z+i) = 0

def slide (N : ℕ) (f : ℤ → ℝ) (z : ℤ) := (∑ i ∈ range N, f (z+i)) / (N:ℝ)

def smooth (N : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0,f => f
  | m+1,f => slide N (smooth N m f)

theorem Cancels.rem {R : ℕ} {f : ℤ → ℝ} (hf : Cancels R f) (hR : 0 < R)
    {u : ℝ} (hu : 0 ≤ u) (hb : ∀ z, |f z| ≤ u) (N : ℕ) (z : ℤ) :
    |∑ i ∈ range N, f (z+i)| ≤ R * u := by
  induction N using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hl : n < R
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (fun (i : ℕ) _ => hb (z+i))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) hu
    · have hn : n = R + (n-R) := by omega
      calc
        _ = |∑ i ∈ range (n-R), f (z+R+i)| := by
          conv_lhs => rw [hn,sum_range_add,hf z,zero_add]
          simp only [Nat.cast_add,add_assoc]
        _ ≤ _ := ih (n-R) (by omega) (z+R)

theorem Cancels.slide {R : ℕ} {f : ℤ → ℝ} (hf : Cancels R f) (N : ℕ) :
    Cancels R (Runs.slide N f) := by
  intro z
  unfold Runs.slide
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  have h : ∀ j : ℕ, ∑ i ∈ range R, f (z+i+j) = 0 := by
    intro j
    simpa only [add_right_comm z (j:ℤ)] using hf (z+j)
  simp [h]

theorem smooth_cancel {R : ℕ} {f : ℤ → ℝ} (hf : Cancels R f) {N : ℕ}
    (_hN : 0 < N) (hR : 0 < R) {u : ℝ} (hu : 0 ≤ u) (hb : ∀ z, |f z| ≤ u) (m : ℕ) :
    Cancels R (smooth N m f) ∧ ∀ z, |smooth N m f z| ≤ (R / (N:ℝ))^m * u := by
  induction m with
  | zero => simpa [smooth] using And.intro hf hb
  | succ m ih =>
    refine ⟨ih.1.slide N, fun z => ?_⟩
    rw [smooth,slide,abs_div,show |(N:ℝ)| = (N:ℝ) by simp]
    exact (div_le_div_of_nonneg_right (ih.1.rem hR (by positivity) ih.2 N z)
      (Nat.cast_nonneg _)).trans (le_of_eq (by rw [pow_succ];ring))

theorem smooth_bounded {N : ℕ} (hN : 0 < N) {f : ℤ → ℝ} {u : ℝ}
    (hb : ∀ z, |f z| ≤ u) (m : ℕ) (z : ℤ) : |smooth N m f z| ≤ u := by
  induction m generalizing z with
  | zero => exact hb z
  | succ m ih =>
    rw [smooth,slide,abs_div,show |(N:ℝ)| = (N:ℝ) by simp,div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun (i : ℕ) _ => ih (z+i))).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem smooth_nn {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z) (N m : ℕ) (z : ℤ) :
    0 ≤ smooth N m f z := by
  induction m generalizing z with
  | zero => exact hf z
  | succ m ih => exact div_nonneg (sum_nonneg (fun _ _ => ih _)) (Nat.cast_nonneg _)

theorem smooth_sum {ι : Type} (N m : ℕ) (S : Finset ι) (f : ι → ℤ → ℝ) (z : ℤ) :
    smooth N m (fun x => ∑ i ∈ S, f i x) z = ∑ i ∈ S, smooth N m (f i) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    simp only [smooth,slide,ih,div_eq_mul_inv]
    rw [sum_comm,sum_mul]

end
end Runs
end

/- Cover -/
section
open Finset
namespace Runs
noncomputable section

theorem sum_embed {ι κ : Type} {S : Finset ι} {T : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (hg : ∀ j ∈ T, 0 ≤ g j) (F : ι → κ) (hF : Set.InjOn F S)
    (hmem : ∀ i ∈ S, F i ∈ T) (h : ∀ i ∈ S, f i ≤ g (F i)) :
    ∑ i ∈ S, f i ≤ ∑ j ∈ T, g j := by
  classical
  have hs : S.image F ⊆ T := image_subset_iff.mpr hmem
  refine (sum_le_sum h).trans ?_
  rw [← sum_image hF]
  exact sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => hg j hj)

theorem cover_one {N : ℕ} (hN : 0 < N) {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z) (a b : ℤ) :
    ∑ z ∈ Ico a b, f z ≤ ∑ z ∈ Ico (a-N) b, slide N f z := by
  simp only [slide,div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ)<N),sum_comm]
  have he (c : ℝ) : c * N = ∑ _ ∈ range N, c := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  refine sum_embed (fun z _ => hf _) (fun z => z-i) (fun _ _ _ _ he => by simpa using he) ?_ ?_
  · intro z hz
    rw [mem_Ico] at hz ⊢
    omega
  · intro z _
    simp

theorem cover_sum {N : ℕ} (hN : 0 < N) {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a b : ℤ) (m : ℕ) :
    ∑ z ∈ Ico a b, f z ≤ ∑ z ∈ Ico (a-m*N) b, smooth N m f z := by
  induction m with
  | zero => simp [smooth]
  | succ m ih =>
    refine ih.trans ?_
    have he : a - (↑(m+1):ℤ)*N = a - (m:ℤ)*N - N := by push_cast; ring
    rw [he,smooth]
    exact cover_one hN (smooth_nn hf N m) _ _

theorem smooth_upper {N m : ℕ} (hN : 0 < N) {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z)
    {u : ℝ} (h : ∀ z, smooth N m f z ≤ u) :
    ∑ i ∈ range N, f ↑i ≤ (m+1:ℝ)*N*u := by
  calc
    _ ≤ ∑ z ∈ Ico 0 (N:ℤ), f z := by
      refine sum_embed (fun z _ => hf z) (fun i => i) (fun _ _ _ _ he => by simpa using he) ?_ (fun i _ => le_rfl)
      intro i hi
      have := mem_range.mp hi
      rw [mem_Ico]
      omega
    _ ≤ _ := by
      refine (cover_sum hN hf _ _ m).trans ((sum_le_sum fun z _ => h z).trans ?_)
      have he : ((N:ℤ) - (0 - m*N)).toNat = (m+1)*N := by
        rw [show (N:ℤ) - (0 - m*N) = ↑((m+1)*N) by push_cast;ring]
        exact Int.toNat_natCast _
      rw [sum_const,Int.card_Ico,he,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem smooth_markov {A : Finset ℕ} {N m k : ℕ} (hA : A ⊆ range N) (hN : 0 < N)
    {c u : ℝ} (hc : 0 ≤ c) {f : ℤ → ℝ} (hf : ∀ i ∈ A, c ≤ f ↑i)
    (h : ∀ z, smooth N m (fun x => (f x)^(2*k)) z ≤ u) :
    A.card * c^(2*k) ≤ (m+1:ℝ)*N*u := by
  have h₀ (z : ℤ) : 0 ≤ (f z)^(2*k) := by rw [pow_mul];positivity
  refine le_trans ?_ (smooth_upper hN h₀ h)
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun i hi => pow_le_pow_left₀ hc (hf i hi) _)).trans
    (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => h₀ _))

end
end Runs
end

/- Periodic -/
section
open Finset
namespace Runs
noncomputable section

def res (q : ℕ) (z : ℤ) : ℕ := (z % (q:ℤ)).toNat

theorem res_nat (q z : ℕ) : res q z = z % q := by
  rw [res, ← Int.natCast_emod,Int.toNat_natCast]

theorem res_lt {q : ℕ} (hq : 0 < q) (z : ℤ) : res q z < q := by
  have hp := Int.emod_lt_of_pos z (by exact_mod_cast hq : (0:ℤ)<q)
  unfold res
  omega

theorem res_add {q P : ℕ} (hd : q ∣ P) (z : ℤ) : res q (z+P) = res q z := by
  obtain ⟨b,rfl⟩ := hd
  rw [res,res, Nat.cast_mul,Int.add_mul_emod_self_left]

theorem res_shift {q : ℕ} (hq : 0 < q) (z : ℤ) (x : ℕ) :
    res q (z+x) = (res q z + x) % q := by
  have hu : 0 ≤ z % (q:ℤ) := Int.emod_nonneg _ (by omega)
  rw [← res_nat, Nat.cast_add]
  unfold res
  rw [Int.toNat_of_nonneg hu,Int.emod_add_emod]

theorem permute_res {q P : ℕ} (hq : 0 < q) (hp : q.Coprime P) (z : ℤ) (F : ℕ → ℝ) :
    ∑ j ∈ range q, F (res q (z+↑(P*j))) = ∑ j ∈ range q, F j := by
  let u := fun j : ℕ => res q (z+↑(P*j))
  have hi : Set.InjOn u (range q) := by
    intro a ha b hb he
    simp only [u,res_shift hq] at he
    have h : res q z + P*a ≡ res q z + P*b [MOD q] := he
    exact (Nat.ModEq.cancel_left_of_coprime hp
      (Nat.ModEq.add_left_cancel' _ h)).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have he : (range q).image u = range q := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun j _ => mem_range.mpr (res_lt hq _))
    · rw [card_image_of_injOn hi]
  exact (sum_image (f := F) hi).symm.trans (congrArg (fun S => ∑ i ∈ S, F i) he)

theorem sum_blocks (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*n), f i = ∑ i ∈ range m, ∑ j ∈ range n, f (n*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih,sum_range_succ, mul_comm m n]

theorem interleaved {q P : ℕ} (hq : 0 < q) (hp : q.Coprime P) {f : ℕ → ℝ}
    (hf : ∑ r ∈ range q, f r = 0) {g : ℤ → ℝ} (hg : ∀ z : ℤ, g (z+P) = g z) :
    Cancels (q*P) (fun z => f (res q z) * g z) := by
  have hg' (z : ℤ) (i : ℕ) : g (z+↑(P*i)) = g z := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,Nat.cast_add,← add_assoc,hg,ih]
  intro z
  rw [sum_blocks,sum_comm]
  refine sum_eq_zero (fun j _ => ?_)
  have h (i : ℕ) : z+↑(P*i+j) = z+j+↑(P*i) := by
    rw [Nat.cast_add];ring
  simp only [h,hg']
  rw [← sum_mul,permute_res hq hp, hf,zero_mul]

end
end Runs
end

/- Tuples -/
section
open Finset
open scoped Classical
namespace Runs
noncomputable section

def Single {ι : Type} {n : ℕ} (v : Fin n → ι) :=
  ∃ i, ∀ j, j ≠ i → v j ≠ v i

theorem repeated_range {ι : Type} [DecidableEq ι] {k : ℕ} {v : Fin (2*k) → ι} (h : ¬ Single v) :
    (univ.image v).card ≤ k := by
  have hf (y : ι) (hy : y ∈ univ.image v) :
      2 ≤ (univ.filter (fun i => v i = y)).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have he : ∃ j, j ≠ i ∧ v j = v i := by
      by_contra! h'
      exact h ⟨i,h'⟩
    obtain ⟨j,hj,he⟩ := he
    exact one_lt_card.mpr ⟨j,by simp [he],i,by simp,hj⟩
  have hs := sum_le_sum hf
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at hs
  have hu := hs.trans (card_filter_le _ _)
  rw [card_univ,Fintype.card_fin] at hu
  omega

theorem tuple_factor {ι : Type} [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    {v : Fin (2*k) → ι} (h : (univ.image v).card ≤ k) :
    ∃ a : Fin k → ι, ∃ b : Fin (2*k) → Fin k, v = a ∘ b := by
  let S := univ.image v
  let w := fun i => (⟨v i,mem_image_of_mem v (mem_univ i)⟩ : S)
  have hc : Fintype.card S ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have : Nonempty S := ⟨w ⟨0,by omega⟩⟩
  refine ⟨fun i => (Function.invFun e i).val,fun i => e (w i),?_⟩
  funext i
  simp only [Function.comp_apply,Function.leftInverse_invFun e.injective (w i)]
  rfl

theorem tuple_count (ι : Type) [Fintype ι] {k : ℕ} (hk : 0 < k) :
    (univ.filter (fun v : Fin (2*k) → ι => ¬ Single v)).card ≤
      (Fintype.card ι)^k * k^(2*k) := by
  let F := fun c : (Fin k → ι) × (Fin (2*k) → Fin k) => c.1 ∘ c.2
  have he : univ.filter (fun v : Fin (2*k) → ι => ¬ Single v) ⊆ univ.image F := by
    intro v hv
    obtain ⟨a,b,h⟩ := tuple_factor hk (repeated_range (mem_filter.mp hv).2)
    exact mem_image.mpr ⟨(a,b),mem_univ _,h.symm⟩
  refine (card_le_card he).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem power_as_tuples {ι : Type} [Fintype ι] (n : ℕ) (f : ι → ℝ) :
    (∑ i, f i)^n = ∑ v : Fin n → ι, ∏ j, f (v j) := by
  simpa using (Fintype.prod_sum (fun (_ : Fin n) (j : ι) => f j))

def tupleValue {S : Finset ℕ} {n : ℕ} (f : S → ℕ → ℝ) (v : Fin n → S) (z : ℤ) :=
  ∏ j, f (v j) (res (v j) z)

theorem tuple_cancel {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {n : ℕ} {v : Fin n → S}
    (hs : Single v) {f : S → ℕ → ℝ} (hf : ∀ q : S, ∑ i ∈ range q.val, f q i = 0) :
    Cancels (∏ j, (v j:ℕ)) (tupleValue f v) := by
  obtain ⟨i,hi⟩ := hs
  let P := ∏ j ∈ univ.erase i, (v j:ℕ)
  have hP : (v i:ℕ).Coprime P := by
    refine Nat.Coprime.prod_right (fun j hj => ?_)
    apply (Nat.coprime_primes (hp _ (v i).property) (hp _ (v j).property)).mpr
    exact fun he => hi j (mem_erase.mp hj).1 (Subtype.ext he.symm)
  let g := fun z : ℤ => ∏ j ∈ univ.erase i, f (v j) (res (v j) z)
  have hg (z : ℤ) : g (z+P) = g z := by
    refine prod_congr rfl (fun j hj => ?_)
    rw [res_add (dvd_prod_of_mem (fun l => (v l:ℕ)) hj)]
  have ht : tupleValue f v = (fun z => f (v i) (res (v i) z) * g z) := by
    funext z
    exact (mul_prod_erase _ (fun j => f (v j) (res (v j) z)) (mem_univ i)).symm
  rw [ht, ← mul_prod_erase _ (fun j => (v j:ℕ)) (mem_univ i)]
  exact interleaved (hp _ (v i).property).pos hP (hf (v i)) hg

theorem tuple_abs {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {n : ℕ} (v : Fin n → S)
    {f : S → ℕ → ℝ} {u : ℝ} (hf : ∀ q : S, ∀ i < q.val, |f q i| ≤ u) (z : ℤ) :
    |tupleValue f v z| ≤ u^n := by
  rw [tupleValue,abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _)
    (fun j _ => hf (v j) _ (res_lt (hp _ (v j).property).pos _))).trans ?_
  simp

end
end Runs
end

/- Moment -/
section
open Finset
open scoped Classical
namespace Runs
noncomputable section

theorem single_bound {S : Finset ℕ} {m n N : ℕ} {v : Fin n → S}
    {Q u : ℝ} (hp : ∀ p ∈ S, p.Prime) (hQ : ∀ p ∈ S, (p:ℝ) ≤ Q)
    {f : S → ℕ → ℝ} (hs : Single v) (hN : 0 < N) (hu : 0 ≤ u)
    (hf : ∀ q : S, ∀ i < q.val, |f q i| ≤ u)
    (hz : ∀ q : S, ∑ i ∈ range q.val, f q i = 0) (z : ℤ) :
    smooth N m (tupleValue f v) z ≤ (Q^n / (N:ℝ))^m * u^n := by
  have hR : 0 < ∏ j, (v j:ℕ) := prod_pos (fun j _ => (hp _ (v j).property).pos)
  have hr : (↑(∏ j, (v j:ℕ)):ℝ) ≤ Q^n := by
    rw [Nat.cast_prod]
    refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hQ _ (v j).property)).trans ?_
    simp
  have hC := tuple_cancel hp hs hz
  have hm := (smooth_cancel hC hN hR (by positivity) (tuple_abs hp v hf) m).2 z
  exact (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)) _) (by positivity)))

theorem even_moment {S : Finset ℕ} {m k N : ℕ} {Q u : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hp : ∀ p ∈ S, p.Prime)
    (hQ : ∀ p ∈ S, (p:ℝ) ≤ Q) (hu : 0 ≤ u)
    {f : S → ℕ → ℝ} (hf : ∀ q : S, ∀ i < q.val, |f q i| ≤ u)
    (hz : ∀ q : S, ∑ i ∈ range q.val, f q i = 0) (z : ℤ) :
    smooth N m (fun x => (∑ q : S, f q (res q x))^(2*k)) z ≤
      ((S.card:ℝ)^k * (k:ℝ)^(2*k) + (S.card:ℝ)^(2*k) * (Q^(2*k)/(N:ℝ))^m) * u^(2*k) := by
  let T := Fin (2*k) → S
  have he : (fun x => (∑ q : S, f q (res q x))^(2*k)) =
      (fun x => ∑ v : T, tupleValue f v x) := funext (fun _ => power_as_tuples _ _)
  rw [he,smooth_sum,← sum_filter_add_sum_filter_not univ Single,add_mul,add_comm]
  apply add_le_add
  · refine le_trans (sum_le_sum fun v _ => (le_abs_self _).trans
      (smooth_bounded hN (tuple_abs hp v hf) m z)) ?_
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := tuple_count (↥S) hk
    rw [Fintype.card_coe] at ht
    exact_mod_cast ht
  · refine le_trans (sum_le_sum fun v hv =>
      single_bound hp hQ (mem_filter.mp hv).2 hN hu hf hz z) ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by rw [pow_mul];positivity)
    have ht : (univ.filter (Single (ι := ↥S) (n := 2*k))).card ≤ S.card^(2*k) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    exact_mod_cast ht

end
end Runs
end

/- RawMoment -/
section
open Finset
namespace Runs
noncomputable section

theorem band_count (t : ℕ) : (↑(band t).card : ℝ) ≤ 2^t := by
  have h : (band t).card ≤ 2^t := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico,pow_succ]
    omega
  exact_mod_cast h

theorem band_upper {q t : ℕ} (h : q ∈ band t) : (q:ℝ) ≤ 2 * 2^t := by
  rw [mul_comm,← pow_succ]
  exact_mod_cast (mem_band.mp h).2.1.le

theorem band_moment {t k N m : ℕ} {u : ℝ} (hk : 0 < k) (hn : 0 < N) (hu : 0 ≤ u)
    {f : band t → ℕ → ℝ} (hf : ∀ q : band t, ∀ i < q.val, |f q i| ≤ u)
    (hz : ∀ q : band t, ∑ i ∈ range q.val, f q i = 0)
    (hR : ((2*2^t)^(2*k)/(N:ℝ))^m ≤ 1 / N) (hB : ((2:ℝ)^t)^(2*k) ≤ N) (z : ℤ) :
    smooth N m (fun x => (∑ q : band t, f q (res q x))^(2*k)) z ≤
      2 * ((2:ℝ)^t)^k * (k:ℝ)^(2*k) * u^(2*k) := by
  refine (even_moment (m := m) hk hn (fun _ h => (mem_band.mp h).2.2)
    (fun _ h => band_upper h) hu hf hz z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) (band_count t) k
  have h₁ := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (k:ℝ)^(2*k))
  have h₂ := mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) (band_count t) (2*k)).trans hB)
    hR (by positivity) (Nat.cast_nonneg _)
  rw [mul_one_div,div_self (by positivity)] at h₂
  have h₃ : (1:ℝ) ≤ ((2:ℝ)^t)^k * (k:ℝ)^(2*k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ k))
  linarith

theorem moment_cancel_factor {k N m : ℕ} {Q t x : ℝ}
    (hQ : 0 < Q) (ht : 0 < t)
    (h : x * (1/t^2)^(2*k) ≤ (m+1:ℝ)*N*(2*Q^k*(k:ℝ)^(2*k)*(t^7/Q)^(2*k))) :
    x ≤ 2*(m+1:ℝ)*N*((k:ℝ)*t^9)^(2*k)/Q^k := by
  refine ((le_div_iff₀ (by positivity)).mpr h).trans (le_of_eq ?_)
  simp only [mul_pow,div_pow,one_pow, pow_mul' Q 2 k, pow_right_comm t 7 (2*k),
    pow_right_comm t 2 (2*k),pow_right_comm t 9 (2*k)]
  field_simp

theorem moment_count {t k N m : ℕ} (hk : 0 < k) (ht : 0 < t) (hn : 0 < N)
    {A : Finset ℕ} (ha : A ⊆ range N) {f : band t → ℕ → ℝ}
    (hf : ∀ q : band t, ∀ i < q.val, |f q i| ≤ (t:ℝ)^7/2^t)
    (hz : ∀ q : band t, ∑ i ∈ range q.val, f q i = 0)
    (hR : ((2*2^t)^(2*k)/(N:ℝ))^m ≤ 1 / N) (hB : ((2:ℝ)^t)^(2*k) ≤ N)
    (he : ∀ a ∈ A, 1/(t:ℝ)^2 ≤ ∑ q : band t, f q (a % q)) :
    (A.card:ℝ) ≤ 2*(m+1:ℝ)*N*((k:ℝ)*t^9)^(2*k)/((2:ℝ)^t)^k := by
  refine moment_cancel_factor (by positivity) (by positivity) ?_
  refine smooth_markov ha hn (by positivity) ?_ (band_moment hk hn (by positivity) hf hz hR hB)
  intro i hi
  simpa only [res_nat] using he i hi

end
end Runs
end

/- Optimize -/
section
open Finset Real Filter
namespace Runs
noncomputable section

theorem choose_moment {L U δ : ℝ} (hL : 1 ≤ L) (hU : 0 < U)
    (hd : 0 < δ) (hd' : δ < 1/12) (hs : L ≤ δ*U) :
    ∃ k : ℕ, 0 < k ∧ (1/2 - 3*δ)*U ≤ k*L ∧ k*L ≤ (1/2 - 2*δ)*U := by
  have h₀ : 0 < L := by linarith
  let x := (1/2 - 2*δ)*U / L
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hU.le) h₀.le
  have hu := (le_div_iff₀ h₀).mp (Nat.floor_le hx)
  have hl := (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one x)
  have hlo : (1/2 - 3*δ)*U ≤ (⌊x⌋₊:ℝ)*L := by linarith only [hl,hs]
  refine ⟨⌊x⌋₊,?_,hlo,hu⟩
  have hpos : 0 < (1/2 - 3*δ)*U := mul_pos (by linarith) hU
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at hlo
  exact hpos.not_ge hlo

theorem moment_scale {L U δ : ℝ} {k : ℕ} (hd : 0 < δ) (hU : 0 < U)
    (hk : k*L ≤ (1/2 - 2*δ)*U) (hs : log 2 ≤ δ*L) :
    2*(k:ℝ)*L ≤ U ∧ 2*(k:ℝ)*(log 2+L) ≤ (1-δ)*U := by
  have ha : 2*(k:ℝ)*L ≤ U := by linarith [mul_pos hd hU]
  refine ⟨ha,?_⟩
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(k:ℝ) by positivity)
  linarith only [hk,he,mul_le_mul_of_nonneg_left ha hd.le,mul_pos hd hU]

theorem smooth_decay {k m N : ℕ} {Q δ : ℝ} (hQ : 0 < Q) (hN : 0 < N)
    (hm : 1 ≤ m*δ) (hk : 2*(k:ℝ)*(log 2+log Q) ≤ (1-δ)*log N) :
    ((2*Q)^(2*k)/(N:ℝ))^m ≤ 1 / N := by
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) hQ.ne',
    log_div (by positivity) (by positivity),log_one]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hm (log_natCast_nonneg N)]

theorem moment_log {k t N m : ℕ} {Q : ℝ} (hQ : 0 < Q) (hN : 0 < N)
    (hk : 0 < k) (ht : 0 < t) :
    log (2*(m+1:ℝ)*N*((k:ℝ)*t^9)^(2*k)/Q^k) =
      log (2*(m+1:ℝ)) + log N + 2*(k:ℝ)*(log k + 9*log t) - k*log Q := by
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (x := (k:ℝ)) (by positivity) (by positivity),log_pow]
  push_cast
  rfl

theorem log_size {U L δ : ℝ} {k t m : ℕ} (hk : 0 < k) (hL : 1 ≤ L) (hd : 0 < δ)
    (ha : (1/2-3*δ)*U ≤ k*L) (hb : 2*k*L ≤ U)
    (hc : log (2*(m+1:ℝ)) ≤ δ*U) (he : log U + 9*log t ≤ δ*L) :
    log (2*(m+1:ℝ)) + U + 2*(k:ℝ)*(log k + 9*log t) - k*L ≤ (1/2+5*δ)*U := by
  have h₁ : (k:ℝ) ≤ U := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ := log_le_log (by positivity) h₁
  have h₃ : log k + 9 * log t ≤ δ*L := by linarith only [h₂,he]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*(k:ℝ)),ha,hc,
    mul_le_mul_of_nonneg_left hb hd.le]

structure MomentSize (δ : ℝ) (m t N : ℕ) : Prop where
  tpos : 0 < t
  npos : 0 < N
  L : 1 ≤ log ((2:ℝ)^t)
  U : 0 < log N
  lo : log ((2:ℝ)^t) ≤ δ * log N
  slow : log 2 ≤ δ * log ((2:ℝ)^t)
  hi : log (log N) + 9*log t ≤ δ * log ((2:ℝ)^t)
  room : log (2*(m+1:ℝ)) ≤ δ * log N

theorem exceptional_card {δ : ℝ} (hd : 0 < δ) (h : δ < 1/12)
    {t m N : ℕ} (hm : 1 ≤ m*δ) (hr : MomentSize δ m t N)
    {f : band t → ℕ → ℝ} (hf : ∀ q : band t, ∀ i < q.val, |f q i| ≤ (t:ℝ)^7/2^t)
    (hz : ∀ q : band t, ∑ i ∈ range q.val, f q i = 0)
    {A : Finset ℕ} (ha : A ⊆ range N)
    (he : ∀ a ∈ A, 1/(t:ℝ)^2 ≤ ∑ q : band t, f q (a % q)) :
    A.card ≤ exp ((1/2+5*δ) * log N) := by
  obtain ⟨k,hk,hl,hu⟩ := choose_moment hr.L hr.U hd h hr.lo
  obtain ⟨hc,hc'⟩ := moment_scale hd hr.U hu hr.slow
  have hR := smooth_decay (by positivity) hr.npos hm hc'
  have hn := hr.npos
  have ht := hr.tpos
  have hB : ((2:ℝ)^t)^(2*k) ≤ N := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    push_cast
    exact hc
  refine (moment_count hk ht hn ha hf hz hR hB he).trans ?_
  rw [← log_le_iff_le_exp (by positivity),moment_log (by positivity) hn hk ht]
  exact log_size hk hr.L hd hl hc hr.room hr.hi

end
end Runs
end

/- BandSize -/
section
open Finset Real Filter
namespace Runs
noncomputable section

theorem log_two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_small_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, log t ≤ c * t := by
  have he := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually_lt_const hc,eventually_gt_atTop 0] with t ht hu
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < t)).mp ht).le

theorem moment_ready {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, (t:ℝ)^2 ≤ log N →
      log (log N) ≤ δ*log ((2:ℝ)^t)/2 → MomentSize δ m t N := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  filter_upwards [log_small_linear (show 0 < δ/36 by positivity),
    eventually_ge_atTop 2,hu.eventually (eventually_ge_atTop 2),
    hu.eventually (eventually_ge_atTop (log (2*(m+1:ℝ))))] with t hs ht h₁ h₂
  intro N hN he
  have h₃ : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₄ : (t:ℝ) ≤ log N := by nlinarith
  have h₅ : 0 < log N := by linarith
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at h₅
    exact lt_irrefl _ h₅
  obtain ⟨ha,hb⟩ := log_two_bounds
  have hl : (t:ℝ)/2 ≤ log ((2:ℝ)^t) := by rw [log_pow]; nlinarith
  have hh : log ((2:ℝ)^t) ≤ t := by rw [log_pow]; nlinarith
  have hd' := mul_le_mul_of_nonneg_left hl hd.le
  refine ⟨by omega,hn,by linarith,h₅,?_,by linarith,by linarith,?_⟩
  · have hv := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)
    have hw : (t:ℝ) ≤ δ*t^2 := by nlinarith
    exact hh.trans (hw.trans (mul_le_mul_of_nonneg_left hN hd.le))
  · exact h₂.trans (mul_le_mul_of_nonneg_left h₄ hd.le)

end
end Runs
end

/- Probe -/
section
open Finset Real Filter
namespace Runs
noncomputable section

def probeTerm (t : ℕ) (w : Hist) (q r : ℕ) : ℝ :=
  if probeFloor t ≤ (countR q w:ℝ) ∧ r ∈ possible q w then (countR q w:ℝ)⁻¹ else 0

def probe (t : ℕ) (w : Hist) (C : ℕ) : ℝ := ∑ q ∈ band t, probeTerm t w q (C%q)

def probeCenter (t : ℕ) (w : Hist) (q r : ℕ) : ℝ :=
  probeTerm t w q r - (if probeFloor t ≤ (countR q w:ℝ) then 1/(q:ℝ) else 0)

def exceptional (t N : ℕ) (w : Hist) :=
  (range N).filter (fun C => bandMass t + 1/(t:ℝ)^2 < probe t w C)

theorem probe_pos {t : ℕ} (ht : 0 < t) : 0 < probeFloor t := by
  unfold probeFloor
  positivity

theorem term_nn (t : ℕ) (w : Hist) (q r : ℕ) : 0 ≤ probeTerm t w q r :=
  ite_nonneg (by positivity) le_rfl

theorem probe_nn (t : ℕ) (w : Hist) (C : ℕ) : 0 ≤ probe t w C :=
  sum_nonneg (fun _ _ => term_nn _ _ _ _)

theorem term_bound {t : ℕ} (ht : 0 < t) (w : Hist) (q r : ℕ) :
    probeTerm t w q r ≤ (t:ℝ)^7/2^t := by
  rw [← inv_div,← probeFloor]
  unfold probeTerm
  split
  · rename_i h
    exact inv_anti₀ (probe_pos ht) h.1
  · exact inv_nonneg.mpr (probe_pos ht).le

theorem centered_zero {t q : ℕ} (ht : 0<t) (hq : q ∈ band t) (w : Hist) :
    ∑ r ∈ range q, probeCenter t w q r = 0 := by
  by_cases h : probeFloor t ≤ (countR q w:ℝ)
  · have hp : (0:ℝ) < q := by exact_mod_cast (mem_band.mp hq).2.2.pos
    have hd := (probe_pos ht).trans_le h
    have he : (range q).filter (· ∈ possible q w) = possible q w := by
      ext r
      rw [mem_filter]
      exact and_iff_right_of_imp (fun hu => possible_sub q w hu)
    simp only [probeCenter,probeTerm,h, true_and,if_true]
    rw [sum_sub_distrib,← sum_filter,he,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul,← countR,mul_inv_cancel₀ hd.ne',one_div,
      mul_inv_cancel₀ hp.ne',sub_self]
  · simp [probeCenter,probeTerm,h]

theorem centered_abs {t q : ℕ} (ht : 0<t) (hq : q ∈ band t) (w : Hist) (r : ℕ) :
    |probeCenter t w q r| ≤ (t:ℝ)^7/2^t := by
  have hl : 1 / (q:ℝ) ≤ (t:ℝ)^7/2^t :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity : (0:ℝ)<2^t)
      (by exact_mod_cast (mem_band.mp hq).1 : (2:ℝ)^t ≤ q)).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ t by
        exact_mod_cast (show 1 ≤ t from ht))) (by positivity))
  unfold probeCenter
  have hu := term_bound ht w q r
  have h₀ := term_nn t w q r
  have hn : 0 ≤ 1/(q:ℝ) := by positivity
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered_lower (t : ℕ) (w : Hist) (C : ℕ) :
    probe t w C - bandMass t ≤ ∑ q : band t, probeCenter t w q (C % q) := by
  have he := sum_attach (band t) (fun q => probeCenter t w q (C % q))
  rw [attach_eq_univ] at he
  rw [he,probe,bandMass,← sum_sub_distrib]
  refine sum_le_sum fun q _ => sub_le_sub_left ?_ _
  split
  · exact le_rfl
  · positivity

theorem probe_estimate {δ : ℝ} (hd : 0 < δ) (h : δ < 1/12) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, (t:ℝ)^2 ≤ log N →
      log (log N) ≤ δ*log ((2:ℝ)^t)/2 → ∀ w : Hist,
        ((exceptional t N w).card:ℝ) ≤ exp ((1/2+5*δ) * log N) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  filter_upwards [moment_ready hd m] with t hr
  intro N hl hu w
  have hs := hr N hl hu
  let f := fun (q : band t) => probeCenter t w q
  refine exceptional_card (f := f) hd h ((div_lt_iff₀ hd).mp hm).le hs
    (fun q i _ => centered_abs hs.tpos q.property w i)
    (fun q => centered_zero hs.tpos q.property w) (filter_subset _ _) ?_
  intro C hC
  refine le_trans ?_ (centered_lower t w C)
  have he := (mem_filter.mp hC).2
  linarith

end
end Runs
end

/- Word -/
section
open OMA.S_oeis_a276770 Finset Real
namespace Runs
noncomputable section

/-- Words are chronological. Histories put the latest letter first. -/
def recent (v h : Hist) := v.reverse ++ h

def Legal (v : Hist) := ∃ h : Hist, Good (recent v h)

def offset : Hist → ℕ
  | [] => 0
  | p::v => p * (p + offset v)

def wordLog (v : Hist) := (v.map (fun p : ℕ => log p)).sum

def peak : Hist → ℝ
  | [] => 0
  | p::v => max (log p) (peak v)

theorem recent_cons (p : ℕ) (v h : Hist) : recent (p::v) h = recent v (p::h) := by
  simp [recent]

theorem Ready.word {v h : Hist} {b : ℕ} (he : Ready (recent v h) b) :
    ∃ a, Ready h a ∧ a + offset v = v.prod*b := by
  induction v generalizing h with
  | nil => exact ⟨b,he,by simp [offset]⟩
  | cons p v ih =>
    rw [recent_cons] at he
    obtain ⟨a,ha,h₁⟩ := ih he
    obtain ⟨x,hx,_,rfl,rfl⟩ := ha.undo
    refine ⟨x,hx,?_⟩
    rw [List.prod_cons,mul_assoc,← h₁,offset,step]
    have hi := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    rw [mul_add,mul_add,mul_add,hi]
    ring

theorem Good.before {v h : Hist} (hw : Good (recent v h)) : Good h := by
  obtain ⟨_,hx⟩ := hw
  obtain ⟨_,ha,_⟩ := hx.word
  exact ⟨_,ha⟩

theorem Legal.tail {v : Hist} {p : ℕ} (hw : Legal (p::v)) : Legal v := by
  obtain ⟨h,hh⟩ := hw
  exact ⟨p::h,by rwa [recent_cons] at hh⟩

theorem Legal.prime {v : Hist} (hv : Legal v) {q : ℕ} (hq : q ∈ v) : q.Prime := by
  induction v with
  | nil => simp at hq
  | cons p v ih =>
    rcases List.mem_cons.mp hq with rfl|hl
    · obtain ⟨_,h⟩ := hv
      rw [recent_cons] at h
      exact h.before.cons.1
    · exact ih hv.tail hl

theorem Legal.minimal {p q : ℕ} {v : Hist} (hw : Legal (p::v)) (hq : q ∈ v)
    (hd : q ∣ offset (p::v)) : p ≤ q := by
  have hp := hw.tail.prime hq
  obtain ⟨h,b,hb⟩ := hw
  rw [recent_cons] at hb
  obtain ⟨a,ha,h₁⟩ := hb.word
  obtain ⟨x,hx,_,rfl,rfl⟩ := ha.undo
  apply Nat.minFac_le_of_dvd hp.two_le
  apply (Nat.dvd_add_iff_left hd).mpr
  have hi : x + offset (x.minFac::v) = x.minFac * (v.prod*b) := by
    rw [← h₁,offset,step,mul_add,mul_add,mul_add,Nat.mul_div_cancel' (Nat.minFac_dvd x)]
    ring
  rw [hi]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (List.dvd_prod hq) b) _

theorem Legal.offset_pos {p : ℕ} {v : Hist} (hw : Legal (p::v)) : 0 < offset (p::v) := by
  have hp := (hw.prime List.mem_cons_self).pos
  rw [offset]
  positivity

theorem Legal.prod_pos {v : Hist} (hv : Legal v) : 0 < v.prod :=
  List.prod_pos (fun _ h => (hv.prime h).pos)

theorem wordLog_cons (p : ℕ) (v : Hist) : wordLog (p::v) = log p + wordLog v := by
  simp [wordLog]

theorem wordLog_nn (v : Hist) : 0 ≤ wordLog v := by
  induction v with
  | nil => simp [wordLog]
  | cons p v ih =>
    rw [wordLog_cons];exact add_nonneg (log_natCast_nonneg p) ih

theorem Legal.exp_sum {v : Hist} (hv : Legal v) : exp (wordLog v) = (v.prod:ℝ) := by
  induction v with
  | nil => simp [wordLog]
  | cons p v ih =>
    have hp := (hv.prime List.mem_cons_self).pos
    rw [wordLog_cons,exp_add,exp_log (by positivity),ih hv.tail,List.prod_cons,Nat.cast_mul]

theorem Legal.length_weight {v : Hist} (hv : Legal v) : (v.length:ℝ) * log 2 ≤ wordLog v := by
  induction v with
  | nil => simp [wordLog]
  | cons p v ih =>
    have hp : (2:ℝ) ≤ p := by exact_mod_cast (hv.prime List.mem_cons_self).two_le
    rw [List.length_cons,Nat.cast_succ,wordLog_cons]
    linarith [ih hv.tail,log_le_log (by norm_num) hp]

end
end Runs
end

/- Height -/
section
open Finset Real
namespace Runs
noncomputable section

theorem recent_append (v w h : Hist) :
    recent (v++w) h = recent w (recent v h) := by simp [recent]

theorem wordLog_append (v w : Hist) :
    wordLog (v++w) = wordLog v + wordLog w := by simp [wordLog]

theorem wordLog_reverse (v : Hist) : wordLog v.reverse = wordLog v := by simp [wordLog]

theorem Legal.len_le {v : Hist} (h : Legal v) : (v.length:ℝ) ≤ 2 * wordLog v := by
  linarith [h.length_weight,mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg v.length)]

theorem peak_nn (v : Hist) : 0 ≤ peak v := by
  cases v with
  | nil => exact le_rfl
  | cons p v => exact le_max_of_le_left (log_natCast_nonneg p)

theorem peak_le (v : Hist) : peak v ≤ wordLog v := by
  induction v with
  | nil => exact le_rfl
  | cons p v ih =>
    rw [peak,wordLog_cons]
    exact max_le (le_add_of_nonneg_right (wordLog_nn _))
      (ih.trans (le_add_of_nonneg_left (log_natCast_nonneg p)))

theorem log_le_peak {v : Hist} {p : ℕ} (hp : p ∈ v) : log p ≤ peak v := by
  induction v with
  | nil => simp at hp
  | cons q v ih =>
    rw [peak]
    rcases List.mem_cons.mp hp with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem peak_mem {v : Hist} (hv : v ≠ []) : ∃ p ∈ v, peak v = log p := by
  induction v with
  | nil => exact (hv rfl).elim
  | cons p v ih =>
    by_cases h : peak v ≤ log p
    · exact ⟨p,List.mem_cons_self,max_eq_left h⟩
    have he : v ≠ [] := by
      intro he
      subst v
      exact h (log_natCast_nonneg p)
    obtain ⟨q,hq,hq'⟩ := ih he
    exact ⟨q,List.mem_cons_of_mem p hq,(max_eq_right (not_le.mp h).le).trans hq'⟩

theorem Legal.offset_le {v : Hist} (hv : Legal v) :
    (offset v:ℝ) ≤ v.length * exp (wordLog v + peak v) := by
  induction v with
  | nil => simp [offset]
  | cons p v ih =>
    have hp : 0 < (p:ℝ) := by exact_mod_cast (hv.prime List.mem_cons_self).pos
    let Z := exp (wordLog v + peak (p::v))
    have h₁ : (p:ℝ) ≤ Z :=
      ((log_le_iff_le_exp hp).mp ((log_le_peak List.mem_cons_self).trans
        (le_add_of_nonneg_left (wordLog_nn v))))
    have h₂ : (offset v:ℝ) ≤ v.length * Z := by
      refine (ih hv.tail).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact exp_le_exp.mpr (add_le_add_right (le_max_right _ _) _)
    rw [offset,Nat.cast_mul,Nat.cast_add,List.length_cons,Nat.cast_succ,
      wordLog_cons,add_assoc,exp_add (log p),exp_log hp]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le).trans (le_of_eq ?_)
    unfold Z
    ring

theorem Legal.offset_rough {v : Hist} (hv : Legal v) :
    (offset v:ℝ) ≤ v.length * exp (2*wordLog v) :=
  hv.offset_le.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [peak_le v])) (Nat.cast_nonneg _))

theorem Legal.mem_bound {v : Hist} (hv : Legal v) {p : ℕ} (hp : p ∈ v) :
    (p:ℝ) ≤ exp (wordLog v) :=
  (log_le_iff_le_exp (by exact_mod_cast (hv.prime hp).pos : (0:ℝ) < p)).mp ((log_le_peak hp).trans (peak_le v))

end
end Runs
end

/- Pullback -/
section
open Finset
namespace Runs
noncomputable section

theorem Legal.width_change {v : Hist} (hv : Legal v) {q : ℕ} (hq : q.Prime)
    (hn : q ∉ v) (w : Hist) :
    countR q (recent v w) ≤ countR q w ∧ countR q w ≤ countR q (recent v w) + v.length := by
  induction v generalizing w with
  | nil => simp [recent]
  | cons p v ih =>
    have hp := hv.prime List.mem_cons_self
    simp only [List.mem_cons,not_or] at hn
    obtain ⟨hh,hl⟩ := ih hv.tail hn.2 (p::w)
    rw [recent_cons,List.length_cons]
    rw [countR_cons hp hq,if_neg (Ne.symm hn.1)] at hh hl
    split_ifs at hh hl <;> omega

theorem possible_pull {p q y : ℕ} {w : Hist} (hne : p ≠ q) (hm : y ∈ possible q (p::w)) :
    back p q y ∈ possible q w := by
  rw [possible,if_neg hne,mem_filter] at hm
  have hu := hm.2
  split at hu
  · exact (mem_erase.mp hu).2
  · exact hu

theorem offset_pull {v w : Hist} {q : ℕ} (hn : q ∉ v) (hp : 0 ∈ possible q (recent v w)) :
    offset v % q ∈ possible q w := by
  induction v generalizing w with
  | nil => simpa [offset,recent] using hp
  | cons p v ih =>
    simp only [List.mem_cons,not_or] at hn
    rw [recent_cons] at hp
    have hu := possible_pull (Ne.symm hn.1) (ih hn.2 hp)
    have h₁ : back p q (offset v % q) = offset (p::v) % q := by
      rw [back,offset]
      have he : p * (offset v % q) + p*p ≡ p * offset v + p*p [MOD q] :=
        ((Nat.mod_modEq (offset v) q).mul_left p).add_right _
      exact he.trans (congrArg (fun x => x % q) (by ring))
    rwa [← h₁]

theorem recip_inflate {d e j Y : ℝ} (hY : 0 < Y) (he : Y ≤ e) (hd : e ≤ d) (hj : d ≤ e+j) :
    e⁻¹ ≤ (1+j/Y) * d⁻¹ := by
  have he' := hY.trans_le he
  have hd' := he'.trans_le hd
  have hj' : 0 ≤ j := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hj hY.le,mul_le_mul_of_nonneg_left he hj']

theorem wide_hazard {t : ℕ} (ht : 0<t) (q : ℕ) (w : Hist) :
    (if probeFloor t ≤ (countR q w:ℝ) then hazard w q else 0) ≤ (probeFloor t)⁻¹ := by
  have hp := probe_pos ht
  split
  · rename_i h
    unfold hazard
    split
    · exact inv_anti₀ hp h
    · positivity
  · positivity

theorem hazard_pull {t q : ℕ} (ht : 0<t) (_hq : q ∈ band t) {v : Hist}
    (hv : Legal v) (hn : q ∉ v) (w : Hist) :
    (if probeFloor t ≤ (countR q (recent v w):ℝ) then hazard (recent v w) q else 0) ≤
      (1 + v.length / probeFloor t) * probeTerm t w q (offset v % q) := by
  have hp := probe_pos ht
  have h₀ := mul_nonneg (by positivity : 0 ≤ 1 + v.length / probeFloor t)
    (term_nn t w q (offset v % q))
  split
  · rename_i he
    unfold hazard
    split
    · rename_i hh
      obtain ⟨hu,hl⟩ := hv.width_change hh.1 hn w
      have hd : (countR q (recent v w):ℝ) ≤ countR q w := by exact_mod_cast hu
      rw [probeTerm,if_pos ⟨he.trans hd,offset_pull hn hh.2⟩]
      exact recip_inflate hp he hd (by exact_mod_cast hl)
    · exact h₀
  · exact h₀

theorem block_pull {t : ℕ} (ht : 0<t) {v : Hist} (hv : Legal v) (w : Hist) :
    blockHazard t (probeFloor t) (recent v w) ≤
      v.length / probeFloor t + (1+ v.length / probeFloor t)*probe t w (offset v) := by
  have hp := probe_pos ht
  have he : ∑ q ∈ band t, (if q ∈ v then (probeFloor t)⁻¹ else 0) ≤ v.length / probeFloor t := by
    have hu : (band t).filter (· ∈ v) ⊆ v.toFinset := fun _ h =>
      List.mem_toFinset.mpr (mem_filter.mp h).2
    have hh := (card_le_card hu).trans (List.toFinset_card_le v)
    rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  refine le_trans ?_ (add_le_add_left he _)
  rw [probe,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  by_cases hh : q ∈ v
  · rw [if_pos hh]
    exact (wide_hazard ht q _).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (term_nn _ _ _ _)))
  · rw [if_neg hh,zero_add]
    exact hazard_pull ht hq hv hh w

theorem probe_small {t : ℕ} (ht : 8 ≤ t) : bandMass t + 1/(t:ℝ)^2 ≤ 1 := by
  have hs : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  refine (add_le_add_left (band_bound (t := t) (by omega)) _).trans ?_
  field_simp
  nlinarith

theorem offset_in_exceptional {t N : ℕ} (ht : 8 ≤ t) {v w : Hist} (hv : Legal v)
    (hs : (v.length:ℝ) / probeFloor t ≤ 1 / (2*(t:ℝ)^2))
    (hb : badBlock t (probeFloor t) (recent v w) = 1) (ho : offset v < N) :
    offset v ∈ exceptional t N w := by
  refine mem_filter.mpr ⟨mem_range.mpr ho,?_⟩
  unfold badBlock at hb
  split at hb
  · rename_i h₁
    have hl := h₁.trans_le (block_pull (by omega : 0<t) hv w)
    by_contra! hm
    have he : 0 ≤ (v.length:ℝ) / probeFloor t := div_nonneg (by positivity)
      (probe_pos (by omega : 0 < t)).le
    have hu := mul_le_of_le_one_right he (hm.trans (probe_small ht))
    have hh : 2/(t:ℝ)^2 = 1/(t:ℝ)^2 + 2 * (1/(2*(t:ℝ)^2)) := by ring
    linarith
  · norm_num at hb

end
end Runs
end

/- Cylinder -/
section
open Finset
namespace Runs
noncomputable section

def pathMass : Hist → Hist → ℝ
  | [],_ => 1
  | p::v,h => branch h p * pathMass v (p::h)

/-- A cylinder test. The values on histories shorter than the word do not
    matter. This convention makes the recursion valid on every history. -/
def cylinder : Hist → (Hist → ℝ) → Hist → ℝ
  | [],f => f
  | p::v,f => cylinder v (fun w => if w.headD 1 = p then f w.tail else 0)

theorem pathMass_bd (v h : Hist) : 0 ≤ pathMass v h ∧ pathMass v h ≤ 1 := by
  induction v generalizing h with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p v ih =>
    obtain ⟨ha,hb⟩ := ih (p::h)
    exact ⟨mul_nonneg (branch_bd h p).1 ha,mul_le_one₀ (branch_bd h p).2 ha hb⟩

theorem bounded_pathMass (v : Hist) : BoundedObs (pathMass v) := BoundedObs.unit (pathMass_bd v)

theorem cylinder_bd (v : Hist) {f : Hist → ℝ} (hf : BoundedObs f) : BoundedObs (cylinder v f) := by
  induction v generalizing f with
  | nil => exact hf
  | cons p v ih => exact ih ((hf.comp List.tail).ite (fun w => w.headD 1 = p))

theorem cylinder_nn (v : Hist) {f : Hist → ℝ} (hf : ∀ w, 0 ≤ f w) (h : Hist) :
    0 ≤ cylinder v f h := by
  induction v generalizing f with
  | nil => exact hf h
  | cons p v ih =>
    rw [cylinder]
    exact ih (fun w => ite_nonneg (hf w.tail) le_rfl)

theorem cylinder_hit (v h : Hist) (f : Hist → ℝ) : cylinder v f (recent v h) = f h := by
  induction v generalizing h f with
  | nil => rfl
  | cons p v ih => simp only [cylinder,recent_cons,ih,List.headD_cons,List.tail_cons,if_true]

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem word_test (h : StationaryFair E D) (v : Hist) {f : Hist → ℝ} (hf : BoundedObs f) :
    E (cylinder v f) = E (fun u => pathMass v u * f u) := by
  induction v generalizing f with
  | nil => simp [cylinder,pathMass]
  | cons p v ih =>
    let g := fun u : Hist => pathMass v (p::u) * f u
    have hg : BoundedObs g := ((bounded_pathMass v).comp (fun u => p::u)).mul hf
    have he := (hf.comp List.tail).ite (fun w => w.headD 1 = p)
    rw [cylinder,ih he]
    have ht : E (fun u => pathMass v u * (if u.headD 1 = p then f u.tail else 0)) =
        E (fun u => if u.headD 1 = p then g u.tail else 0) := by
      apply h.eq ((bounded_pathMass v).mul he) ((hg.comp List.tail).ite _)
      intro w q _
      simp only [g,List.headD_cons,List.tail_cons]
      by_cases heq : q = p <;> simp [heq]
    rw [ht, h.test p hg]
    congr 1
    funext w
    simp only [g,pathMass]
    ring

theorem word_sum (h : StationaryFair E D) (S : Finset Hist)
    {f : Hist → Hist → ℝ} (hf : ∀ v ∈ S, BoundedObs (f v)) :
    E (fun w => ∑ v ∈ S, cylinder v (f v) w) =
      E (fun u => ∑ v ∈ S, pathMass v u * f v u) := by
  rw [mean_sum,mean_sum]
  exact sum_congr rfl (fun v hv => h.word_test v (hf v hv))

theorem word_sum_bound (h : StationaryFair E D) (S : Finset Hist)
    {f : Hist → Hist → ℝ} (hf : ∀ v ∈ S, BoundedObs (f v)) {M : ℝ}
    (hM : ∀ w, Good w → ∑ v ∈ S, pathMass v w * f v w ≤ M) :
    E (fun w => ∑ v ∈ S, cylinder v (f v) w) ≤ M := by
  rw [h.word_sum S hf,← h.norm M]
  exact h.mono (BoundedObs.sum _ _ (fun v hv => (bounded_pathMass v).mul (hf v hv)))
    (BoundedObs.const M) (fun _ _ hw => hM _ hw)

end StationaryFair
end
end Runs
end

/- Exposure -/
section
open Finset Real
namespace Runs
noncomputable section

theorem reach_subset (S : Finset ℕ) (w : Hist) (p : ℕ) :
    reach w p ≤ ∏ q ∈ S, (if q < p then 1 - hazard w q else 1) := by
  rw [← prod_filter]
  exact prod_le_prod_of_subset_of_le_one
    (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    (fun q _ => sub_nonneg.mpr (hazard_bd w q).2)
    (fun q _ _ => sub_le_self _ (hazard_bd w q).1)

theorem slot_rule {w : Hist} {p : ℕ} (h : Good (p::w)) (q : ℕ) :
    slot (p::w) q = (if q < p then 1 - hazard w q else 1) *
      (if q=p then (p:ℝ)*hazard w p else 1) * slot w q := by
  rcases lt_trichotomy q p with hl|rfl|hl
  · rw [if_pos hl,if_neg hl.ne,mul_one,slot_miss h hl]
  · simp [slot_hit h]
  · simp [hl.not_gt,hl.ne',slot_skip h hl]

theorem slot_one_prod (S : Finset ℕ) {w : Hist} (hw : Good w) : 1 ≤ ∏ q ∈ S, slot w q :=
  one_le_prod (fun _ _ => slot_one hw _)

theorem capacity_once {S : Finset ℕ} {p : ℕ} {w : Hist} (hp : p ∈ S) (h : Good (p::w)) :
    (p:ℝ) * branch w p * (∏ q ∈ S, slot w q) ≤ ∏ q ∈ S, slot (p::w) q := by
  simp only [slot_rule h,prod_mul_distrib,prod_ite_eq',if_pos hp]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (slot_one_prod S h.cons.2.1))
  rw [branch,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (reach_subset S w p)
    (mul_nonneg (Nat.cast_nonneg p) (hazard_bd w p).1)

theorem capacity_path {S : Finset ℕ} {v w : Hist} (hv : ∀ q ∈ v, q ∈ S)
    (h : Good (recent v w)) :
    (v.prod:ℝ) * pathMass v w * (∏ q ∈ S, slot w q) ≤ ∏ q ∈ S, slot (recent v w) q := by
  induction v generalizing w with
  | nil => simp [recent,pathMass]
  | cons p v ih =>
    rw [recent_cons] at h ⊢
    refine le_trans ?_ (ih (fun q hq => hv q (List.mem_cons_of_mem p hq)) h)
    have hh := capacity_once (hv p List.mem_cons_self) h.before
    rw [pathMass,List.prod_cons,Nat.cast_mul]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg _) (pathMass_bd _ _).1))

def exposure (w : Hist) (q : ℕ) := log ((q:ℝ) / countR q w)

theorem exposure_bd {w : Hist} (hw : Good w) {q : ℕ} (hq : q.Prime) :
    0 ≤ exposure w q ∧ exposure w q ≤ log q := by
  have h₀ : (0:ℝ) < countR q w := by exact_mod_cast (hw.widths hq).1
  have h₁ : (1:ℝ) ≤ countR q w := by exact_mod_cast (show 1 ≤ countR q w from (hw.widths hq).1)
  have hp := hq.pos
  refine ⟨log_nonneg ((one_le_div h₀).mpr (by exact_mod_cast width_max q w)),?_⟩
  rw [exposure,log_div (by positivity) h₀.ne']
  exact sub_le_self _ (log_nonneg h₁)

theorem exposure_mono {w : Hist} {p q : ℕ} (hp : Good (p::w)) (hq : q.Prime) (h : q ≠ p) :
    exposure w q ≤ exposure (p::w) q := by
  have hl := (hp.cons.2.1.widths hq).1
  have h₀ := (hp.widths hq).1
  have h₁ := hq.pos
  apply log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [countR_cons hp.cons.1 hq,if_neg h.symm]
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

theorem mass_exposure {v w : Hist} (h : Good (recent v w)) :
    pathMass v w ≤ exp ((∑ q ∈ v.toFinset, exposure w q) - wordLog v) := by
  have hv : Legal v := ⟨w,h⟩
  have hw := h.before
  have hp (q : ℕ) (hq : q ∈ v.toFinset) := hv.prime (List.mem_toFinset.mp hq)
  have hu : (∏ q ∈ v.toFinset, slot (recent v w) q) ≤ ∏ q ∈ v.toFinset, (q:ℝ) := by
    apply prod_le_prod (fun _ _ => zero_le_one.trans (slot_one h _))
    intro q hq
    rw [slot,if_pos (hp q hq)]
    exact Nat.cast_le.mpr (width_max q _)
  have he : exp (∑ q ∈ v.toFinset, exposure w q) =
      (∏ q ∈ v.toFinset, (q:ℝ)) / (∏ q ∈ v.toFinset, slot w q) := by
    rw [exp_sum,← prod_div_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hs := (hp q hq).pos
    have hs' := (hw.widths (hp q hq)).1
    rw [slot,if_pos (hp q hq),exposure,exp_log (by positivity)]
  have hh := hv.prod_pos
  rw [exp_sub,he,hv.exp_sum, le_div_iff₀ (by positivity),mul_comm,le_div_iff₀
    (zero_lt_one.trans_le (slot_one_prod _ hw))]
  exact (capacity_path (fun _ hq => List.mem_toFinset.mpr hq) h).trans hu

end
end Runs
end

/- Bill -/
section
open Finset Real
namespace Runs
noncomputable section

def bill (t B p : ℕ) (w : Hist) : ℝ :=
  if p ∈ Nat.primesLE B ∧ (countR p w:ℝ) < (p:ℝ)/t^16 then log p else 0

def headBill (t B : ℕ) (w : Hist) := bill t B (w.headD 1) w.tail

def charges (t B n : ℕ) (w : Hist) := ∑ i ∈ range n, headBill t B (w.drop i)

theorem bill_bd (t B p : ℕ) (w : Hist) : 0 ≤ bill t B p w ∧ bill t B p w ≤ log B := by
  unfold bill
  split
  · rename_i h
    obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h.1
    exact ⟨log_natCast_nonneg _,log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hp)⟩
  · exact ⟨le_rfl,log_natCast_nonneg B⟩

theorem bounded_bill (t B : ℕ) : BoundedObs (headBill t B) := by
  refine ⟨log B,fun w => ?_⟩
  obtain ⟨h₀,h₁⟩ := bill_bd t B (w.headD 1) w.tail
  rw [headBill,abs_of_nonneg h₀]
  exact h₁

theorem bounded_charges (t B n : ℕ) : BoundedObs (charges t B n) :=
  BoundedObs.sum (range n) (fun i w => headBill t B (w.drop i))
    (fun _ _ => (bounded_bill t B).comp _)

theorem charge_nn (t B n : ℕ) (w : Hist) : 0 ≤ charges t B n w :=
  sum_nonneg (fun _ _ => (bill_bd _ _ _ _).1)

theorem charge_mono (t B : ℕ) {n m : ℕ} (h : n ≤ m) (w : Hist) : charges t B n w ≤ charges t B m w :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => (bill_bd _ _ _ _).1)

theorem charge_recent (t B p : ℕ) (v w : Hist) :
    charges t B (p::v).length (recent (p::v) w) =
      charges t B v.length (recent v (p::w)) + bill t B p w := by
  rw [List.length_cons,recent_cons,charges,charges,sum_range_succ]
  have he : (recent v (p::w)).drop v.length = p::w := by simp [recent]
  rw [he]
  rfl

theorem headBill_sum (t B : ℕ) (w : Hist) :
    headBill t B w = ∑ p ∈ Nat.primesLE B, log p *
      (if w.headD 1 = p ∧ (countR p w.tail:ℝ) < (p:ℝ)/t^16 then 1 else 0) := by
  simp only [ite_and,mul_ite,mul_one,mul_zero,sum_ite_eq]
  simp only [headBill,bill,ite_and]

theorem prime_cost (B : ℕ) (w : Hist) :
    (∑ p ∈ Nat.primesLE B, log p * (if w.headD 1 = p then 1 else 0)) ≤ fee (log B) (w.headD 1) := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq]
  split
  · rename_i h
    obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
    exact le_min le_rfl (log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hp))
  · exact le_min (log_natCast_nonneg _) (log_natCast_nonneg _)

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem thin_event (h : StationaryFair E D) {q : ℕ} (hq : q.Prime) {Y : ℝ} (hY : 0 ≤ Y) :
    E (fun w => if w.headD 1 = q ∧ (countR q w.tail:ℝ)<Y then 1 else 0) ≤ Y/q * rate E q := by
  have he := h.test q ((BoundedObs.const 1).ite (fun w => (countR q w:ℝ) < Y))
  simp only [ite_mul,one_mul,zero_mul,← ite_and] at he
  exact he.le.trans (h.loss_single hq hY)

theorem sum_log_rate (h : StationaryFair E D) (B : ℕ) :
    ∑ p ∈ Nat.primesLE B, log p * rate E p ≤ D := by
  let f := fun (p : ℕ) (w : Hist) => log p * (if w.headD 1 = p then (1:ℝ) else 0)
  have hf (p : ℕ) : BoundedObs (f p) :=
    (BoundedObs.const _).mul ((BoundedObs.const 1).ite (fun w => w.headD 1 = p))
  have hs := h.mono (BoundedObs.sum B.primesLE f (fun p _ => hf p))
    ⟨log B,fun w => fee_bd (log_natCast_nonneg B) (w.headD 1)⟩
    (fun w p _ => prime_cost B (p::w))
  rw [mean_sum] at hs
  refine le_trans (le_of_eq ?_) (hs.trans (h.cost _ (log_natCast_nonneg _)))
  refine sum_congr rfl (fun p _ => ?_)
  rw [h.rate_ev,← mean_mul]

theorem head_cost (h : StationaryFair E D) (t B : ℕ) : E (headBill t B) ≤ D/(t:ℝ)^16 := by
  rw [show headBill t B = _ from funext (headBill_sum t B),mean_sum]
  refine le_trans ?_ (div_le_div_of_nonneg_right (h.sum_log_rate B) (by positivity))
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hq := (Nat.mem_primesLE.mp hp).2
  have h₀ := hq.pos
  rw [mean_mul]
  have he := h.thin_event hq (by positivity : 0 ≤ (p:ℝ) * ((t:ℝ)^16)⁻¹)
  rw [mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0)] at he
  exact (mul_le_mul_of_nonneg_left he (log_natCast_nonneg p)).trans (le_of_eq (by ring))

theorem charge_cost (h : StationaryFair E D) (t B n : ℕ) :
    E (charges t B n) ≤ (n:ℝ) * (D/(t:ℝ)^16) := by
  unfold charges
  rw [mean_sum,← nsmul_eq_mul,← card_range n,← sum_const]
  rw [card_range]
  exact sum_le_sum fun i _ => (h.drop (bounded_bill _ _) i).le.trans (h.head_cost _ _)

end StationaryFair
end
end Runs
end

/- PathCost -/
section
open Finset Real
namespace Runs
noncomputable section

theorem exposure_charge {t B p : ℕ} (ht : 0<t) (hp : p.Prime) (hb : p ≤ B)
    {w : Hist} (hw : Good w) : exposure w p ≤ 16 * log t + bill t B p w := by
  have hh := exposure_bd hw hp
  unfold bill
  simp only [and_iff_right (Nat.mem_primesLE.mpr ⟨hb,hp⟩)]
  split
  · exact hh.2.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (log_natCast_nonneg t)))
  · rename_i hl
    have hd := (hw.widths hp).1
    have hp' := hp.pos
    have he : (p:ℝ) / countR p w ≤ (t:ℝ)^16 := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (not_lt.mp hl)
    rw [add_zero,← show ((16:ℕ):ℝ) = 16 by norm_num,← log_pow,exposure]
    exact log_le_log (by positivity) he

def heavy (R : ℕ) (w : Hist) (q : ℕ) := if R ≤ q then exposure w q else 0

theorem heavy_charge {p R t B : ℕ} {κ : ℝ} (ht : 0<t)
    (hR : 16 * log t ≤ κ * log R) (hp : p.Prime) (hb : p ≤ B)
    {w : Hist} (h : Good w) (hκ : 0 < κ) :
    heavy R w p ≤ κ * log p + bill t B p w := by
  unfold heavy
  split
  · rename_i he
    have hl : log R ≤ log p := by
      by_cases hr : R = 0
      · simpa [hr] using log_natCast_nonneg p
      exact log_le_log (by positivity) (by exact_mod_cast he)
    exact (exposure_charge ht hp hb h).trans (add_le_add_left
      (hR.trans (mul_le_mul_of_nonneg_left hl hκ.le)) _)
  · exact add_nonneg (mul_nonneg hκ.le (log_natCast_nonneg _)) (bill_bd _ _ _ _).1

theorem heavy_erase {v w : Hist} {p : ℕ} (R : ℕ) (h : Good (recent (p::v) w)) :
    (∑ q ∈ v.toFinset.erase p, heavy R w q) ≤ ∑ q ∈ v.toFinset, heavy R (p::w) q := by
  rw [recent_cons] at h
  have hv : Legal v := ⟨_,h⟩
  have hq (q : ℕ) (hq : q ∈ v.toFinset) := hv.prime (List.mem_toFinset.mp hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset p _) ?_)
  · refine sum_le_sum (fun q hm => ?_)
    unfold heavy
    split
    · exact exposure_mono h.before (hq q (mem_erase.mp hm).2) (mem_erase.mp hm).1
    · exact le_rfl
  · intro q hm _
    exact ite_nonneg (exposure_bd h.before (hq q hm)).1 le_rfl

theorem heavy_sum {v w : Hist} {t B R : ℕ} {κ : ℝ} (h : Good (recent v w))
    (ht : 0<t) (hR : 16 * log t ≤ κ * log R) (hκ : 0 < κ) (hb : ∀ p ∈ v, p ≤ B) :
    (∑ q ∈ v.toFinset, heavy R w q) ≤ κ * wordLog v + charges t B v.length (recent v w) := by
  induction v generalizing w with
  | nil => simp [charges,wordLog]
  | cons p v ih =>
    have hv := heavy_erase R h
    have hw := h.before
    have hh := (show Legal (p::v) from ⟨w,h⟩).prime List.mem_cons_self
    have hp := heavy_charge ht hR hh (hb p List.mem_cons_self) hw hκ
    rw [recent_cons] at h
    have hu := ih h (fun q hq => hb q (List.mem_cons_of_mem p hq))
    rw [List.toFinset_cons,← sum_erase_add _ _ (mem_insert_self p _),
      erase_insert_eq_erase,wordLog_cons,charge_recent]
    linarith only [hp,hv,hu]

theorem small_exposure {v w : Hist} (R : ℕ) (hv : Legal v) (hw : Good w) :
    ∑ q ∈ v.toFinset, exposure w q ≤ (R:ℝ)^2 + ∑ q ∈ v.toFinset, heavy R w q := by
  have hs : ∑ q ∈ v.toFinset, (if q < R then log q else 0) ≤ (R:ℝ)^2 := by
    rw [← sum_filter]
    have he : v.toFinset.filter (· < R) ⊆ range R := fun _ h => mem_range.mpr (mem_filter.mp h).2
    refine (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => log_natCast_nonneg i)).trans ?_
    refine (sum_le_sum (fun i hi =>
      (log_le_self (Nat.cast_nonneg i)).trans (Nat.cast_le.mpr (mem_range.mp hi).le))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,sq]
  refine le_trans ?_ (add_le_add_left hs _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  unfold heavy
  rcases lt_or_ge q R with hl|hl
  · rw [if_pos hl,if_neg hl.not_ge,add_zero]
    exact (exposure_bd hw (hv.prime (List.mem_toFinset.mp hq))).2
  · rw [if_neg hl.not_gt,if_pos hl,zero_add]

theorem path_bound {v w : Hist} {t B R : ℕ} {κ H : ℝ} (h : Good (recent v w))
    (ht : 0<t) (hκ : 0 < κ) (hR : 16 * log t ≤ κ * log R) (hs : (R:ℝ)^2 ≤ κ*H)
    (hh : H ≤ wordLog v) (hb : ∀ p ∈ v, p ≤ B) (hc : charges t B v.length (recent v w) ≤ κ*H) :
    pathMass v w ≤ exp (-(1-3*κ)*wordLog v) := by
  refine (mass_exposure h).trans (exp_le_exp.mpr ?_)
  have ha := small_exposure R (show Legal v from ⟨_,h⟩) h.before
  have he := heavy_sum h ht hR hκ hb
  linarith only [ha,he,hs,hc,mul_le_mul_of_nonneg_left hh hκ.le]

end
end Runs
end

/- Inventory -/
section
open Finset
namespace Runs
noncomputable section

def inventory (T : Finset ℕ) (f : ℕ → ℝ) (v : Hist) := ∏ p ∈ T, f p ^ (v.count p)

def Agree (T : Finset ℕ) (v u : Hist) := ∀ p ∈ T, v.count p = u.count p

theorem inventory_cons (T : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) (v : Hist) :
    inventory T f (p::v) = (if p ∈ T then f p else 1) * inventory T f v := by
  unfold inventory
  simp only [List.count_cons,beq_iff_eq,pow_add,prod_mul_distrib]
  have he : ∏ q ∈ T, f q ^ (if p = q then 1 else 0) = if p ∈ T then f p else 1 := by
    rw [← prod_ite_eq T p f]
    apply prod_congr rfl
    intro q _
    split <;> simp
  rw [he,mul_comm]

theorem geometric_part {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ (1-x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by linarith),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

/-- Charge each multiplicity vector once, using only finite geometric sums. -/
theorem inventory_bound (T : Finset ℕ) {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ q ∈ T, 0 ≤ f q ∧ f q < 1) {S : Finset Hist} {n : ℕ} {F : Hist → ℝ}
    (hn : ∀ v ∈ S, v.length ≤ n)
    (hb : ∀ A ⊆ S, (∀ v ∈ A, ∀ u ∈ A, Agree T v u) → ∑ v ∈ A, F v ≤ M) :
    ∑ v ∈ S, F v * inventory T f v ≤ M * ∏ p ∈ T, (1-f p)⁻¹ := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    simpa [inventory] using hb S Subset.rfl (by simp [Agree])
  | @insert p T hp ih =>
    have hT : ∀ q ∈ T, 0 ≤ f q ∧ f q < 1 := fun q hq => hf q (mem_insert_of_mem hq)
    obtain ⟨hp₀,hp₁⟩ := hf p (mem_insert_self _ _)
    have hP : 0 ≤ ∏ q ∈ T, (1 - f q)⁻¹ :=
      prod_nonneg (fun q hq => inv_nonneg.mpr (sub_nonneg.mpr (hT q hq).2.le))
    have hg (v : Hist) (hv : v ∈ S) : v.count p ∈ range (n+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (List.count_le_length.trans (hn v hv)))
    rw [← sum_fiberwise_of_maps_to (g := fun v : Hist => v.count p) hg,prod_insert hp]
    calc
      _ ≤ ∑ i ∈ range (n+1), f p ^ i * (M * ∏ q ∈ T, (1-f q)⁻¹) := by
        refine sum_le_sum fun i _ => ?_
        let B := S.filter (fun v => v.count p = i)
        have hsub : B ⊆ S := filter_subset _ _
        have he : ∑ v ∈ B, F v * inventory (insert p T) f v =
            f p ^ i * ∑ v ∈ B, F v * inventory T f v := by
          rw [mul_sum]
          refine sum_congr rfl fun v hv => ?_
          rw [inventory,prod_insert hp,(mem_filter.mp hv).2,inventory,mul_left_comm]
        rw [he]
        refine mul_le_mul_of_nonneg_left (ih hT (fun v hv => hn v (hsub hv)) ?_) (by positivity)
        intro A hA ha
        apply hb A (hA.trans hsub)
        intro v hv w hw q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact (mem_filter.mp (hA hv)).2.trans (mem_filter.mp (hA hw)).2.symm
        · exact ha v hv w hw q hq
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (geometric_part hp₀ hp₁ (n+1))
          (mul_nonneg hM hP)).trans (le_of_eq (by ring))

end
end Runs
end

/- Heads -/
section
open Finset Real
namespace Runs
noncomputable section

theorem Agree.tail {T : Finset ℕ} {p : ℕ} {v w : Hist} (h : Agree T (p::v) (p::w)) :
    Agree T v w := by
  intro q hq
  simpa only [List.count_cons,Nat.add_right_cancel_iff] using h q hq

theorem offset_cancel {p : ℕ} {v w : Hist} (hp : 0 < p) (h : offset (p::v) = offset (p::w)) :
    offset v = offset w := by
  rw [offset,offset] at h
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp h)

theorem small_determined {p q : ℕ} {v w : Hist} {T : Finset ℕ} (hp : p ∈ T) (hq : q ∈ T)
    (hl : Legal (p::v)) (hr : Legal (q::w)) (h : Agree T (p::v) (q::w))
    (he : offset (p::v) = offset (q::w)) : p = q := by
  by_contra hn
  have hqv : q ∈ v := by
    have hu : 0 < (p::v).count q := by rw [h q hq,List.count_cons_self];omega
    exact (List.mem_cons.mp (List.count_pos_iff.mp hu)).resolve_left (Ne.symm hn)
  have hpw : p ∈ w := by
    have hu : 0 < (q::w).count p := by rw [← h p hp,List.count_cons_self];omega
    exact (List.mem_cons.mp (List.count_pos_iff.mp hu)).resolve_left hn
  exact hn (le_antisymm (hl.minimal hqv (by rw [he,offset]; exact dvd_mul_right _ _))
    (hr.minimal hpw (by rw [← he,offset]; exact dvd_mul_right _ _)))

theorem prime_factor_card {n : ℕ} (hn : 0 < n) : (n.primeFactors.card:ℝ) ≤ 2*log n := by
  have h₁ : (2:ℕ)^n.primeFactors.card ≤ n := by
    rw [← prod_const]
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hl : (2:ℝ)^n.primeFactors.card ≤ n := by exact_mod_cast h₁
  have hh := log_le_log (by positivity) hl
  rw [log_pow] at hh
  linarith [mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg n.primeFactors.card)]

theorem offset_log {p : ℕ} {v : Hist} (h : Legal (p::v)) :
    log (offset (p::v)) ≤ 4 * wordLog (p::v) := by
  have hp := h.offset_pos
  have h₁ := log_le_log (by positivity) h.offset_rough
  have h₂ : (0:ℝ) < (p::v).length := by simp; positivity
  rw [log_mul h₂.ne' (exp_pos _).ne',log_exp] at h₁
  linarith [h.len_le,log_le_self h₂.le]

def heads (S : Finset Hist) := S.image (fun v => v.headD 0)

theorem head_exists {S : Finset Hist} (hs : ∀ v ∈ S, v ≠ []) {p : ℕ} (hp : p ∈ heads S) :
    ∃ v, p::v ∈ S := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  cases v with
  | nil => exact (hs _ hv rfl).elim
  | cons q v => exact ⟨_,hv⟩

theorem few_heads {S : Finset Hist} {U : ℝ} (hu : 0 ≤ U)
    (he : ∀ v ∈ S, ∀ w ∈ S, offset v = offset w)
    (hs : ∀ v ∈ S, Legal v ∧ v ≠ [] ∧ wordLog v ≤ U) :
    ((heads S).card:ℝ) ≤ 8*U := by
  rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simpa [heads] using (show 0 ≤ 8*U by positivity)
  cases v with
  | nil => exact ((hs [] hv).2.1 rfl).elim
  | cons p v =>
    have hl := (hs _ hv).1
    have ha : heads S ⊆ (offset (p::v)).primeFactors := by
      intro q hq
      obtain ⟨w,hw⟩ := head_exists (fun v h => (hs v h).2.1) hq
      refine Nat.mem_primeFactors.mpr ⟨(hs _ hw).1.prime List.mem_cons_self,?_,hl.offset_pos.ne'⟩
      rw [he _ hv _ hw,offset]
      exact dvd_mul_right _ _
    refine (Nat.cast_le.mpr (card_le_card ha)).trans ?_
    linarith [prime_factor_card hl.offset_pos,offset_log hl,(hs _ hv).2.2]

theorem one_small {S : Finset Hist} {T : Finset ℕ}
    (h : ∀ v ∈ S, ∀ w ∈ S, Agree T v w)
    (he : ∀ v ∈ S, ∀ w ∈ S, offset v = offset w)
    (hs : ∀ v ∈ S, Legal v ∧ v ≠ []) :
    ((heads S).filter (· ∈ T)).card ≤ 1 := by
  refine card_le_one.mpr (fun p hp q hq => ?_)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨v,hv⟩ := head_exists (fun u h => (hs _ h).2) hp
  obtain ⟨w,hw⟩ := head_exists (fun u h => (hs _ h).2) hq
  exact small_determined hp' hq' (hs _ hv).1 (hs _ hw).1 (h _ hv _ hw) (he _ hv _ hw)

theorem head_sum {S : Finset Hist} {T : Finset ℕ} {U z : ℝ} (hz : 0 ≤ z)
    (h₁ : ((heads S).card:ℝ) ≤ 8*U) (h₂ : ((heads S).filter (· ∈ T)).card ≤ 1) :
    ∑ p ∈ heads S, (if p ∈ T then (1:ℝ) else z) ≤ 1 + 8*U*z := by
  calc
    _ ≤ ∑ p ∈ heads S, ((if p ∈ T then (1:ℝ) else 0) + z) := by
      apply sum_le_sum;intro p _;split <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      exact add_le_add (by exact_mod_cast h₂) (mul_le_mul_of_nonneg_right h₁ hz)

end
end Runs
end

/- Heavy -/
section
open Finset
namespace Runs
noncomputable section

def heavyWeight (T : Finset ℕ) (z : ℝ) : Hist → ℝ
  | [] => 1
  | p::v => (if p ∈ T then 1 else z) * heavyWeight T z v

def tails (S : Finset Hist) (p : ℕ) := S.preimage (List.cons p) List.cons_injective.injOn

theorem mem_tails {S : Finset Hist} {v : Hist} {p : ℕ} : v ∈ tails S p ↔ p::v ∈ S :=
  mem_preimage

theorem wordLog_tail (v : Hist) : wordLog v.tail ≤ wordLog v := by
  cases v with
  | nil => exact le_rfl
  | cons p v => rw [wordLog_cons,List.tail_cons]; exact le_add_of_nonneg_left (Real.log_natCast_nonneg _)

theorem heavy_fibers (T : Finset ℕ) (z : ℝ) {S : Finset Hist} (hs : ∀ v ∈ S, v ≠ []) :
    ∑ v ∈ S, heavyWeight T z v =
      ∑ p ∈ heads S, (if p ∈ T then 1 else z) * ∑ v ∈ tails S p, heavyWeight T z v := by
  have hm (v : Hist) (hv : v ∈ S) : v.headD 0 ∈ heads S :=
    mem_image_of_mem (fun v : Hist => v.headD 0) hv
  rw [← sum_fiberwise_of_maps_to (g := fun v : Hist => v.headD 0) hm]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  symm
  apply sum_bij (fun v _ => p::v)
  · exact fun v hv => mem_filter.mpr ⟨mem_tails.mp hv,rfl⟩
  · exact fun _ _ _ _ he => List.cons_injective he
  · intro w hw
    obtain ⟨hm,he⟩ := mem_filter.mp hw
    cases w with
    | nil => exact (hs _ hm rfl).elim
    | cons q w =>
      rw [List.headD_cons] at he
      subst p
      exact ⟨w,mem_tails.mpr hm,rfl⟩
  · exact fun _ _ => rfl

theorem fixed_inventory {U H z : ℝ} (hu : 0 ≤ U) (hH : 0 ≤ H) (hz : 0 ≤ z)
    {S : Finset Hist} {T : Finset ℕ} {n : ℕ}
    (h : ∀ v ∈ S, ∀ w ∈ S, Agree T v w)
    (he : ∀ v ∈ S, ∀ w ∈ S, offset v = offset w)
    (hs : ∀ v ∈ S, Legal v ∧ v.length = n ∧ wordLog v ≤ U ∧ wordLog v.tail ≤ H) :
    ∑ v ∈ S, heavyWeight T z v ≤ (1 + 8*U*z) * (1+8*H*z)^n := by
  induction n generalizing S U with
  | zero =>
    have he' : S ⊆ {([] : Hist)} := fun v hv => mem_singleton.mpr
      (List.length_eq_zero_iff.mp (hs v hv).2.1)
    refine (sum_le_sum_of_subset_of_nonneg he' ?_).trans ?_
    · intro v hv _
      rw [mem_singleton.mp hv,heavyWeight]
      exact zero_le_one
    · rw [sum_singleton,heavyWeight,pow_zero,mul_one]
      exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have hne (v : Hist) (hv : v ∈ S) : v ≠ [] := by
      have hh := (hs v hv).2.1
      intro h'
      rw [h',List.length_nil] at hh
      omega
    have h₁ := few_heads hu he (fun v hv => ⟨(hs v hv).1,hne v hv,(hs v hv).2.2.1⟩)
    have h₂ := one_small h he (fun v hv => ⟨(hs v hv).1,hne v hv⟩)
    have hu' (p : ℕ) : ∑ v ∈ tails S p, heavyWeight T z v ≤ (1+8*H*z)^(n+1) := by
      rw [pow_succ']
      apply ih hH
      · intro v hv w hw
        exact (h _ (mem_tails.mp hv) _ (mem_tails.mp hw)).tail
      · intro v hv w hw
        have hp := ((hs _ (mem_tails.mp hv)).1.prime List.mem_cons_self).pos
        exact offset_cancel hp (he _ (mem_tails.mp hv) _ (mem_tails.mp hw))
      · intro v hv
        obtain ⟨hl,hlen,_,hw⟩ := hs _ (mem_tails.mp hv)
        exact ⟨hl.tail,Nat.succ.inj hlen,hw,(wordLog_tail v).trans hw⟩
    rw [heavy_fibers T z hne]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (head_sum hz h₁ h₂) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hu' p) (ite_nonneg zero_le_one hz)

theorem weighted_words {U H z : ℝ} (hu : 0 ≤ U) (hH : 0 ≤ H) (hz : 0 ≤ z)
    {S : Finset Hist} {T : Finset ℕ} {n : ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ T, 0 ≤ f p ∧ f p < 1)
    (he : ∀ v ∈ S, ∀ w ∈ S, offset v = offset w)
    (hs : ∀ v ∈ S, Legal v ∧ v.length = n ∧ wordLog v ≤ U ∧ wordLog v.tail ≤ H) :
    ∑ v ∈ S, heavyWeight T z v * inventory T f v ≤
      (1+8*U*z) * (1+8*H*z)^n * ∏ p ∈ T, (1-f p)⁻¹ := by
  refine inventory_bound T (by positivity) hf (fun v hv => (hs v hv).2.1.le) ?_
  intro A hA ha
  exact fixed_inventory hu hH hz ha (fun v hv w hw => he _ (hA hv) _ (hA hw))
    (fun v hv => hs _ (hA hv))

end
end Runs
end

/- Tariff -/
section
open Finset Real Filter
open scoped Topology
namespace Runs
noncomputable section

def table (r : ℕ) := Icc 2 (r^8)
def tariff (κ : ℝ) (r p : ℕ) :=
  if p < r^5 then (2/5:ℝ) * log p else (1/2 + κ)*log p

def largePrice (κ : ℝ) (r : ℕ) := (4+κ)*log r
def price (κ : ℝ) (r p : ℕ) := if p ∈ table r then tariff κ r p else largePrice κ r
def codeCost (κ : ℝ) (r : ℕ) (v : Hist) := (v.map (price κ r)).sum

def zetaCap (κ : ℝ) := ∑' p : ℕ, (p:ℝ)^(-(1+κ/2))
def rankin (κ : ℝ) (r : ℕ) := ∏ p ∈ table r, (1-exp (-tariff κ r p))⁻¹

theorem cap_series {κ : ℝ} (hk : 0 < κ) (S : Finset ℕ) :
    ∑ p ∈ S, (p:ℝ)^(-(1+κ/2)) ≤ zetaCap κ :=
  (summable_nat_rpow.mpr (by linarith : -(1+κ/2) < -1)).sum_le_tsum S (fun _ _ => by positivity)

theorem tariff_majorant {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100)
    {r p : ℕ} (_hr : 0 < r) (hp : p ∈ table r) :
    (1+κ/2)*log p - tariff κ r p ≤ (4-κ)*log r := by
  obtain ⟨h₀,hu⟩ := mem_Icc.mp hp
  have hx : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hl := log_natCast_nonneg r
  rw [tariff]
  split
  · rename_i hs
    have he := log_le_log hx (by exact_mod_cast hs.le : (p:ℝ) ≤ (r:ℝ)^5)
    rw [log_pow] at he
    push_cast at he
    linarith only [he,hl,mul_le_mul_of_nonneg_left he hk.le,
      mul_le_mul_of_nonneg_right hk' hl]
  · have he := log_le_log hx (by exact_mod_cast hu : (p:ℝ) ≤ (r:ℝ)^8)
    rw [log_pow] at he
    push_cast at he
    linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1/2-κ/2),mul_nonneg hk.le hl]

theorem tariff_bd {κ : ℝ} (hk : 0 < κ) {r p : ℕ} (hp : p ∈ table r) :
    0 < exp (-tariff κ r p) ∧ exp (-tariff κ r p) ≤ 5/6 := by
  have hx : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
  have he := log_two_bounds.1.trans (log_le_log (by norm_num) hx)
  have ha : 1/5 ≤ tariff κ r p := by
    rw [tariff]
    split <;> nlinarith [mul_nonneg hk.le (log_natCast_nonneg p)]
  refine ⟨exp_pos _,?_⟩
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (tariff κ r p)]

theorem log_inv_loss {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 5/6) :
    log ((1-x)⁻¹) ≤ 6*x := by
  have hu : 0 < 1-x := by linarith
  refine (log_le_sub_one_of_pos (inv_pos.mpr hu)).trans ?_
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hu]
  nlinarith

theorem rankin_pos {κ : ℝ} (hk : 0 < κ) (r : ℕ) : 0 < rankin κ r :=
  prod_pos fun _ hp => inv_pos.mpr (sub_pos.mpr ((tariff_bd hk hp).2.trans_lt (by norm_num)))

theorem rankin_le {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) {r : ℕ} (hr : 0 < r) :
    log (rankin κ r) ≤ 6 * exp ((4-κ)*log r) * zetaCap κ := by
  unfold rankin
  rw [log_prod (fun _ hp => (inv_pos.mpr (sub_pos.mpr
    ((tariff_bd hk hp).2.trans_lt (by norm_num : (5:ℝ)/6 < 1)))).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_series hk (table r)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb⟩ := tariff_bd hk hp
  refine (log_inv_loss ha.le hb).trans ?_
  have h₁ := (mem_Icc.mp hp).1
  have h₂ : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [mul_assoc,rpow_def_of_pos h₂,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [tariff_majorant hk hk' hr hp]))
    (by positivity)

theorem decay_tendsto {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun r : ℕ => exp (-κ*log r)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
    (neg_neg_of_pos hk))

theorem exp_quartic {r : ℕ} (hr : 0 < r) (κ : ℝ) :
    exp ((4-κ)*log r) = (r:ℝ)^4 * exp (-κ*log r) := by
  rw [show (4-κ)*log r = ((4:ℕ):ℝ)*log r + -κ*log r by push_cast;ring,
    exp_add,exp_nat_mul,exp_log (by positivity)]

theorem large_scale {r : ℕ} (hr : 0 < r) (κ : ℝ) :
    (r:ℝ)^4 * exp (-largePrice κ r) = exp (-κ*log r) := by
  rw [show -κ*log r = ((4:ℕ):ℝ)*log r + -largePrice κ r by unfold largePrice;push_cast;ring,
    exp_add,exp_nat_mul,exp_log (by positivity)]

end
end Runs
end

/- Record -/
section
open Finset Real Filter
open scoped Topology
namespace Runs
noncomputable section

theorem rankin_small {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) :
    ∀ᶠ r : ℕ in atTop, log (rankin κ r) ≤ κ*r^4 := by
  have he := ((decay_tendsto hk).const_mul (6*zetaCap κ)).eventually_lt_const
    (show (6*zetaCap κ)*0 < κ by simpa using hk)
  filter_upwards [he,eventually_gt_atTop 0] with r hu hr
  refine (rankin_le hk hk' hr).trans ?_
  rw [exp_quartic hr]
  linarith only [mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ (r:ℝ)^4)]

theorem first_cost {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, log (1+8*((r:ℝ)^4)^2*exp (-largePrice κ r)) ≤ κ*r^4 := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk).eventually
      (eventually_ge_atTop 13)] with r hr h₁
  have h₂ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hu : (r:ℝ)^4 * exp (-largePrice κ r) ≤ 1 := by
    rw [large_scale hr,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (log_natCast_nonneg _)
  have hh : (1:ℝ) + 8*((r:ℝ)^4)^2*exp (-largePrice κ r) ≤ 9*r^4 := by
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (r:ℝ)^4),
      show 1 ≤ (r:ℝ)^4 from one_le_pow₀ h₂]
  refine (log_le_log (by positivity) hh).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  have h₃ : (r:ℝ) ≤ (r:ℝ)^3 := by simpa using pow_le_pow_right₀ h₂ (show 1 ≤ 3 by omega)
  have h₄ : 1 ≤ (r:ℝ)^3 := one_le_pow₀ h₂
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 9),log_le_self (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (r:ℝ)^3)]

theorem later_cost {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ 3*r^4 →
      (n:ℝ)*log (1+8*(r:ℝ)^4*exp (-largePrice κ r)) ≤ κ*r^4 := by
  filter_upwards [(decay_tendsto hk).eventually_lt_const (by positivity : 0 < κ/24),
    eventually_gt_atTop 0] with r hl hr
  intro n hn
  rw [mul_assoc (8:ℝ),large_scale hr]
  have h' := log_le_sub_one_of_pos (by positivity : 0 < 1 + 8*exp (-κ*log r))
  have h₁ : log (1 + 8*exp (-κ*log r)) ≤ κ/3 := by linarith
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hn hk.le]

theorem code_weight (κ : ℝ) (r : ℕ) (v : Hist) :
    heavyWeight (table r) (exp (-largePrice κ r)) v *
      inventory (table r) (fun p => exp (-tariff κ r p)) v = exp (-codeCost κ r v) := by
  induction v with
  | nil => simp [inventory,heavyWeight,codeCost]
  | cons p v ih =>
    have he : codeCost κ r (p::v) = price κ r p + codeCost κ r v := by simp [codeCost]
    rw [he,neg_add,exp_add,← ih,heavyWeight,inventory_cons,price]
    split <;> ring

theorem code_bound {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) :
    ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ) (S : Finset Hist), (n:ℝ) ≤ 3*r^4 →
      (∀ v ∈ S, Legal v ∧ v.length = n ∧ wordLog v ≤ ((r:ℝ)^4)^2 ∧ wordLog v.tail ≤ (r:ℝ)^4) →
      (∀ v ∈ S, ∀ w ∈ S, offset v = offset w) →
      ∑ v ∈ S, exp (-codeCost κ r v) ≤ exp (3*κ*r^4) := by
  filter_upwards [first_cost hk,later_cost hk,rankin_small hk hk'] with r h₁ h₂ h₃
  intro n S hn hs he
  have hf (p : ℕ) (hp : p ∈ table r) : 0 ≤ exp (-tariff κ r p) ∧ exp (-tariff κ r p) < 1 :=
    ⟨(tariff_bd hk hp).1.le,(tariff_bd hk hp).2.trans_lt (by norm_num)⟩
  simp only [← code_weight]
  refine (weighted_words (by positivity) (by positivity) (exp_pos (-largePrice κ r)).le hf he hs).trans ?_
  have h₄ := rankin_pos hk r
  change _ * rankin κ r ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) h₄.ne',
    log_mul (by positivity) (by positivity),log_pow]
  linarith [h₂ n hn]

end
end Runs
end

/- Ink -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def Marked (r p : ℕ) : Prop :=
  r^5 ≤ p ∧ p ≤ r^12 ∨ (r:ℝ)^3 ≤ log p ∧ log p ≤ ((r:ℝ)^4)^2

def ink (P : ℕ → Prop) (v : Hist) :=
  (v.map (fun p : ℕ => if P p then log p else 0)).sum

structure Useful (η : ℝ) (r : ℕ) (v : Hist) : Prop where
  legal : Legal v
  lower : (r:ℝ)^4 ≤ wordLog v
  upper : wordLog v ≤ ((r:ℝ)^4)^2
  tail : wordLog v.tail ≤ (r:ℝ)^4
  clear : η * wordLog v ≤ ink (fun p => ¬ Marked r p) v

theorem ink_cons (P : ℕ → Prop) (p : ℕ) (v : Hist) :
    ink P (p::v) = (if P p then log p else 0) + ink P v := by simp [ink]

theorem ink_append (P : ℕ → Prop) (v w : Hist) :
    ink P (v++w) = ink P v + ink P w := by simp [ink]

theorem ink_reverse (P : ℕ → Prop) (v : Hist) : ink P v.reverse = ink P v := by simp [ink]

theorem ink_nn (P : ℕ → Prop) (v : Hist) : 0 ≤ ink P v := by
  induction v with
  | nil => exact le_rfl
  | cons p v ih =>
    rw [ink_cons]
    exact add_nonneg (ite_nonneg (log_natCast_nonneg _) le_rfl) ih

theorem ink_compl (P : ℕ → Prop) (v : Hist) :
    ink P v + ink (fun p => ¬ P p) v = wordLog v := by
  induction v with
  | nil => simp [ink,wordLog]
  | cons p v ih =>
    rw [ink_cons,ink_cons,wordLog_cons]
    by_cases hp : P p <;> simp only [hp,if_true,not_true,not_false_eq_true,if_false] <;> linarith

theorem ink_le (P : ℕ → Prop) (v : Hist) : ink P v ≤ wordLog v := by
  rw [← ink_compl P]
  exact le_add_of_nonneg_right (ink_nn _ _)

theorem ink_mem {P : ℕ → Prop} {p : ℕ} {v : Hist} (h : p ∈ v) (hp : P p) :
    log p ≤ ink P v := by
  induction v with
  | nil => simp at h
  | cons q v ih =>
    rw [ink_cons]
    rcases List.mem_cons.mp h with rfl|hu
    · rw [if_pos hp]; exact le_add_of_nonneg_right (ink_nn _ _)
    · exact (ih hu).trans (le_add_of_nonneg_left (ite_nonneg (log_natCast_nonneg _) le_rfl))

theorem ink_mono {P Q : ℕ → Prop} (hf : ∀ p, P p → Q p) (v : Hist) : ink P v ≤ ink Q v := by
  induction v with
  | nil => exact le_rfl
  | cons p v ih =>
    rw [ink_cons,ink_cons]
    apply add_le_add _ ih
    by_cases hp : P p
    · rw [if_pos hp,if_pos (hf p hp)]
    · rw [if_neg hp];exact ite_nonneg (log_natCast_nonneg p) le_rfl

theorem peak_ink (r : ℕ) (v : Hist) :
    peak v ≤ ink (fun p => (r:ℝ)^3 ≤ log p) v + r^3 := by
  by_cases hv : v = []
  · subst v; simp [peak,ink]
  obtain ⟨p,hp,he⟩ := peak_mem hv
  rw [he]
  rcases le_total ((r:ℝ)^3) (log p) with hl|hl
  · exact (ink_mem hp (P := fun p => (r:ℝ)^3 ≤ log p) hl).trans
      (le_add_of_nonneg_right (by positivity))
  · exact hl.trans (le_add_of_nonneg_left (ink_nn _ _))

theorem Useful.length {η : ℝ} {r : ℕ} {v : Hist} (h : Useful η r v) (hr : 0 < r) :
    (v.length:ℝ) ≤ 3*r^4 := by
  have hu := h.tail
  have ha : (1:ℝ) ≤ (r:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r from hr))
  cases v with
  | nil => simp
  | cons p v =>
    rw [List.tail_cons] at hu
    rw [List.length_cons,Nat.cast_succ]
    linarith [h.legal.tail.len_le]

theorem Useful.letter {η : ℝ} {r p : ℕ} {v : Hist} (h : Useful η r v) (hp : p ∈ v) :
    p ≤ ⌊exp (((r:ℝ)^4)^2)⌋₊ :=
  Nat.le_floor ((h.legal.mem_bound hp).trans (exp_le_exp.mpr h.upper))

end
end Runs
end

/- Price -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem big_length {r : ℕ} (hr : 8 ≤ r) : 48*log r < (r:ℝ)^3 := by
  have h₁ : (8:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (48:ℝ) < (r:ℝ)^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right h₂ (by linarith : (0:ℝ) < r),log_le_self (Nat.cast_nonneg r)]

theorem big_letter {r p : ℕ} (hr : 8 ≤ r) (hl : (r:ℝ)^3 ≤ log p) :
    r^12 < p := by
  have h₀ : 0 < p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith [big_length hr,log_natCast_nonneg r]
  by_contra! he
  have hu := log_le_log (by positivity) (by exact_mod_cast he : (p:ℝ) ≤ (r:ℝ)^12)
  rw [log_pow] at hu
  push_cast at hu
  linarith [big_length hr,log_natCast_nonneg r]

theorem low_log {r p n : ℕ} (hr : 0 < r) (hp : r^n < p) :
    (n:ℝ)*log r ≤ log p := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hp.le)

theorem mark_disjoint {r : ℕ} (hr : 8 ≤ r) (p : ℕ) (h : Marked r p) : ¬ Marked (r^4) p := by
  have h₀ : 1 < r := by omega
  have hr' : (1:ℝ) < r := by exact_mod_cast h₀
  intro he
  rcases h with ⟨_,hb⟩|⟨ha,hb⟩ <;> rcases he with ⟨hc,hd⟩|⟨hc,hd⟩
  · rw [← pow_mul] at hc
    exact (pow_lt_pow_right₀ h₀ (by norm_num : 12 < 4*5)).not_ge (hc.trans hb)
  · have hf := big_letter (r := r^4) (by
      exact hr.trans (by simpa using pow_le_pow_right₀ h₀.le (show 1 ≤ 4 by omega))) hc
    rw [← pow_mul] at hf
    exact hf.not_ge (hb.trans (pow_le_pow_right₀ h₀.le (by norm_num)))
  · have hp : 0 < p := (pow_pos (pow_pos (by omega : 0 < r) 4) 5).trans_le hc
    have hl := log_le_log (by positivity) (by exact_mod_cast hd : (p:ℝ) ≤ ((r:ℝ)^4)^12)
    rw [log_pow,log_pow] at hl
    push_cast at hl
    linarith [big_length hr]
  · rw [Nat.cast_pow] at hc
    exact (pow_lt_pow_right₀ (one_lt_pow₀ hr' (by norm_num : (4:ℕ) ≠ 0))
      (by norm_num : (2:ℕ) < 3)).not_ge (hc.trans hb)

theorem price_half {κ : ℝ} (hk : 0 < κ) {r p : ℕ} (hr : 0 < r) (hp : p.Prime) :
    price κ r p ≤ (1/2+κ)*log p := by
  have hu := log_natCast_nonneg p
  simp only [price,table,mem_Icc,hp.two_le,true_and]
  split
  · unfold tariff
    split <;> nlinarith [mul_nonneg hk.le hu]
  · rename_i he
    have hl := low_log hr (not_le.mp he)
    push_cast at hl
    unfold largePrice
    nlinarith [mul_le_mul_of_nonneg_left hl hk.le, mul_nonneg hk.le (log_natCast_nonneg r)]

theorem price_clear {κ : ℝ} (hk' : κ ≤ 1/100) {r p : ℕ}
    (hr : 0 < r) (hp : p.Prime) (hm : ¬ Marked r p) :
    price κ r p ≤ 2/5*log p := by
  rcases lt_or_ge p (r^5) with hl|hl
  · have hu := hl.le.trans (pow_le_pow_right₀ (show 1 ≤ r from hr) (by norm_num : 5 ≤ 8))
    rw [price,if_pos (show p ∈ table r from mem_Icc.mpr ⟨hp.two_le,hu⟩),tariff,if_pos hl]
  · have hu : r^12 < p := lt_of_not_ge (fun he => hm (Or.inl ⟨hl,he⟩))
    have he := low_log hr hu
    push_cast at he
    have hne : p ∉ table r := fun h => hu.not_ge ((mem_Icc.mp h).2.trans
      (pow_le_pow_right₀ (show 1 ≤ r from hr) (by norm_num)))
    rw [price,if_neg hne,largePrice]
    nlinarith [mul_le_mul_of_nonneg_right hk' (log_natCast_nonneg r),log_natCast_nonneg r]

theorem price_peak {κ : ℝ} (hk : 0 < κ) {r p : ℕ} (hr : 8 ≤ r)
    (hL : largePrice κ r ≤ κ*(r:ℝ)^3) (hs : (r:ℝ)^3 ≤ log p) :
    price κ r p ≤ κ*log p := by
  have hne : p ∉ table r := fun h => (big_letter hr hs).not_ge
    ((mem_Icc.mp h).2.trans (pow_le_pow_right₀ (by omega : 1 ≤ r) (by norm_num)))
  rw [price,if_neg hne]
  exact hL.trans (mul_le_mul_of_nonneg_left hs hk.le)

end
end Runs
end

/- Saving -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem saved_letter {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) {r p : ℕ} (hr : 8 ≤ r)
    (hp : p.Prime) (hL : largePrice κ r ≤ κ*(r:ℝ)^3) (hU : log p ≤ ((r:ℝ)^4)^2) :
    price κ r p ≤ (1/2+κ)*log p - (if ¬ Marked r p then log p else 0)/10 -
      (if (r:ℝ)^3 ≤ log p then log p else 0)/2 := by
  by_cases he : (r:ℝ)^3 ≤ log p
  · have hm : Marked r p := Or.inr ⟨he,hU⟩
    rw [if_pos he,if_neg (not_not.mpr hm)]
    linarith only [price_peak hk hr hL he]
  rw [if_neg he]
  by_cases hm : Marked r p
  · rw [if_neg (not_not.mpr hm)]
    linarith only [price_half hk (by omega : 0 < r) hp]
  · rw [if_pos hm]
    linarith only [price_clear hk' (by omega : 0 < r) hp hm,
      mul_nonneg hk.le (log_natCast_nonneg p)]

theorem saved_cost {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) {r : ℕ}
    (hr : 8 ≤ r) (hL : largePrice κ r ≤ κ*(r:ℝ)^3) {v : Hist} (hv : Legal v)
    (hU : wordLog v ≤ ((r:ℝ)^4)^2) :
    codeCost κ r v ≤ (1/2+κ)*wordLog v - ink (fun p => ¬ Marked r p) v / 10 -
      ink (fun p => (r:ℝ)^3 ≤ log p) v / 2 := by
  induction v with
  | nil => simp [codeCost,wordLog,ink]
  | cons p v ih =>
    have hp := hv.prime List.mem_cons_self
    have hu := ((log_le_peak (v := p::v) List.mem_cons_self).trans (peak_le _)).trans hU
    have hi := ih hv.tail ((wordLog_tail (p::v)).trans hU)
    have hc : codeCost κ r (p::v) = price κ r p + codeCost κ r v := by simp [codeCost]
    rw [hc,wordLog_cons,ink_cons,ink_cons]
    have hj := saved_letter hk hk' hr hp hL hu
    by_cases hm : ¬ Marked r p <;> by_cases hs : (r:ℝ)^3 ≤ log p <;>
      simp only [hm,hs,if_true,if_false] at hj ⊢ <;> linarith only [hi,hj]

theorem large_ready {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, largePrice κ r ≤ κ*(r:ℝ)^3 ∧ (r:ℝ)^3 ≤ κ*r^4 := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk).eventually
      (eventually_ge_atTop (4+κ))] with r hr he
  have hh : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have h₁ := pow_le_pow_right₀ hh (show (2:ℕ) ≤ 3 by omega)
  constructor
  · unfold largePrice
    linarith only [mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg r))
      (show 0 ≤ 4+κ by positivity),mul_le_mul_of_nonneg_right he (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left h₁ hk.le]
  · have hu : 1 ≤ κ*r := by linarith
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (r:ℝ)^3)]

theorem useful_saving {κ η : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) (he : 2000*κ ≤ η) :
    ∀ᶠ r : ℕ in atTop, ∀ v : Hist, Useful η r v →
      codeCost κ r v ≤ wordLog v/2 - peak v/2 - 100*κ*wordLog v := by
  filter_upwards [large_ready hk,eventually_ge_atTop 8] with r hh hr
  intro v hv
  have hs := saved_cost hk hk' hr hh.1 hv.legal hv.upper
  linarith only [hs,peak_ink r v,hv.clear,hh.2,
    mul_le_mul_of_nonneg_right he (wordLog_nn v),
    mul_le_mul_of_nonneg_left hv.lower hk.le,mul_nonneg hk.le (wordLog_nn v)]

theorem saved_mass {κ : ℝ} {v w : Hist} {r s : ℕ}
    (hm : pathMass v w ≤ exp (-(1-3*κ)*wordLog v))
    (hc : codeCost κ r v ≤ wordLog v/2 - peak v/2 - 100*κ*wordLog v)
    (hk : 0 < κ) (hs : (s:ℝ) ≤ wordLog v + peak v) :
    pathMass v w ≤ exp (-codeCost κ r v) * exp (-(1/2+40*κ)*s) := by
  rw [← exp_add]
  refine hm.trans (exp_le_exp.mpr ?_)
  linarith only [hc,hs,mul_le_mul_of_nonneg_left hs hk.le,
    mul_le_mul_of_nonneg_left (peak_le v) hk.le,mul_nonneg hk.le (wordLog_nn v)]

end
end Runs
end

/- Bin -/
section
open Finset Real Filter
namespace Runs
noncomputable section

def bin (v : Hist) := ⌊wordLog v + peak v⌋₊

def binLimit (r s : ℕ) : ℕ := ⌊3 * (r:ℝ)^4 * exp (s+1)⌋₊ + 1

theorem bin_floor (v : Hist) : (bin v:ℝ) ≤ wordLog v + peak v :=
  Nat.floor_le (add_nonneg (wordLog_nn v) (peak_nn v))

theorem bin_ceil (v : Hist) : wordLog v + peak v < bin v + (1:ℝ) :=
  Nat.lt_floor_add_one _

theorem Useful.bin_range {η : ℝ} {r : ℕ} {v : Hist} (hv : Useful η r v) :
    (r:ℝ)^4 < bin v + (1:ℝ) ∧ (bin v:ℝ) ≤ 2*((r:ℝ)^4)^2 := by
  constructor
  · linarith [bin_ceil v,hv.lower,peak_nn v]
  · linarith [bin_floor v,hv.upper,peak_le v]

theorem Useful.bin_le {η : ℝ} {r : ℕ} {v : Hist} (hv : Useful η r v) : bin v ≤ 2*r^8 := by
  have he := hv.bin_range.2
  rw [← pow_mul] at he
  exact_mod_cast he

theorem Useful.length_le {η : ℝ} {r : ℕ} {v : Hist} (hv : Useful η r v) (hr : 0 < r) :
    v.length ≤ 3*r^4 := by exact_mod_cast hv.length hr

theorem Useful.offset_lt {η : ℝ} {r : ℕ} {v : Hist} (hv : Useful η r v) (hr : 0 < r) :
    offset v < binLimit r (bin v) := by
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  exact hv.legal.offset_le.trans
    (mul_le_mul (hv.length hr) (exp_le_exp.mpr (bin_ceil v).le) (exp_pos _).le (by positivity))

theorem bin_logs {r : ℕ} (hr : 0 < r) (s : ℕ) :
    (s:ℝ) ≤ log (binLimit r s) ∧ log (binLimit r s) ≤ s + 7 + 4*log r := by
  let x := 3 * (r:ℝ)^4 * exp (s+1)
  have he : (binLimit r s:ℝ) = (⌊x⌋₊:ℝ) + 1 := by rw [binLimit,Nat.cast_add,Nat.cast_one]
  have ha : 1 ≤ 3 * (r:ℝ)^4 := by
    have hh : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
    linarith [show 1 ≤ (r:ℝ)^4 from one_le_pow₀ hh]
  have h₁ : exp s ≤ x :=
    (exp_le_exp.mpr (show (s:ℝ) ≤ s+1 by linarith)).trans
      (le_mul_of_one_le_left (exp_pos _).le ha)
  have h₂ : 1 ≤ x := (one_le_exp_iff.mpr (Nat.cast_nonneg s)).trans h₁
  have h₃ : x < (binLimit r s:ℝ) := by rw [he];exact Nat.lt_floor_add_one _
  have h₄ : (binLimit r s:ℝ) ≤ 2*x := by
    rw [he]
    linarith [Nat.floor_le (zero_le_one.trans h₂)]
  have hx := (exp_pos _).trans_le h₁
  refine ⟨(le_log_iff_exp_le (hx.trans h₃)).mpr (h₁.trans h₃.le),
    (log_le_log (hx.trans h₃) h₄).trans ?_⟩
  unfold x
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (by positivity),log_pow,log_exp]
  push_cast
  linarith [log_two_bounds.2,log_le_self (by norm_num : (0:ℝ) ≤ 3)]

theorem bin_large {r t s : ℕ} (ht : 8 ≤ t) (hr : t ≤ r) (hl : (r:ℝ)^4 < s+1) :
    (t:ℝ)^2 ≤ s ∧ (r:ℝ)^4 ≤ 2*s := by
  have ha : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ r := by exact_mod_cast hr
  have hc : (t:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by positivity) hb 2
  have hd : (64:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  rw [show (r:ℝ)^4 = ((r:ℝ)^2)^2 by ring] at hl ⊢
  constructor <;> nlinarith [sq_nonneg ((r:ℝ)^2-2)]

theorem bin_loglog {r s : ℕ} (hr : 8 ≤ r) (hs : (s:ℝ) ≤ 2*((r:ℝ)^4)^2) :
    log (log (binLimit r s)) ≤ 12*log r := by
  have ha : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hb := (bin_logs (r := r) (by omega) s).2
  have hc : (r:ℝ) ≤ (r:ℝ)^8 := by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (by norm_num : 1 ≤ 8)
  have hu : log (binLimit r s) ≤ (r:ℝ)^12 := by
    have he : (8:ℝ) ≤ (r:ℝ)^4 := ha.trans (by
      simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (by norm_num : 1 ≤ 4))
    linarith [log_le_self (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (r:ℝ)^8)]
  rcases (log_natCast_nonneg (binLimit r s)).eq_or_lt with h|h
  · rw [← h,log_zero]
    exact mul_nonneg (by norm_num) (log_natCast_nonneg r)
  · have he := log_le_log h hu
    rw [log_pow] at he
    push_cast at he
    exact he

end
end Runs
end

/- Room -/
section
open Finset Real Filter
namespace Runs
noncomputable section

structure BlockRoom (κ : ℝ) (t r : ℕ) : Prop where
  tmin : 8 ≤ t
  t_le : t ≤ r
  lo : 16 * log t ≤ κ * log r
  hi : 64 * log r ≤ κ * log ((2:ℝ)^t)

theorem future {A : ℕ → Prop} (h : ∀ᶠ r in atTop, A r) :
    ∀ᶠ t in atTop, ∀ r, t ≤ r → A r := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨m,fun _ h₁ _ h₂ => hm _ (h₁.trans h₂)⟩

theorem bin_precise {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, (r:ℝ)^4 < s+1 → log (binLimit r s) ≤ (1+κ)*s := by
  filter_upwards [eventually_ge_atTop 8,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk).eventually
      (eventually_ge_atTop 22)] with r hr he
  intro s hl
  have ha : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hb := (bin_large hr le_rfl hl).2
  have hc := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (show (2:ℕ) ≤ 4 by omega)
  linarith only [(bin_logs (r := r) (by omega) s).2,ha,log_le_self (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left (hc.trans hb) hk.le]

theorem bin_exponent {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) {r s : ℕ}
    (hu : log (binLimit r s) ≤ (1+κ)*s) :
    (1/2+5*κ)*log (binLimit r s) ≤ (1/2+6*κ)*s := by
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/2+5*κ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg s)

theorem bin_card {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, BlockRoom κ t r → ∀ s : ℕ, (r:ℝ)^4 < s+1 →
      (s:ℝ) ≤ 2*((r:ℝ)^4)^2 → ∀ w : Hist,
        ((exceptional t (binLimit r s) w).card:ℝ) ≤ exp ((1/2+6*κ)*s) := by
  filter_upwards [probe_estimate hk (by linarith),future (bin_precise hk)] with t ha hb
  intro r h s hl hu w
  have hr := h.tmin.trans h.t_le
  have hx := (bin_large h.tmin h.t_le hl).1.trans ((bin_logs (r := r) (by omega) s).1)
  have hy : log (log (binLimit r s)) ≤ κ*log ((2:ℝ)^t)/2 := by
    linarith only [bin_loglog hr hu,h.hi,log_natCast_nonneg r]
  exact (ha _ hx hy w).trans (exp_le_exp.mpr (bin_exponent hk hk' (hb _ h.t_le _ hl)))

theorem bin_probe {r t : ℕ} (ht : 8 ≤ t) (hr : t ≤ r)
    (hlog : 14*log r ≤ log ((2:ℝ)^t)) : (6:ℝ)*r^4*t^9 ≤ 2^t := by
  have ha : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r:ℝ) := by linarith
  have hc : (r:ℝ)^14 ≤ (2:ℝ)^t := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast
    exact hlog
  refine le_trans ?_ hc
  rw [show (r:ℝ)^14 = r * r^4 * r^9 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (pow_le_pow_left₀ (by positivity) hb 9) (by positivity) (by positivity)

theorem BlockRoom.length {κ : ℝ} (hk' : κ ≤ 1/100) {t r : ℕ} (h : BlockRoom κ t r) :
    (3:ℝ)*r^4 / probeFloor t ≤ 1 / (2*(t:ℝ)^2) := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h.tmin
  have hul : 14*log r ≤ log ((2:ℝ)^t) := by
    have hu := mul_le_mul_of_nonneg_right hk' (log_nonneg
      (show 1 ≤ (2:ℝ)^t from one_le_pow₀ (by norm_num)))
    linarith only [h.hi,hu,log_natCast_nonneg r]
  have hm := bin_probe h.tmin h.t_le hul
  rw [div_le_div_iff₀ (probe_pos ht) (by positivity),one_mul,probeFloor,
    le_div_iff₀ (by positivity)]
  linarith only [hm]

theorem bin_final {κ : ℝ} {r s : ℕ} (hk : 0 < κ) (hr : (r:ℝ)^4 ≤ 2*s) :
    exp ((1/2+6*κ)*s) * (exp (3*κ*r^4) * exp (-(1/2+40*κ)*s)) ≤ exp (-κ*r^4) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hr hk.le,mul_nonneg hk.le (Nat.cast_nonneg s)]

theorem path_ready {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, (r:ℝ)^2 ≤ κ*r^4 := by
  filter_upwards [eventually_ge_atTop 1,large_ready hk] with r hr h
  exact (pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r) (by norm_num : 2 ≤ 3)).trans h.2

end
end Runs
end

/- Bins -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def words (B : ℕ) : ℕ → Finset Hist
  | 0 => {[]}
  | n+1 => (range (B+1)).biUnion (fun p => (words B n).image (List.cons p))

theorem mem_words {n B : ℕ} {v : Hist} :
    v ∈ words B n ↔ v.length = n ∧ ∀ p ∈ v, p ≤ B := by
  induction n generalizing v with
  | zero => cases v <;> simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons p v =>
      simp only [words,mem_biUnion,mem_range,mem_image,ih,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,Nat.lt_succ_iff]
      constructor
      · rintro ⟨q,hq,w,⟨hn,hw⟩,rfl,rfl⟩
        exact ⟨hn,hq,hw⟩
      · rintro ⟨hn,hp,hv⟩
        exact ⟨p,hp,v,⟨hn,hv⟩,rfl,rfl⟩

def bound (r : ℕ) := ⌊exp (((r:ℝ)^4)^2)⌋₊

def binSet (η : ℝ) (r n s : ℕ) :=
  (words (bound r) n).filter (fun v => Useful η r v ∧ bin v = s)

theorem mem_binSet {η : ℝ} {r n s : ℕ} {v : Hist} :
    v ∈ binSet η r n s ↔ Useful η r v ∧ v.length = n ∧ bin v = s := by
  rw [binSet,mem_filter,mem_words]
  exact ⟨fun h => ⟨h.2.1,h.1.1,h.2.2⟩,
    fun h => ⟨⟨h.2.1,fun _ hp => h.1.letter hp⟩,h.1,h.2.2⟩⟩

def qualifies (κ : ℝ) (t r : ℕ) (v w : Hist) : Prop :=
  Good (recent v w) ∧ charges t (bound r) v.length (recent v w) ≤ κ*r^4 ∧
    badBlock t (probeFloor t) (recent v w) = 1

theorem bin_exceptional {κ η : ℝ} (hk' : κ ≤ 1/100) {t r n s : ℕ} {v w : Hist}
    (h : BlockRoom κ t r) (hv : v ∈ binSet η r n s) (hf : qualifies κ t r v w) :
    offset v ∈ exceptional t (binLimit r s) w := by
  obtain ⟨hu,_,rfl⟩ := mem_binSet.mp hv
  have ht := h.tmin
  have hr : 0 < r := lt_of_lt_of_le (by omega) h.t_le
  exact offset_in_exceptional ht hu.legal
    ((div_le_div_of_nonneg_right (hu.length hr) (probe_pos (by omega : 0 < t)).le).trans
      (h.length hk')) hf.2.2 (hu.offset_lt hr)

theorem fiber_control {S : Finset Hist} {T : Finset ℕ} {f : Hist → ℝ} {M : ℝ}
    (ho : ∀ v ∈ S, offset v ∈ T)
    (h : ∀ C ∈ T, ∑ v ∈ S with offset v = C, f v ≤ M) :
    ∑ v ∈ S, f v ≤ (T.card:ℝ)*M := by
  rw [← sum_fiberwise_of_maps_to ho f,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

end
end Runs
end

/- Concentration -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem bin_weight {κ η : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) (he : 2000*κ ≤ η) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, BlockRoom κ t r → ∀ n s : ℕ, ∀ w : Hist,
      (∑ v ∈ binSet η r n s with qualifies κ t r v w, pathMass v w) ≤ exp (-κ*r^4) := by
  filter_upwards [bin_card hk hk',future (code_bound hk hk'),future (path_ready hk),
    future (useful_saving hk hk' he)] with t ha hb hc hd
  intro r h n s w
  let S := (binSet η r n s).filter (fun v => qualifies κ t r v w)
  change ∑ v ∈ S, pathMass v w ≤ _
  rcases S.eq_empty_or_nonempty with he₀|⟨v₀,hv₀⟩
  · rw [he₀,sum_empty]
    exact (exp_pos _).le
  have hS (v : Hist) (hv : v ∈ S) : v ∈ binSet η r n s ∧ qualifies κ t r v w :=
    mem_filter.mp hv
  obtain ⟨hu,hn,hs⟩ := mem_binSet.mp (hS _ hv₀).1
  have ht := h.tmin
  have hr : 0 < r := lt_of_lt_of_le (by omega) h.t_le
  have hl := hu.bin_range
  rw [hs] at hl
  have hlen : (n:ℝ) ≤ 3*r^4 := by rw [← hn]; exact hu.length hr
  have hm := ha r h s hl.1 hl.2 w
  have ho : ∀ v ∈ S, offset v ∈ exceptional t (binLimit r s) w :=
    fun v hv => bin_exceptional hk' h (hS v hv).1 (hS v hv).2
  let M := exp (3*κ*r^4) * exp (-(1/2+40*κ)*s)
  refine (fiber_control (M := M) ho ?_).trans
    ((mul_le_mul_of_nonneg_right hm (by unfold M; positivity)).trans
    (bin_final hk (bin_large ht h.t_le hl.1).2))
  intro C _
  let T := S.filter (fun v => offset v = C)
  have hT (v : Hist) (hv : v ∈ T) : v ∈ S ∧ offset v = C := mem_filter.mp hv
  have hU (v : Hist) (hv : v ∈ T) := mem_binSet.mp (hS v (hT v hv).1).1
  have hcode := hb r h.t_le n T hlen
    (fun v hv => ⟨(hU v hv).1.legal,(hU v hv).2.1,(hU v hv).1.upper,(hU v hv).1.tail⟩)
    (fun v hv u hu' => (hT v hv).2.trans (hT u hu').2.symm)
  unfold M
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcode (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨hu',_,hs'⟩ := hU v hv
  obtain ⟨hg,hc',_⟩ := (hS v (hT v hv).1).2
  have hp := path_bound hg (by omega : 0 < t) hk h.lo (hc r h.t_le) hu'.lower
    (fun _ hp' => hu'.letter hp') hc'
  exact saved_mass hp (hd r h.t_le _ hu') hk (hs' ▸ bin_floor v)

end
end Runs
end

/- Event -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def ev (P : Hist → Prop) (w : Hist) : ℝ := if P w then 1 else 0

theorem ev_bd (P : Hist → Prop) : BoundedObs (ev P) := (BoundedObs.const 1).ite P

theorem ev_nn (P : Hist → Prop) (w : Hist) : 0 ≤ ev P w :=
  ite_nonneg zero_le_one le_rfl

theorem ev_hit {P : Hist → Prop} {w : Hist} (h : P w) : ev P w = 1 := if_pos h

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem ev_union (h : StationaryFair E D) {ι : Type} (S : Finset ι) {P : Hist → Prop}
    (A : ι → Hist → Prop) (ha : ∀ w, Good w → P w → ∃ i ∈ S, A i w) :
    E (ev P) ≤ ∑ i ∈ S, E (ev (A i)) := by
  rw [← mean_sum E S (fun i => ev (A i))]
  apply h.mono (ev_bd P) (BoundedObs.sum S (fun i => ev (A i)) (fun i _ => ev_bd _))
  intro w p hw
  unfold ev
  by_cases hp : P (p::w)
  · obtain ⟨i,hi,hq⟩ := ha _ hw hp
    have he := single_le_sum (f := fun j => ev (A j) (p::w))
      (fun j _ => ev_nn _ _) hi
    rw [ev_hit hq] at he
    rw [if_pos hp]
    exact he
  · rw [if_neg hp]
    exact sum_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)

theorem ev_count (h : StationaryFair E D) {ι : Type} (S : Finset ι) {P : Hist → Prop}
    (A : ι → Hist → Prop) (ha : ∀ w, Good w → P w → ∃ i ∈ S, A i w)
    {M : ℝ} (hm : ∀ i ∈ S, E (ev (A i)) ≤ M) : E (ev P) ≤ (S.card:ℝ)*M := by
  rw [← nsmul_eq_mul]
  exact (h.ev_union S A ha).trans (sum_le_card_nsmul _ _ _ hm)

theorem ev_pair (h : StationaryFair E D) {P Q R : Hist → Prop}
    (ha : ∀ w, Good w → P w → Q w ∨ R w) : E (ev P) ≤ E (ev Q) + E (ev R) := by
  rw [← mean_add]
  apply h.mono (ev_bd P) ((ev_bd Q).add (ev_bd R))
  intro w p hw
  by_cases hp : P (p::w)
  · rw [ev_hit hp]
    rcases ha _ hw hp with he|he
    · rw [ev_hit he]
      exact le_add_of_nonneg_right (ev_nn R _)
    · rw [ev_hit he]
      exact le_add_of_nonneg_left (ev_nn Q _)
  · rw [ev,if_neg hp]
    exact add_nonneg (ev_nn _ _) (ev_nn _ _)

theorem ev_markov (h : StationaryFair E D) {f : Hist → ℝ} (hf : BoundedObs f)
    (hf₀ : ∀ w, Good w → 0 ≤ f w) {c : ℝ} (hc : 0 < c) :
    E (ev (fun w => c < f w)) ≤ E f / c := by
  rw [le_div_iff₀ hc,mul_comm,← mean_mul]
  apply h.mono ((BoundedObs.const c).mul (ev_bd _)) hf
  intro w p hw
  simp only [ev,mul_ite,mul_one,mul_zero]
  split
  · exact le_of_lt (by assumption)
  · exact hf₀ _ hw

theorem ev_drop (h : StationaryFair E D) (n : ℕ) (P : Hist → Prop) :
    E (ev (fun w => P (w.drop n))) = E (ev P) := h.drop (ev_bd P) n

theorem ev_words (h : StationaryFair E D) (S : Finset Hist)
    (A : Hist → Hist → Prop) {M : ℝ}
    (hm : ∀ w, Good w → ∑ v ∈ S, pathMass v w * ev (A v) w ≤ M) :
    E (ev (fun u => ∃ v ∈ S, ∃ w, u = recent v w ∧ A v w)) ≤ M := by
  let f := fun v => ev (A v)
  refine le_trans ?_ (h.word_sum_bound S (f := f) (fun _ _ => ev_bd _) hm)
  apply h.mono (ev_bd _) (BoundedObs.sum S (fun v => cylinder v (f v))
    (fun v _ => cylinder_bd v (ev_bd _)))
  intro w p _
  have nn (v : Hist) (_ : v ∈ S) : 0 ≤ cylinder v (f v) (p::w) :=
    cylinder_nn v (ev_nn _) _
  rw [ev]
  split
  · rename_i hx
    obtain ⟨v,hv,u,hu,hq⟩ := hx
    have he := single_le_sum nn hv
    rw [hu,cylinder_hit] at he
    rw [hu]
    exact (ev_hit hq).ge.trans he
  · exact sum_nonneg nn

end StationaryFair
end
end Runs
end

/- SumBins -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem bin_decay {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ r : ℕ in atTop, exp (-κ*r^4) ≤ 1/(r:ℝ)^24 := by
  filter_upwards [eventually_ge_atTop 8,(((tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
    hk).eventually (eventually_ge_atTop 24)] with r hr he
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast (show (1:ℕ) ≤ r by omega)
  have hp : 0 < (r:ℝ) := by linarith
  have hs : 24 * log r ≤ κ*(r:ℝ)^4 := by
    linarith only [log_le_self (Nat.cast_nonneg r),mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (by norm_num : 2 ≤ 4)) hk.le]
  rw [neg_mul,exp_neg,one_div]
  apply inv_anti₀ (by positivity)
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  exact hs

theorem poly_decay {t r : ℕ} (ht : 8 ≤ t) (hr : t ≤ r) :
    ((3:ℝ)*r^4+1)*(2*r^8+1)*(1/(r:ℝ)^24) ≤ 1/(t:ℝ)^10 := by
  have ha : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have h₁ : (1:ℝ) ≤ r := by linarith
  have h₂ : (12:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  have h₃ : 3*(r:ℝ)^4+1 ≤ 4*r^4 := by linarith [show 1 ≤ (r:ℝ)^4 from one_le_pow₀ h₁]
  have h₄ : 2*(r:ℝ)^8+1 ≤ 3*r^8 := by linarith [show 1 ≤ (r:ℝ)^8 from one_le_pow₀ h₁]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he := mul_le_mul (mul_le_mul h₃ h₄ (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) hb 10) (by positivity) (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (r:ℝ)^22)]

def binEvent (κ η : ℝ) (t r n s : ℕ) (u : Hist) : Prop :=
  ∃ v ∈ binSet η r n s, ∃ w, u = recent v w ∧ qualifies κ t r v w

def usefulEvent (κ η : ℝ) (t r : ℕ) (u : Hist) : Prop :=
  ∃ v w, Useful η r v ∧ u = recent v w ∧ qualifies κ t r v w

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem sum_bins (h : StationaryFair E D) {κ η : ℝ} (hk : 0 < κ)
    (hk' : κ ≤ 1/100) (he : 2000*κ ≤ η) :
    ∀ᶠ t : ℕ in atTop, ∀ r, BlockRoom κ t r → E (ev (usefulEvent κ η t r)) ≤ 1/(t:ℝ)^10 := by
  filter_upwards [bin_weight hk hk' he,future (bin_decay hk)] with t hw hd
  intro r hb
  have hr := hb.tmin.trans hb.t_le
  let I := range (3*r^4+1) ×ˢ range (2*r^8+1)
  have ha : E (ev (usefulEvent κ η t r)) ≤ (I.card:ℝ) * exp (-κ*r^4) := by
    apply h.ev_count I (fun a => binEvent κ η t r a.1 a.2)
    · rintro _ _ ⟨v,w,hv,rfl,hq⟩
      exact ⟨(v.length,bin v),mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hv.length_le (by omega))),
          mem_range.mpr (Nat.lt_succ_of_le hv.bin_le)⟩,
        v,mem_binSet.mpr ⟨hv,rfl,rfl⟩,w,rfl,hq⟩
    · intro a _
      apply h.ev_words (binSet η r a.1 a.2) (qualifies κ t r)
      intro w _
      simp only [ev,mul_ite,mul_one,mul_zero,← sum_filter]
      exact hw r hb _ _ _
  simp only [I,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (hd r hb.t_le) (by positivity)).trans
    (poly_decay hb.tmin hb.t_le))

end StationaryFair
end
end Runs
end

/- Errors -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem BlockRoom.lower {κ : ℝ} (hk' : κ ≤ 1/100) {t r : ℕ} (h : BlockRoom κ t r) :
    (t:ℝ)^16 ≤ r := by
  have ht := h.tmin
  have hr := ht.trans h.t_le
  have hp : 0 < t := by omega
  have hq : 0 < r := by omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [h.lo,log_natCast_nonneg r,mul_le_mul_of_nonneg_right hk' (log_natCast_nonneg r)]

theorem constants_ready (D : ℝ) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ t : ℕ in atTop, 3*D ≤ κ*(t:ℝ)^6 ∧ 6*D ≤ (t:ℝ)^6 := by
  have hf := (tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0) (α := ℝ)).comp
    tendsto_natCast_atTop_atTop
  exact ((hf.const_mul_atTop hk).eventually (eventually_ge_atTop _)).and
    (hf.eventually (eventually_ge_atTop _))

def highCharges (κ : ℝ) (t r : ℕ) (w : Hist) := κ*(r:ℝ)^4 < charges t (bound r) (3*r^4) w
def highJump (r : ℕ) (w : Hist) :=
  ∃ j < 3*r^4, ((r:ℝ)^4)^2/2 < log ((w.drop j).headD 1)

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem charge_error (h : StationaryFair E D) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ t : ℕ in atTop, ∀ r, BlockRoom κ t r → E (ev (highCharges κ t r)) ≤ 1/(t:ℝ)^10 := by
  filter_upwards [constants_ready D hk] with t hs
  intro r hb
  have ht := hb.tmin
  have hr := ht.trans hb.t_le
  have hp : 0 < t := by omega
  have hq : 0 < r := by omega
  refine (h.ev_markov (bounded_charges t (bound r) (3*r^4))
    (fun w _ => charge_nn _ _ _ w) (by positivity : 0 < κ*(r:ℝ)^4)).trans ?_
  refine (div_le_div_of_nonneg_right (h.charge_cost _ _ _) (by positivity)).trans ?_
  push_cast
  rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs.1
    (by positivity : 0 ≤ (r:ℝ)^4*(t:ℝ)^10)]

theorem jump_one (h : StationaryFair E D) {H : ℝ} (hH : 0 < H) :
    E (ev (fun w => H^2/2 < log (w.headD 1))) ≤ 2*D/H^2 := by
  let f := fun w : Hist => fee (H^2) (w.headD 1)
  have hf : BoundedObs f := ⟨H^2,fun w => fee_bd (by positivity) _⟩
  have hn (w : Hist) (_ : Good w) : 0 ≤ f w :=
    le_min (log_natCast_nonneg _) (by positivity)
  have hh : H^2/2 < H^2 := by linarith [sq_pos_of_pos hH]
  have he : (fun w : Hist => H^2/2 < log (w.headD 1)) = (fun w : Hist => H^2/2 < f w) := by
    funext w
    simp only [f,fee,lt_min_iff,hh,and_true]
  rw [he]
  refine (h.ev_markov hf hn (by positivity : 0 < H^2/2)).trans ?_
  refine (div_le_div_of_nonneg_right (h.cost _ (by positivity)) (by positivity)).trans ?_
  apply le_of_eq
  ring

theorem jump_error (h : StationaryFair E D) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ r, BlockRoom κ t r → E (ev (highJump r)) ≤ 1/(t:ℝ)^10 := by
  filter_upwards [constants_ready D hk] with t hs
  intro r hb
  have ht := hb.tmin
  have hr := ht.trans hb.t_le
  have hp : 0 < t := by omega
  have hq : 0 < r := by omega
  let P := fun w : Hist => ((r:ℝ)^4)^2/2 < log (w.headD 1)
  have he : E (ev (highJump r)) ≤ ((range (3*r^4)).card:ℝ)*(2*D/((r:ℝ)^4)^2) := by
    apply h.ev_count _ (fun i w => P (w.drop i))
    · rintro w _ ⟨i,hi,hx⟩
      exact ⟨i,mem_range.mpr hi,hx⟩
    · intro i _
      rw [h.ev_drop i P]
      exact h.jump_one (by positivity)
  rw [card_range] at he
  push_cast at he
  refine he.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (t:ℝ)^16 ≤ (r:ℝ)^4 := (hb.lower hk').trans (by
    simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ r by omega) : (1:ℝ) ≤ r)
      (by norm_num : 1 ≤ 4))
  linarith only [mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ (r:ℝ)^4*(t:ℝ)^10),
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (r:ℝ)^4)]

end StationaryFair
end
end Runs
end

/- Crossing -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem take_recent (w : Hist) (n : ℕ) : recent (w.take n).reverse (w.drop n) = w := by
  simp [recent]

theorem Good.take {w : Hist} (hw : Good w) (n : ℕ) : Legal (w.take n).reverse :=
  ⟨w.drop n,by rwa [take_recent]⟩

theorem take_last {w : Hist} {n : ℕ} (hn : n < w.length) :
    (w.take (n+1)).reverse = (w.drop n).headD 1 :: (w.take n).reverse := by
  rw [List.take_succ_eq_append_getElem hn,List.reverse_append,List.headD_eq_head?]
  simp [List.head?_drop,hn]

theorem first_pass {w : Hist} {n : ℕ} (hw : Good w) {H : ℝ} (hH : 0 < H)
    (hn : n ≤ w.length) (h : 2*H ≤ (n:ℝ)) :
    ∃ j < n, wordLog (w.take j) < H ∧ H ≤ wordLog (w.take (j+1)) := by
  have he := (hw.take n).len_le
  rw [List.length_reverse,List.length_take,min_eq_left hn,wordLog_reverse] at he
  have hu : H ≤ wordLog (w.take n) := by linarith
  have hx : ∃ i : ℕ, H ≤ wordLog (w.take i) := ⟨n,hu⟩
  have hs := Nat.find_spec hx
  have hm := Nat.find_min' hx hu
  cases hh : Nat.find hx with
  | zero =>
    rw [hh] at hs
    simp [wordLog] at hs
    linarith
  | succ j =>
    rw [hh] at hs
    exact ⟨j,by omega,lt_of_not_ge (Nat.find_min hx (by omega : j < _)),hs⟩

theorem crossing {r : ℕ} (hr : 8 ≤ r) {w : Hist} (hw : Good w)
    (hn : 3*r^4 ≤ w.length) (he : ¬ highJump r w) :
    ∃ v u : Hist, w = recent v u ∧ v.length ≤ 3*r^4 ∧ (r:ℝ)^4 ≤ wordLog v ∧
      wordLog v ≤ ((r:ℝ)^4)^2 ∧ wordLog v.tail ≤ (r:ℝ)^4 := by
  have ha : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hb : 2 ≤ (r:ℝ)^4 := by
    have hc : (r:ℝ) ≤ (r:ℝ)^4 := by
      simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (by norm_num : 1 ≤ 4)
    linarith
  have hd : 2*(r:ℝ)^4 ≤ ((3*r^4:ℕ):ℝ) := by push_cast; linarith
  obtain ⟨j,hj,hl,hu⟩ := first_pass hw (by positivity) hn hd
  have hs := take_last (w := w) (hj.trans_le hn)
  have hp : log ((w.drop j).headD 1) ≤ ((r:ℝ)^4)^2/2 :=
    le_of_not_gt (fun hx => he ⟨j,hj,hx⟩)
  refine ⟨(w.take (j+1)).reverse,w.drop (j+1),(take_recent w _).symm,?_,?_,?_,?_⟩
  · rw [List.length_reverse,List.length_take]
    omega
  · rwa [wordLog_reverse]
  · rw [hs,wordLog_cons,wordLog_reverse]
    nlinarith [sq_nonneg ((r:ℝ)^4-1)]
  · rw [hs,List.tail_cons,wordLog_reverse]
    exact hl.le

def Concentrated (η : ℝ) (r : ℕ) (w : Hist) : Prop :=
  ∃ v u : Hist, w = recent v u ∧ Legal v ∧ (r:ℝ)^4 ≤ wordLog v ∧
    wordLog v ≤ ((r:ℝ)^4)^2 ∧ ink (fun p => ¬ Marked r p) v < η*wordLog v

theorem crossing_split {r t : ℕ} {η κ : ℝ} (hr : 8 ≤ r) {w : Hist} (hw : Good w)
    (hn : 3*r^4 ≤ w.length) (hc : ¬ highCharges κ t r w)
    (hb : badBlock t (probeFloor t) w = 1) (he : ¬ highJump r w) :
    Concentrated η r w ∨ usefulEvent κ η t r w := by
  obtain ⟨v,u,rfl,hv,hl,hu,ht⟩ := crossing hr hw hn he
  rcases lt_or_ge (ink (fun p => ¬ Marked r p) v) (η*wordLog v) with hx|hx
  · exact Or.inl ⟨v,u,rfl,⟨u,hw⟩,hl,hu,hx⟩
  · exact Or.inr ⟨v,u,⟨⟨u,hw⟩,hl,hu,ht,hx⟩,rfl,hw,
      (charge_mono t (bound r) hv _).trans (le_of_not_gt hc),hb⟩

end
end Runs
end

/- Scale -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def missed (η : ℝ) (t r : ℕ) (w : Hist) :=
  badBlock t (probeFloor t) w = 1 ∧ ¬ Concentrated η r w

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem ev_short (h : StationaryFair E D) (n : ℕ) :
    E (ev (fun w => w.length < n)) = 0 := by
  have he : ev (fun w => w.length < n) = (fun w => if w.length < n then (1:ℝ) else 0) := by
    funext w
    by_cases ha : w.length < n <;> simp [ev,ha]
  rw [he,h.short]

theorem scale_estimate (h : StationaryFair E D) {η κ : ℝ} (hk : 0 < κ)
    (hk' : κ ≤ 1/100) (he : 2000*κ ≤ η) :
    ∀ᶠ t : ℕ in atTop, ∀ r, BlockRoom κ t r → E (ev (missed η t r)) ≤ 3/(t:ℝ)^10 := by
  filter_upwards [h.charge_error hk,h.jump_error hk hk',h.sum_bins hk hk' he] with t h₁ h₂ h₃
  intro r hb
  let A := fun w => highJump r w ∨ usefulEvent κ η t r w
  let B := fun w => highCharges κ t r w ∨ A w
  have ha : E (ev A) ≤ E (ev (highJump r)) + E (ev (usefulEvent κ η t r)) :=
    h.ev_pair (fun _ _ h' => h')
  have hc : E (ev B) ≤ E (ev (highCharges κ t r)) + E (ev A) :=
    h.ev_pair (fun _ _ h' => h')
  have hd : E (ev (missed η t r)) ≤ E (ev (fun w => w.length < 3*r^4)) + E (ev B) := by
    apply h.ev_pair
    rintro w hw ⟨hx,hy⟩
    by_cases hn : w.length < 3*r^4
    · exact Or.inl hn
    right
    by_cases hq : highCharges κ t r w
    · exact Or.inl hq
    right
    by_cases hj : highJump r w
    · exact Or.inl hj
    exact Or.inr ((crossing_split (hb.tmin.trans hb.t_le) hw (not_lt.mp hn) hq hx hj).resolve_left hy)
  rw [h.ev_short] at hd
  have hs : 3/(t:ℝ)^10 = 3*(1/(t:ℝ)^10) := by ring
  linarith only [hs,ha,hc,hd,h₁ r hb,h₂ r hb,h₃ r hb]

end StationaryFair
end
end Runs
end

/- TraceSum -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def traceSum (f : Hist → ℝ) (m : ℕ) (w : Hist) := ∑ i ∈ range m, f (w.drop i)

theorem trace_add (f : Hist → ℝ) (m n : ℕ) (w : Hist) :
    traceSum f (m+n) w = traceSum f m w + traceSum f n (w.drop m) := by
  simp only [traceSum,sum_range_add,List.drop_drop]

theorem trace_succ (f : Hist → ℝ) (m : ℕ) (w : Hist) :
    traceSum f (m+1) w = traceSum f m w + f (w.drop m) := by
  rw [traceSum,sum_range_succ]
  rfl

theorem trace_cons (f : Hist → ℝ) (m : ℕ) (w : Hist) :
    traceSum f (m+1) w = f w + traceSum f m w.tail := by
  rw [add_comm,trace_add]
  simp [traceSum]

theorem trace_nn {f : Hist → ℝ} (hf : ∀ w, 0 ≤ f w) (m : ℕ) (w : Hist) :
    0 ≤ traceSum f m w := sum_nonneg (fun _ _ => hf _)

theorem trace_mono {f : Hist → ℝ} (hf : ∀ w, 0 ≤ f w) {m n : ℕ} (hm : m ≤ n) (w : Hist) :
    traceSum f m w ≤ traceSum f n w :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => hf _)

theorem trace_ev (P : Hist → Prop) (m : ℕ) (w : Hist) : traceSum (ev P) m w ≤ m := by
  refine (sum_le_card_nsmul (range m) _ (1:ℝ) (fun i _ => ?_)).trans ?_
  · rw [ev]
    split <;> norm_num
  · rw [card_range,nsmul_eq_mul,mul_one]

theorem trace_sub {P Q : Hist → Prop} (hp : ∀ w, P w → Q w) (m : ℕ) (w : Hist) :
    traceSum (ev P) m w ≤ traceSum (ev Q) m w := by
  refine sum_le_sum fun i _ => ?_
  by_cases he : P (w.drop i)
  · rw [ev_hit he,ev_hit (hp _ he)]
  · exact (show ev P (w.drop i) = 0 from if_neg he).le.trans (ev_nn _ _)

theorem bounded_trace {f : Hist → ℝ} (hf : BoundedObs f) (m : ℕ) : BoundedObs (traceSum f m) :=
  BoundedObs.sum (range m) (fun i w => f (w.drop i)) (fun _ _ => hf.comp _)

theorem StationaryFair.trace_mean {E : Mean} {D : ℝ} (h : StationaryFair E D)
    {f : Hist → ℝ} (hf : BoundedObs f) (m : ℕ) : E (traceSum f m) = (m:ℝ)*E f := by
  unfold traceSum
  rw [mean_sum,← nsmul_eq_mul,← card_range m,← sum_const,card_range]
  exact sum_congr rfl (fun i _ => h.drop hf i)

end
end Runs
end

/- Paint -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def paint (r : ℕ) (w : Hist) : ℝ :=
  if Marked r (w.headD 1) then fee (((r:ℝ)^4)^2) (w.headD 1) else 0

theorem paint_bd (r : ℕ) (w : Hist) :
    0 ≤ paint r w ∧ paint r w ≤ fee (((r:ℝ)^4)^2) (w.headD 1) := by
  have ha : 0 ≤ fee (((r:ℝ)^4)^2) (w.headD 1) :=
    le_min (log_natCast_nonneg _) (by positivity)
  unfold paint
  split
  · exact ⟨ha,le_rfl⟩
  · exact ⟨le_rfl,ha⟩

theorem bounded_paint (r : ℕ) : BoundedObs (paint r) := by
  have hf : BoundedObs (fun w => fee (((r:ℝ)^4)^2) (w.headD 1)) :=
    ⟨_,fun _ => fee_bd (by positivity) _⟩
  exact hf.ite _

theorem StationaryFair.paint_cost {E : Mean} {D : ℝ} (h : StationaryFair E D) (r : ℕ) :
    E (paint r) ≤ D :=
  (h.mono (bounded_paint r)
    ⟨((r:ℝ)^4)^2,fun w => fee_bd (by positivity) (w.headD 1)⟩
    (fun _ _ _ => (paint_bd _ _).2)).trans (h.cost _ (by positivity))

theorem paint_le (r : ℕ) (v w : Hist) : traceSum (paint r) v.length (recent v w) ≤ ink (Marked r) v := by
  induction v generalizing w with
  | nil => simp [traceSum,ink]
  | cons p v ih =>
    rw [List.length_cons,recent_cons,trace_succ,ink_cons,add_comm]
    refine add_le_add ?_ (ih _)
    have he : (recent v (p::w)).drop v.length = p::w := by simp [recent]
    rw [he]
    by_cases hp : Marked r p <;> simp [paint,fee,hp]

theorem paint_eq (r : ℕ) (v w : Hist) (h : wordLog v ≤ ((r:ℝ)^4)^2) :
    traceSum (paint r) v.length (recent v w) = ink (Marked r) v := by
  induction v generalizing w with
  | nil => simp [traceSum,ink]
  | cons p v ih =>
    have ht : wordLog v ≤ ((r:ℝ)^4)^2 := (wordLog_tail (p::v)).trans h
    rw [wordLog_cons] at h
    have hp : log p ≤ ((r:ℝ)^4)^2 := by linarith [wordLog_nn v]
    rw [List.length_cons,recent_cons,trace_succ,ih _ ht,ink_cons,add_comm]
    simp [recent,paint,fee,hp]

theorem paint_gap {r : ℕ} (hr : 8 ≤ r) (v w : Hist) :
    traceSum (paint r) v.length (recent v w) ≤ ink (fun p => ¬ Marked (r^4) p) v :=
  (paint_le r v w).trans (ink_mono (mark_disjoint hr) v)

end
end Runs
end

/- Packing -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem pack_intervals {P : Hist → Prop} {f : Hist → ℝ} {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hf : ∀ w, 0 ≤ f w)
    (h : ∀ w, P w → ∃ j : ℕ, 0 < j ∧ traceSum (ev P) j w ≤ A*traceSum f j w ∧
      traceSum f j w ≤ L) (m : ℕ) (w : Hist) :
    traceSum (ev P) m w ≤ A*(traceSum f m w + L) := by
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hp : P w
    · obtain ⟨j,hj,ha,hb⟩ := h w hp
      rcases le_total m j with hm|hm
      · refine ((trace_mono (ev_nn P) hm w).trans ha).trans ?_
        exact mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_left (trace_nn hf m w))) hA
      · have ht := ih (m-j) (by omega) (w.drop j)
        rw [← Nat.add_sub_of_le hm,trace_add,trace_add]
        linarith only [ht,ha]
    · cases m with
      | zero => simpa [traceSum] using mul_nonneg hA hL
      | succ m =>
        rw [trace_cons,trace_cons,show ev P w = 0 from if_neg hp,zero_add]
        exact (ih m (by omega) w.tail).trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (le_add_of_nonneg_left (hf w)) _) hA)

theorem StationaryFair.pack_mean {E : Mean} {D : ℝ} (h : StationaryFair E D)
    {P : Hist → Prop} {r : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ m w, traceSum (ev P) m w ≤ A*(traceSum (paint r) m w + ((r:ℝ)^4)^2)) :
    E (ev P) ≤ A*(D+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((r:ℝ)^4)^2)
  have hm' : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have he := h.mono (bounded_trace (ev_bd P) m)
    ((BoundedObs.const A).mul ((bounded_trace (bounded_paint r) m).add
      (BoundedObs.const (((r:ℝ)^4)^2)))) (fun _ _ _ => hp _ _)
  rw [h.trace_mean (ev_bd P),mean_mul,mean_add,h.trace_mean (bounded_paint r),h.norm] at he
  apply le_of_mul_le_mul_left _ hm'
  refine he.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.paint_cost r) hm'.le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ hm.le) hA]

end
end Runs
end

/- Tier -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def tier (n i : ℕ) : ℕ := 2^(4^(n+i))
def gapTarget : ℝ := 1/(2:ℝ)^53
def packingWeight (i : ℕ) : ℝ := 4 * (1/(64:ℝ)^8)^i

theorem tier_succ (n i : ℕ) : tier n (i+1) = (tier n i)^4 := by
  rw [tier,tier,← add_assoc,pow_succ,← pow_mul]

theorem tier_min {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 256 ≤ tier n i := by
  have he : 4^2 ≤ (4:ℕ)^(n+i) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (show 256 ≤ (2:ℕ)^(4^2) by norm_num).trans (Nat.pow_le_pow_right (by decide) he)

theorem packing_nn (i : ℕ) : 0 ≤ packingWeight i := by unfold packingWeight; positivity

theorem packing_succ (i : ℕ) : packingWeight (i+1) = packingWeight i / (64:ℝ)^8 := by
  unfold packingWeight
  rw [pow_succ]
  ring

theorem tier_gap {r : ℕ} (hr : 256 ≤ r) :
    ((r:ℝ)^4)^2 ≤ gapTarget * (((r^4:ℕ):ℝ)^4) := by
  have ha : (256:ℝ) ≤ r := by exact_mod_cast hr
  have hb : (2:ℝ)^53 ≤ (r:ℝ)^8 :=
    (show (2:ℝ)^53 ≤ (256:ℝ)^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ha 8)
  rw [gapTarget,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (r:ℝ)^8)]

theorem positive_word {v : Hist} {r : ℕ} (hr : 0 < r) (hl : (r:ℝ)^4 ≤ wordLog v) :
    0 < v.length := by
  cases v with
  | nil =>
    have hp : (0:ℝ) < (r:ℝ)^4 := by positivity
    exact (hp.not_ge (by simpa [wordLog] using hl)).elim
  | cons p v => simp

theorem first_tier {v : Hist} {r : ℕ} (h : Legal v)
    (he : ink (fun p => ¬ Marked r p) v < gapTarget * wordLog v) :
    (v.length:ℝ) ≤ 4*ink (Marked r) v := by
  unfold gapTarget at he
  linarith only [he,ink_compl (Marked r) v,h.len_le,wordLog_nn v]

theorem transfer_tier {v w : Hist} {r : ℕ} (hr : 256 ≤ r) (hl : ((r^4:ℕ):ℝ)^4 ≤ wordLog v)
    (he : ink (fun p => ¬ Marked (r^4) p) v < gapTarget * wordLog v) :
    traceSum (paint r) v.length (recent v w) + ((r:ℝ)^4)^2 ≤ ink (Marked (r^4)) v / (64:ℝ)^8 := by
  have hs := (tier_gap hr).trans (mul_le_mul_of_nonneg_left hl
    (by unfold gapTarget; positivity : 0 ≤ gapTarget))
  unfold gapTarget at he hs
  linarith only [he,hs,paint_gap (r := r) (by omega) v w,wordLog_nn v,ink_compl (Marked (r^4)) v]

end
end Runs
end

/- Nested -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

def nested (n i : ℕ) (w : Hist) : Prop :=
  ∀ j ≤ i, Concentrated gapTarget (tier n j) w

theorem nested_pack {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : ∀ m w,
    traceSum (ev (nested n i)) m w ≤ packingWeight i *
      (traceSum (paint (tier n i)) m w + (((tier n i:ℝ)^4)^2)) := by
  induction i with
  | zero =>
    refine pack_intervals (packing_nn 0) (by positivity) (fun w => (paint_bd _ w).1) ?_
    intro w hw
    obtain ⟨v,u,rfl,hv,hl,hu,he⟩ := hw 0 le_rfl
    refine ⟨v.length,positive_word ((by norm_num : 0 < 256).trans_le (tier_min hn 0)) hl,?_⟩
    rw [paint_eq _ _ _ hu]
    exact ⟨(trace_ev _ _ _).trans (by simpa [packingWeight] using first_tier hv he),
      (ink_le _ _).trans hu⟩
  | succ i ih =>
    refine pack_intervals (packing_nn _) (by positivity) (fun w => (paint_bd _ w).1) ?_
    intro w hw
    obtain ⟨v,u,rfl,_,hl,hu,he⟩ := hw (i+1) le_rfl
    refine ⟨v.length,positive_word ((by norm_num : 0 < 256).trans_le (tier_min hn _)) hl,?_⟩
    rw [paint_eq _ _ _ hu]
    refine ⟨?_,(ink_le _ _).trans hu⟩
    have hs : ∀ w, nested n (i+1) w → nested n i w :=
      fun _ hw' j hj => hw' j (by omega)
    refine (trace_sub hs _ _).trans ((ih _ _).trans ?_)
    rw [tier_succ] at hl he ⊢
    rw [packing_succ,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (transfer_tier (tier_min hn i) hl he) (packing_nn i)

theorem StationaryFair.nested_bd {E : Mean} {D : ℝ} (h : StationaryFair E D) {n : ℕ}
    (hn : 2 ≤ n) (i : ℕ) : E (ev (nested n i)) ≤ packingWeight i * (D+1) :=
  h.pack_mean (packing_nn i) (nested_pack hn i)

end
end Runs
end

/- Select -/
section
open Finset Real Filter
namespace Runs
noncomputable section

theorem tier_log (n i : ℕ) : log (tier n i) = (4:ℝ)^(n+i)*log 2 := by
  rw [tier,Nat.cast_pow,log_pow]
  push_cast
  rfl

theorem level_limit : Tendsto (Nat.log 64) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (64^b)] with t ht
  exact Nat.le_log_of_pow_le (by norm_num) ht

theorem tier_space {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 96*((n:ℝ)+1) ≤ κ*(4:ℝ)^n ∧ 64*(16:ℝ)^n ≤ κ*(64:ℝ)^n := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
    hk).eventually (eventually_ge_atTop 96),
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_mul_atTop
      hk).eventually (eventually_ge_atTop 64)] with n ha hb
  constructor
  · have h : (n:ℝ)+1 ≤ (2:ℝ)^n :=
      by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,← mul_assoc]
    exact mul_le_mul ha h (by positivity) (by positivity)
  · rw [show (64:ℝ)^n = 4^n*16^n by rw [← mul_pow]; norm_num,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem tier_select {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ i ≤ Nat.log 64 t, BlockRoom κ t (tier (Nat.log 64 t) i) := by
  filter_upwards [eventually_ge_atTop 8,level_limit.eventually (tier_space hk)] with t ht hs
  intro i hi
  let n := Nat.log 64 t
  have hp : 0 < t := by omega
  have ht₁ : (64:ℝ)^n ≤ t := by exact_mod_cast Nat.pow_log_le_self 64 hp.ne'
  have ht₂ : (t:ℝ) < 64^(n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 64) t
  have hl : (4:ℝ)^n ≤ (4:ℝ)^(n+i) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : (4:ℝ)^(n+i) ≤ (16:ℝ)^n := by
    rw [show (16:ℝ) = 4*4 by norm_num,mul_pow,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh : 16*log t ≤ κ*log (tier n i) := by
    have he := log_le_log (by positivity) ht₂.le
    rw [log_pow,show (64:ℝ) = 2^6 by norm_num,log_pow] at he
    push_cast at he
    rw [tier_log,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hs.1.trans (mul_le_mul_of_nonneg_left hl hk.le)) (log_nonneg (by norm_num)))
    linarith only [he]
  have h₁ : 64*log (tier n i) ≤ κ*log ((2:ℝ)^t) := by
    rw [tier_log,log_pow,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)).trans hs.2).trans
        (mul_le_mul_of_nonneg_left ht₁ hk.le)) (log_nonneg (by norm_num))
  refine ⟨ht,?_,hh,h₁⟩
  have hge : log t ≤ log (tier n i) := by
    linarith only [hh,log_natCast_nonneg t,log_natCast_nonneg (tier n i),
      mul_le_mul_of_nonneg_right hk' (log_natCast_nonneg (tier n i))]
  have hr : 0 < tier n i := by unfold tier; positivity
  have ht' : (t:ℝ) ≤ (tier n i:ℝ) := (log_le_log_iff (by positivity) (by positivity)).mp hge
  exact_mod_cast ht'

end
end Runs
end

/- Join -/
section
open Finset Real Filter
open scoped Classical
namespace Runs
noncomputable section

theorem bad_identity (t : ℕ) :
    badBlock t (probeFloor t) = ev (fun w => badBlock t (probeFloor t) w = 1) := by
  funext w
  by_cases ha : bandMass t + 2/(t:ℝ)^2 < blockHazard t (probeFloor t) w <;> simp [ev,badBlock,ha]

theorem packing_decay {n t : ℕ} (ht : 0 < t) (hn : t < 64^(n+1)) :
    packingWeight n ≤ (4*64^8:ℝ)/(t:ℝ)^8 := by
  have hp : (t:ℝ) ≤ 64^(n+1) := by exact_mod_cast hn.le
  rw [pow_succ] at hp
  unfold packingWeight
  rw [div_pow,one_pow,← pow_mul,mul_comm 8 n,pow_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (by positivity) hp 8
  rw [mul_pow] at he
  linarith only [he]

theorem poly_error {n t : ℕ} (ht : 0 < t) (hn : n < t) :
    ((n:ℝ)+1)*(3/(t:ℝ)^10) ≤ 3/(t:ℝ)^8 := by
  have h₁ : (n:ℝ)+1 ≤ t := by exact_mod_cast hn
  have h₂ : (t:ℝ) ≤ (t:ℝ)^2 := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast ht : (1:ℝ) ≤ t) (by norm_num : 1 ≤ 2)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity : 0 ≤ (t:ℝ)^8)]

theorem errors_decay (D : ℝ) :
    ∀ᶠ t : ℕ in atTop, packingWeight (Nat.log 64 t)*(D+1) +
      ((Nat.log 64 t:ℝ)+1)*(3/(t:ℝ)^10) ≤ 1/(t:ℝ)^7 := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((4*64^8)*(|D|+1)+3))] with t ht he
  have h₁ := packing_decay ht (Nat.lt_pow_succ_log_self (by norm_num : 1 < 64) t)
  have h₂ := poly_error ht (Nat.log_lt_self 64 ht.ne')
  have ha := mul_le_mul_of_nonneg_left (show D+1 ≤ |D|+1 by linarith [le_abs_self D])
    (packing_nn (Nat.log 64 t))
  have hb := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ |D|+1)
  refine (add_le_add (ha.trans hb) h₂).trans ?_
  rw [div_mul_eq_mul_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (t:ℝ)^7)]

namespace StationaryFair
variable {E : Mean} {D : ℝ}

theorem combine (h : StationaryFair E D) {n t : ℕ} (hn : 2 ≤ n)
    (hm : ∀ i ≤ n, E (ev (missed gapTarget t (tier n i))) ≤ 3/(t:ℝ)^10) :
    E (badBlock t (probeFloor t)) ≤ packingWeight n * (D+1) + (n+1)*(3/(t:ℝ)^10) := by
  let Q := fun w => ∃ i ≤ n, missed gapTarget t (tier n i) w
  have hq : E (ev Q) ≤ ((range (n+1)).card:ℝ) * (3/(t:ℝ)^10) := by
    apply h.ev_count _ (fun i => missed gapTarget t (tier n i))
    · rintro _ _ ⟨i,hi,he⟩
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),he⟩
    · exact fun _ hi => hm _ (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [card_range,Nat.cast_succ] at hq
  rw [bad_identity]
  refine le_trans ?_ (add_le_add (h.nested_bd hn n) hq)
  apply h.ev_pair
  intro w _ hw
  by_cases h' : nested n n w
  · exact Or.inl h'
  unfold nested at h'
  push Not at h'
  obtain ⟨i,hi,he⟩ := h'
  exact Or.inr ⟨i,hi,hw,he⟩

theorem collapse (h : StationaryFair E D) :
    ∀ᶠ t : ℕ in atTop, E (badBlock t (probeFloor t)) ≤ 1/(t:ℝ)^7 := by
  let κ := gapTarget / 2000
  have hk : 0 < κ := by unfold κ gapTarget; norm_num
  have hk' : κ ≤ 1/100 := by unfold κ gapTarget; norm_num
  have he : 2000*κ ≤ gapTarget := by unfold κ; linarith
  filter_upwards [h.scale_estimate hk hk' he,tier_select hk hk',errors_decay D,
    level_limit.eventually (eventually_ge_atTop 2)] with t ha hb hc hd
  exact (h.combine hd (fun i hi => ha _ (hb i hi))).trans hc

end StationaryFair
end
end Runs
end

/- Answer -/
section
open OMA.S_oeis_a276770 Finset Real Filter Asymptotics
open scoped Topology
namespace Runs

theorem sublogarithmic {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, totalSteps n < c * n * log n := by
  by_contra hn
  have h : ∃ᶠ n : ℕ in atTop, c * n * log n ≤ totalSteps n :=
    fun hh => hn (hh.mono fun _ h' => lt_of_not_ge h')
  obtain ⟨_,hs⟩ := stationary_of_long hc h
  exact hs.no_concentration hs.collapse

/-- The summatory function has vanishing ratio to n log n. -/
theorem mean_order :
    IsLittleO atTop (fun n : ℕ => ((∑ k ∈ Icc 5 n, a k : ℕ):ℝ))
      (fun n : ℕ => (n:ℝ)*log n) := by
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [sublogarithmic hc] with n hn
  change ‖totalSteps n‖ ≤ c * ‖(n:ℝ)*log n‖
  rw [Real.norm_of_nonneg (totalSteps_nn _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (log_natCast_nonneg n)),← mul_assoc]
  exact hn.le

theorem normalized_limit :
    Tendsto (fun n : ℕ => ((∑ k ∈ Icc 5 n, a k : ℕ):ℝ) / ((n:ℝ)*log n)) atTop (𝓝 0) :=
  mean_order.tendsto_div_nhds_zero

theorem refutation :
    ¬ IsEquivalent atTop (fun n : ℕ => ((∑ k ∈ Icc 5 n, a k : ℕ):ℝ))
      (fun n : ℕ => (n:ℝ)*log n/2) := by
  intro he
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)*log n/2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < log n := log_pos (by linarith)
    have h₀ : (0:ℝ) < n := by linarith
    positivity
  have hl := (isEquivalent_iff_tendsto_one (hpos.mono fun _ hx => hx.ne')).mp he
  have hu := normalized_limit.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨n,h₁,h₂,h₃⟩ := (hu.and ((hl.eventually_const_lt
    (by norm_num : (1:ℝ)/2 < 1)).and hpos)).exists
  change 1/2 < totalSteps n / ((n:ℝ)*log n/2) at h₂
  change totalSteps n / ((n:ℝ)*log n) < 1/4 at h₁
  have hd : 0 < (n:ℝ)*log n := by linarith only [h₃]
  linarith only [(div_lt_iff₀ hd).mp h₁,(lt_div_iff₀ h₃).mp h₂]

end Runs
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276770.main) := by
  exact Runs.refutation
