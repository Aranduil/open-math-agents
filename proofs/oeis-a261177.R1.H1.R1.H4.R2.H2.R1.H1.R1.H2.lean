import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H1_R1

/- Delacorte, side 10. Printed label 84 must be in a corner even to tie
the record. The other 99 labels are unrestricted. We verify an integer
price certificate on 15 representatives, including invariance of every
coordinate grant and the forbidden-cell predicate. Credit Liuning Peng
(@Magicalliuning), AI-assisted with Codex. Hall argument adapted from our
#406313 and the variance framework with Antigravity. Nested divisor costs
are also used by Cameron-Lyons in the public Delacorte search. -/
/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace Force84Variance
variable {ι : Type*}

theorem coordinate (s : Finset ι) (x : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i)^2) := by
  have row (i : ι) :
      (∑ j ∈ s, (x i - x j)^2) =
      (s.card : ℤ)*(x i)^2 - (2*x i)*(∑ j ∈ s, x j) + ∑ j ∈ s, (x j)^2 := by
    calc
      _ = ∑ j ∈ s, ((x i)^2 - (2*x i)*x j + (x j)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ s, ((s.card : ℤ)*(x i)^2 - (2*x i)*(∑ j ∈ s, x j) + ∑ j ∈ s, (x j)^2) :=
      Finset.sum_congr rfl (fun i _ => row i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

theorem plane (s : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ((x i - x j)^2 + (y i - y j)^2)) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
      ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2)) := by
  simp only [Finset.sum_add_distrib]
  rw [coordinate, coordinate]
  ring

/-- Bounded-label formulation of the classical divisor expansion of the gcd. -/
theorem gcd_filtered (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) :
    Nat.gcd a b = ∑ d ∈ (Finset.range (bound+1)).filter (fun d => d ∣ a ∧ d ∣ b),
      Nat.totient d := by
  have h : (Nat.gcd a b).divisors =
      (Finset.range (bound+1)).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨by have := Nat.le_of_dvd ha hda; omega,
        hda, hd.trans (Nat.gcd_dvd_right a b)⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, (Nat.gcd_pos_of_pos_left b ha).ne'⟩
  rw [← h, Nat.sum_totient]

private theorem expand_term (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) (z : ℤ) :
    (Nat.gcd a b : ℤ) * z = ∑ d ∈ Finset.range (bound+1),
      if d ∣ a ∧ d ∣ b then (Nat.totient d : ℤ)*z else 0 := by
  rw [gcd_filtered a b bound ha hbound, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]

/-- The Delacorte ordered score splits exactly into squared-distance variances
for the subsets whose labels are divisible by each d. -/
theorem divisor_variance (s : Finset ι) (label : ι → ℕ) (x y : ι → ℤ)
    (bound : ℕ) (hl : ∀ i ∈ s, 0 < label i ∧ label i ≤ bound) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) *
      ((x i - x j)^2 + (y i - y j)^2)) =
    ∑ d ∈ Finset.range (bound+1),
      let t := s.filter (fun i => d ∣ label i)
      (Nat.totient d : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i)^2 + (y i)^2)) -
        ((∑ i ∈ t, x i)^2 + (∑ i ∈ t, y i)^2))) := by
  let z (i j : ι) : ℤ := (x i - x j)^2 + (y i - y j)^2
  let w (i j : ι) (d : ℕ) : ℤ :=
    if d ∣ label i ∧ d ∣ label j then (Nat.totient d : ℤ)*z i j else 0
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound+1), w i j d := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j _
      exact expand_term _ _ bound (hl i hi).1 (hl i hi).2 (z i j)
    _ = ∑ i ∈ s, ∑ d ∈ Finset.range (bound+1), ∑ j ∈ s, w i j d :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ d ∈ Finset.range (bound+1), ∑ i ∈ s, ∑ j ∈ s, w i j d := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      let t := s.filter (fun i => d ∣ label i)
      calc
        _ = (Nat.totient d : ℤ) * ∑ i ∈ t, ∑ j ∈ t, z i j := by
          simp only [Finset.mul_sum, t, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : d ∣ label i
          · simp [w, hi]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : d ∣ label j <;> simp [hj]
          · simp [w, hi]
        _ = _ := congrArg (fun v : ℤ => (Nat.totient d : ℤ)*v) (plane t x y)

/-- A divisor-moment formula for the exact upstream grid score, using the
original (undoubled) row and column coordinates. -/
def moments (n : ℕ) (b : Fin n × Fin n → ℕ) (bound : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (bound+1),
    let t := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => d ∣ b p)
    (Nat.totient d : ℤ) * ((t.card : ℤ) *
      (∑ p ∈ t, (((p.1 : ℕ) : ℤ)^2 + ((p.2 : ℕ) : ℤ)^2)) -
      ((∑ p ∈ t, ((p.1 : ℕ) : ℤ))^2 + (∑ p ∈ t, ((p.2 : ℕ) : ℤ))^2))

theorem via_moments (n : ℕ) (b : Fin n × Fin n → ℕ) (bound : ℕ)
    (hb : ∀ p, 0 < b p ∧ b p ≤ bound) :
    OMA.S_oeis_a261177.val n b = (moments n b bound).toNat := by
  let x (p : Fin n × Fin n) : ℤ := (p.1 : ℕ)
  let y (p : Fin n × Fin n) : ℤ := (p.2 : ℕ)
  let z (p q : Fin n × Fin n) : ℤ := (x p - x q)^2 + (y p - y q)^2
  let N : ℕ := ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, Nat.gcd (b p) (b q) * (z p q).toNat
  have hz (p q) : 0 ≤ z p q := by dsimp [z]; positivity
  have hcast : (N : ℤ) = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (Nat.gcd (b p) (b q) : ℤ) * z p q := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, Int.toNat_of_nonneg (hz _ _)]
  have h := divisor_variance Finset.univ b x y bound (fun p _ => hb p)
  have he : (N : ℤ) = 2 * moments n b bound := by
    rw [hcast, show (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (Nat.gcd (b p) (b q) : ℤ) * z p q) = _ from h]
    unfold moments
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [x, y]
    ring
  change N / 2 = (moments n b bound).toNat
  omega

end Force84Variance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace Force84

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Label (n : ℕ) := Fin (n * n)
def coord (n : ℕ) (i : Fin n) : ℤ := 2 * (i.val : ℤ) + 1 - n
def radius (n : ℕ) (c : Cell n) : ℤ := (coord n c.1)^2 + (coord n c.2)^2
def group (n d : ℕ) : Finset (Label n) :=
  Finset.univ.filter (fun i => d ∣ i.val + 1)
def mass (n d : ℕ) : ℤ :=
  if 1 < n*n/d then (d.totient : ℤ) * (n*n/d : ℕ) else 0
def weight (n : ℕ) (i : Label n) : ℤ :=
  ∑ d ∈ Finset.range (n*n+1), if d ∣ i.val+1 then mass n d else 0

/-- Divisor groups of size at most one have zero variance and are left out. -/
def penalty (n : ℕ) (p : Label n ≃ Cell n) (d : ℕ) : ℤ :=
  if 1 < n*n/d then (d.totient : ℤ) *
    ((∑ i ∈ group n d, coord n (p i).1)^2 + (∑ i ∈ group n d, coord n (p i).2)^2)
  else 0

private theorem reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → α → ℤ) :
    (∑ i : β, ∑ j : β, f (e.symm i) (e.symm j)) = ∑ a : α, ∑ b : α, f a b := by
  simp_rw [e.symm.sum_comp]
  exact e.symm.sum_comp (fun a => ∑ b, f a b)

private theorem short_moment {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (hs : s.card ≤ 1) :
    (s.card : ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
      ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2) = 0 := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Finset.card_eq_zero.mp h]
  · have h1 : s.card = 1 := by omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp

theorem ordered_eq (n : ℕ) (p : Label n ≃ Cell n)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d) :
    (∑ i : Label n, ∑ j : Label n, (Nat.gcd (i.val+1) (j.val+1) : ℤ) *
      ((coord n (p i).1 - coord n (p j).1)^2 + (coord n (p i).2 - coord n (p j).2)^2))
      = 2 * ((∑ i, weight n i * radius n (p i)) - ∑ d ∈ Finset.range (n*n+1), penalty n p d) := by
  let x (i : Label n) := coord n (p i).1
  let y (i : Label n) := coord n (p i).2
  have h := Force84Variance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
      (n*n) (fun i _ => ⟨by omega,by have := i.isLt; omega⟩)
  change (∑ i : Label n, ∑ j : Label n, _ * ((x i-x j)^2+(y i-y j)^2)) = _
  rw [h]
  have single (d : ℕ) (hd : d ∈ Finset.range (n*n+1)) :
      (d.totient : ℤ) * (2 * (((group n d).card : ℤ) * (∑ i ∈ group n d, radius n (p i))
        - ((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2))) =
      2 * (mass n d * (∑ i ∈ group n d, radius n (p i)) - penalty n p d) := by
    by_cases many : 1 < n*n/d
    · rw [mass,penalty,if_pos many,if_pos many,sizes d hd]
      change _ = 2 * (_ - (d.totient : ℤ)*((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2))
      ring
    · have small : (group n d).card ≤ 1 := by rw [sizes d hd]; omega
      have z := short_moment (group n d) x y small
      change ((group n d).card : ℤ) * (∑ i ∈ group n d, radius n (p i)) -
        ((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2) = 0 at z
      rw [z,mass,penalty,if_neg many,if_neg many]
      simp
  calc
    _ = ∑ d ∈ Finset.range (n*n+1), 2 * (mass n d * (∑ i ∈ group n d, radius n (p i)) - penalty n p d) :=
      Finset.sum_congr rfl single
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      unfold group weight
      simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdiv : d ∣ i.val+1 <;> simp [hdiv]

end Force84

namespace Force84

/-- Label k-1 represents the positive number k. The positive multiples of d up
to n² are exactly d, 2d, ..., floor(n²/d)d. -/
theorem group_card (n d : ℕ) : (group n d).card = n*n/d := by
  by_cases h0 : d = 0
  · subst d
    have h : group n 0 = ∅ := by ext i; simp [group]
    simp [h]
  have hd : 0 < d := Nat.pos_of_ne_zero h0
  let toLabel (j : Fin (n*n/d)) : Label n :=
    ⟨(j.val+1)*d-1,by
      have hj : j.val+1 ≤ n*n/d := by have := j.isLt; omega
      have bound := (Nat.le_div_iff_mul_le hd).mp hj
      have pos : 0 < (j.val+1)*d := Nat.mul_pos (by omega) hd
      omega⟩
  have label_eq (j : Fin (n*n/d)) : (toLabel j).val+1 = (j.val+1)*d := by
    change (j.val+1)*d-1+1 = _
    have pos : 0 < (j.val+1)*d := Nat.mul_pos (by omega) hd
    omega
  let emb : Fin (n*n/d) ↪ Label n := ⟨toLabel,by
    intro a b h
    have ha := label_eq a
    have hb := label_eq b
    rw [h] at ha
    have m : (a.val+1)*d = (b.val+1)*d := ha.symm.trans hb
    have same := Nat.eq_of_mul_eq_mul_right hd m
    apply Fin.ext
    omega⟩
  have image : group n d = Finset.univ.map emb := by
    ext i
    constructor
    · intro h
      have divides : d ∣ i.val+1 := (Finset.mem_filter.mp h).2
      obtain ⟨k,hk⟩ := divides
      have pos : 0 < k := by
        by_contra! hk0
        have : k=0 := by omega
        simp [this] at hk
      have bound : k ≤ n*n/d := (Nat.le_div_iff_mul_le hd).mpr (by
        rw [Nat.mul_comm k d,← hk]
        have := i.isLt
        omega)
      let j : Fin (n*n/d) := ⟨k-1,by omega⟩
      have hj : j.val+1 = k := by change k-1+1=k; omega
      apply Finset.mem_map.mpr ⟨j,Finset.mem_univ _,?_⟩
      apply Fin.ext
      change (toLabel j).val = i.val
      have ht := label_eq j
      rw [hj,Nat.mul_comm k d,← hk] at ht
      omega
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change d ∣ (toLabel j).val+1
      rw [label_eq]
      exact dvd_mul_left d (j.val+1)
  rw [image]
  simp

end Force84

namespace Force84
open Finset

/-- Natural-number recurrence for fast reduction of the divisor sum. -/
def partialWeight (coeff : Array ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => partialWeight coeff i k + (if i % k = 0 then coeff[k]?.getD 0 else 0)

theorem sum_weight {n : ℕ} {coeff : Array ℕ}
    (check : ∀ d : Fin (n*n+1), mass n d.val = (↑(coeff[d.val]?.getD 0) : ℤ))
    (i : Label n) : weight n i = ↑(partialWeight coeff (i.val+1) (n*n+1)) := by
  have aux (k) (hk : k ≤ n*n+1) :
      (∑ d ∈ range k, if d ∣ i.val+1 then mass n d else 0) =
        (partialWeight coeff (i.val+1) k : ℤ) := by
    induction k with
    | zero => simp [partialWeight]
    | succ k ih =>
      rw [sum_range_succ,ih (by omega),partialWeight,Nat.cast_add]
      have h := check ⟨k,hk⟩
      change mass n k = (↑(coeff[k]?.getD 0) : ℤ) at h
      rw [h]
      by_cases hd : (i.val+1) % k = 0 <;> simp [Nat.dvd_iff_mod_eq_zero,hd]
  exact aux _ le_rfl

theorem all_fin {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (q : (List.finRange k).all (fun i => decide (p i)) = true) : ∀ i, p i :=
  fun i => of_decide_eq_true (List.all_eq_true.mp q i (List.mem_finRange i))
end Force84
namespace Force84
open Finset
variable {n k m : ℕ}

def siteScore (q : Label n ≃ Cell n) : ℕ :=
  OMA.S_oeis_a261177.val n (fun s => (q.symm s).val+1)

def dst (a b : Cell n) : ℤ :=
  ((a.1.val:ℤ) - b.1.val)^2 + ((a.2.val:ℤ) - b.2.val)^2

theorem original_sum (q : Label n ≃ Cell n) :
    (∑ s : Cell n, ∑ t : Cell n, (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t) =
    ∑ i, ∑ j, (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (q i) (q j) := by
  rw [← Equiv.sum_comp q (fun s => ∑ t,
    (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp q (fun t =>
    (Nat.gcd ((q.symm (q i)).val+1) ((q.symm t).val+1) : ℤ) * dst (q i) t)]
  simp only [Equiv.symm_apply_apply]

theorem as_nat (q : Label n ≃ Cell n) :
    siteScore q =
      (∑ i, ∑ j, (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (q i) (q j)).toNat / 2 := by
  rw [← original_sum q]
  let N : ℕ := ∑ s : Cell n, ∑ t : Cell n, Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) * (dst s t).toNat
  have z (s t : Cell n) : 0 ≤ dst s t := by unfold dst; positivity
  have eq : (N : ℤ) = ∑ s : Cell n, ∑ t : Cell n,
      (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t := by
    simp only [N,Nat.cast_sum,Nat.cast_mul,Int.toNat_of_nonneg (z _ _)]
  rw [← eq,Int.toNat_natCast]
  rfl

theorem place_deduction (q : Label n ≃ Cell n) (cap : ℕ)
    (row : Label n → ℤ) (col : Cell n → ℤ) (credit : ℤ)
    (pay : credit ≤ (∑ i, (row i + col (q i) - weight n i * radius n (q i))) +
        ∑ d ∈ range (n*n+1), penalty n q d)
    (total : (∑ i, row i) + (∑ c, col c) - credit < 4*((cap : ℤ)+1)) :
    siteScore q ≤ cap := by
  have h := ordered_eq n q (fun d _ => group_card _ _)
  have e (a b : Cell n) :
      (coord n a.1 - coord n b.1)^2 + (coord n a.2 - coord n b.2)^2 = 4 * dst a b := by
    unfold coord dst; ring
  simp only [e, mul_left_comm _ (4:ℤ), ← mul_sum] at h
  rw [sum_sub_distrib,sum_add_distrib,q.sum_comp] at pay
  rw [as_nat]
  omega

end Force84
namespace Force84.Pack
open Finset

abbrev Matrix := Array (ℕ × ℕ)
def get (t : Matrix) (i s : ℕ) := let f := t[i]?.getD (0,0); (f.2 >>> (s*f.1)) % (2^f.1)

structure Axis where
  rows : Matrix
  pot : Matrix
  margin : ℤ

variable {n : ℕ}
def x (s : Cell n) := s.1
def y (s : Cell n) := s.2
def seat (pins : Array (Option (Cell n))) (i : Label n) := pins[i.val]?.getD none
def obey (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) :=
  ∀ i s, seat pins i = some s → q i = s

structure Band (n : ℕ) where
  d : ℕ
  rate : ℤ
  bX : ℤ
  bY : ℤ
  free : Array (Label n)
  frozen : Finset (Label n)
  slot : Array ℕ
  X : Axis
  Y : Axis
namespace Band
variable [NeZero n] (b : Band n)
def count := b.free.size
def tile (j : ℕ) := b.free[j]?.getD 0
def index (i : Label n) := b.slot[i.val]?.getD b.count
def members := (range b.count).image b.tile

def grant (i : Label n) (s : Cell n) : ℤ :=
  if b.index i < b.count then
    (get b.X.rows (b.index i) s.1.val : ℤ) + (get b.Y.rows (b.index i) s.2.val : ℤ)
  else 0

def bias (pins : Array (Option (Cell n))) (axis : Cell n → Fin n) :=
  (∑ i ∈ b.frozen, coord n (axis ((seat pins i).getD (0,0)))) +
    (b.count:ℤ)*(1-n)

def accurate (pins : Array (Option (Cell n))) (scale : ℤ) : Prop :=
  b.rate = scale * (b.d.totient : ℤ) ∧ 1 < n*n/b.d ∧
  group n b.d = b.members ∪ b.frozen ∧ Disjoint b.members b.frozen ∧
  (∀ j ∈ range b.count, b.index (b.tile j) = j) ∧
  (∀ i : Label n, b.index i < b.count → b.tile (b.index i) = i) ∧
  (∀ i ∈ b.frozen, (seat pins i).isSome = true) ∧
  b.bX = b.bias pins x ∧ b.bY = b.bias pins y

instance accurateDec (pins : Array (Option (Cell n))) (scale : ℤ) :
    Decidable (b.accurate pins scale) := by unfold accurate;infer_instance

theorem sum_tiles {pins : Array (Option (Cell n))} {scale : ℤ}
    (a : b.accurate pins scale) (f : Label n → ℤ) :
    (∑ i ∈ b.members, f i) = ∑ j ∈ range b.count, f (b.tile j) := by
  apply sum_image
  intro i hi j hj e
  simpa only [a.2.2.2.2.1 _ hi,a.2.2.2.2.1 _ hj] using congrArg b.index e

theorem total {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) :
    (∑ i, b.grant i (q i)) =
      (∑ j ∈ range b.count, (get b.X.rows j (q (b.tile j)).1.val : ℤ)) +
      (∑ j ∈ range b.count, (get b.Y.rows j (q (b.tile j)).2.val : ℤ)) := by
  have h (i : Label n) (e : i ∉ b.members) : b.grant i (q i) = 0 := by
    have t : ¬b.index i < b.count := fun lt =>
      e (mem_image.mpr ⟨_,mem_range.mpr lt,a.2.2.2.2.2.1 i lt⟩)
    exact if_neg t
  rw [← sum_subset (subset_univ b.members) (fun i _ hi => h i hi),b.sum_tiles a,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [grant,a.2.2.2.2.1 j hj,if_pos (mem_range.mp hj)]

end Band
end Force84.Pack

namespace Force84.Pack
open Finset
variable {n m : ℕ} [NeZero n]
/-- Cells are tested only against genuinely available seats. Optional additional masks
are explicit hypotheses and are never inferred from a numerical optimization run. -/
def occupied (pins : Array (Option (Cell n))) (s : Cell n) :=
  ∃ i : Label n, seat pins i = some s
instance occDec (pins : Array (Option (Cell n))) (s : Cell n) : Decidable (occupied pins s) := by
  unfold occupied;infer_instance

def legal (pins : Array (Option (Cell n))) (i : Label n) (s : Cell n) :=
  match seat pins i with
  | some t => decide (s = t)
  | none => decide (¬ occupied pins s)

omit [NeZero n] in
theorem is_legal (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) (h : obey pins q)
    (i : Label n) : legal pins i (q i) = true := by
  rw [legal];split
  · rename_i s eq; exact decide_eq_true (h _ _ eq)
  · rename_i e
    apply decide_eq_true
    rintro ⟨j,m⟩
    have t := q.injective (h j (q i) m)
    subst j;rw [e] at m; contradiction

def permitted (pins : Array (Option (Cell n))) (free : Cell n → Bool) (i : Label n) (s : Cell n) :=
  match seat pins i with
  | some t => decide (s = t)
  | none => free s

omit [NeZero n] in
theorem permit (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) (h : obey pins q)
    (free : Cell n → Bool) (spec : ∀ s, free s = decide (¬ occupied pins s))
    (i : Label n) : permitted pins free i (q i) = true := by
  rw [permitted,spec]
  exact is_legal _ _ h i

def oneRow {m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (extra : Label n → Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m)) (i : Label n) : Bool :=
  (List.finRange (n*n)).all fun z =>
    let s := finProdFinEquiv.symm z
    !permitted pins free i s || !extra i s ||
      decide (scale * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (b j).grant i s)

omit [NeZero n] in
theorem oneRow_sound {m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (extra : Label n → Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m)) (i : Label n)
    (q : Label n ≃ Cell n) (h : obey pins q)
    (spec : ∀ s, free s = decide (¬ occupied pins s))
    (rest : extra i (q i) = true) (hw : W i = weight n i) (hr : R (q i) = radius n (q i))
    (v : oneRow pins free extra scale W R row col b menu i = true) :
    scale * (weight n i * radius n (q i)) ≤ row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i) := by
  have t := List.all_eq_true.mp v (finProdFinEquiv (q i)) (List.mem_finRange _)
  simpa only [Equiv.symm_apply_apply,permit pins q h free spec i,rest,Bool.not_true,
    Bool.false_or, decide_eq_true_eq,hw,hr] using t
end Force84.Pack
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace Force84.Pack.Nested
open Finset

/-- We split the potential at each layer into its values before and
    after subtracting the charge. Both packed tables are nonnegative.
    The signed shift recovers the full value even for negative offsets. -/
structure Adjust where
  reached : Matrix
  offsets : Array ℤ

def Adjust.offset (p : Adjust) (k : ℕ) := p.offsets[k]?.getD 0

def step (n : ℕ) (p : Axis) (a : Adjust) (j : ℕ) :=
  (List.range (j*(n-1)+1)).all fun z =>
    (List.range n).all fun y =>
      decide (get p.pot j z + get p.rows j y ≤ get a.reached (j+1) (z+y))

def settle (n : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ) (j : ℕ) :=
  (List.range (j*(n-1)+1)).all fun z =>
    decide ((get a.reached j z : ℤ) ≤ get p.pot j z + a.offset j + charge j z)

def checked (n k : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ) :=
  ((List.range k).all (step n p a)) &&
  ((List.range (k+1)).all (settle n p a charge)) &&
  ((List.range (k*(n-1)+1)).all fun z => decide (get p.pot k z = 0)) &&
  decide ((∑ j ∈ range (k+1), a.offset j) ≤ p.margin)

def accum {n : ℕ} (c : ℕ → Fin n) (t : ℕ) := ∑ j ∈ range t, (c j).val

theorem axis (n k : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ)
    (c : ℕ → Fin n) (v : checked n k p a charge = true) :
    (∑ j ∈ range k, (get p.rows j (c j).val : ℤ)) ≤
      p.margin + ∑ t ∈ range (k+1), charge t (accum c t) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨transitions,cost⟩,last⟩,total⟩ := v
  have small (t) : accum c t < t*(n-1)+1 := by
    have h : accum c t ≤ ∑ _j ∈ range t, (n-1) :=
      sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (c j).isLt)
    simp only [sum_const,card_range,smul_eq_mul] at h
    omega
  have adjust (t) (h : t ≤ k) :
      (get a.reached t (accum c t) : ℤ) ≤
        get p.pot t (accum c t) + a.offset t + charge t (accum c t) := by
    have z := List.all_eq_true.mp cost t (List.mem_range.mpr (Nat.lt_succ_of_le h))
    exact of_decide_eq_true (List.all_eq_true.mp z _ (List.mem_range.mpr (small t)))
  let F (j : ℕ) := a.offset j + charge j (accum c j)
  have go (t) (h : t ≤ k) :
      (∑ j ∈ range t, (get p.rows j (c j).val : ℤ)) ≤
        get a.reached t (accum c t) + ∑ j ∈ range t, F j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have s := List.all_eq_true.mp transitions t (List.mem_range.mpr h)
      have z := List.all_eq_true.mp s (accum c t) (List.mem_range.mpr (small t))
      have e : get p.pot t (accum c t) + get p.rows t (c t).val ≤
          get a.reached (t+1) (accum c (t+1)) := by
        rw [show accum c (t+1) = accum c t + (c t).val by unfold accum;rw [sum_range_succ]]
        exact of_decide_eq_true (List.all_eq_true.mp z _ (List.mem_range.mpr (c t).isLt))
      have r := ih (by omega)
      have g := adjust t (by omega)
      rw [sum_range_succ,sum_range_succ]
      unfold F at *
      omega
  have g := go k le_rfl
  have u := adjust k le_rfl
  have e : get p.pot k (accum c k) = 0 :=
    of_decide_eq_true (List.all_eq_true.mp last _ (List.mem_range.mpr (small k)))
  have z : (∑ j ∈ range (k+1), F j) ≤
      p.margin + ∑ j ∈ range (k+1), charge j (accum c j) := by
    unfold F; rw [sum_add_distrib];exact add_le_add_left total _
  rw [sum_range_succ] at z
  unfold F at g z
  omega

variable {n : ℕ}

structure Cut (n : ℕ) where
  d : ℕ
  len : ℕ
  rate : ℤ
  bX : ℤ
  bY : ℤ
  frozen : Finset (Label n)

def Cut.prefixSet [NeZero n] (c : Cut n) (p : Band n) := (range c.len).image p.tile

def Cut.bias [NeZero n] (c : Cut n) (pins : Array (Option (Cell n))) (f : Cell n → Fin n) :=
  (∑ i ∈ c.frozen, coord n (f ((seat pins i).getD (0,0)))) +
    (c.len:ℤ)*(1-n)

def Cut.correct [NeZero n] (c : Cut n) (p : Band n) (pins : Array (Option (Cell n))) (sc : ℤ) : Prop :=
  c.len ≤ p.count ∧ c.d ≤ n*n ∧ 1 < n*n/c.d ∧ c.rate = sc*(c.d.totient : ℤ) ∧
    group n c.d = c.prefixSet p ∪ c.frozen ∧ Disjoint (c.prefixSet p) c.frozen ∧
    (∀ i ∈ c.frozen, (seat pins i).isSome = true) ∧
    c.bX = c.bias pins x ∧ c.bY = c.bias pins y

instance cutDec [NeZero n] (c : Cut n) (p : Band n) (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (c.correct p pins sc) := by unfold Cut.correct; infer_instance

theorem Cut.center [NeZero n] {c : Cut n} {p : Band n} {pins : Array (Option (Cell n))} {sc : ℤ}
    (g : p.accurate pins sc) (a : c.correct p pins sc)
    (q : Label n ≃ Cell n) (ok : obey pins q) (f : Cell n → Fin n) :
    ∑ i ∈ group n c.d, coord n (f (q i)) =
      c.bias pins f + 2 * (accum (fun j => f (q (p.tile j))) c.len : ℤ) := by
  obtain ⟨sz,_,_,_,eq,dis,pinned,_,_⟩ := a
  have t (i) (hi : i ∈ c.frozen) : q i = (seat pins i).getD (0,0) := by
    have ht := pinned i hi
    cases hs : seat pins i with
    | none => simp [hs] at ht
    | some s => exact ok i s hs
  have one (j : ℕ) (h : j ∈ range c.len) : p.index (p.tile j) = j :=
    g.2.2.2.2.1 j (mem_range.mpr ((mem_range.mp h).trans_le sz))
  have inj : Set.InjOn p.tile ↑(range c.len) := by
    intro i hi j hj e
    simpa only [one i hi,one j hj] using congrArg p.index e
  rw [eq,sum_union dis,Cut.prefixSet,sum_image inj]
  rw [sum_congr rfl (fun i hi => congrArg (fun s => coord n (f s)) (t i hi))]
  simp only [coord,Cut.bias,accum,Nat.cast_sum,sum_sub_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,← mul_sum]
  ring

theorem Cut.price [NeZero n] {c : Cut n} {p : Band n} {pins : Array (Option (Cell n))} {sc : ℤ}
    (g : p.accurate pins sc) (a : c.correct p pins sc)
    (q : Label n ≃ Cell n) (ok : obey pins q) :
    c.rate * (c.bX + 2 * (accum (fun j => x (q (p.tile j))) c.len : ℤ))^2 +
    c.rate * (c.bY + 2 * (accum (fun j => y (q (p.tile j))) c.len : ℤ))^2 =
    sc * penalty n q c.d := by
  have hx := Cut.center g a q ok x
  have hy := Cut.center g a q ok y
  obtain ⟨_,_,live,rate,_,_,_,ex,ey⟩ := a
  rw [penalty,if_pos live,ex,ey,rate,← hx,← hy]
  unfold x y
  ring
end Force84.Pack.Nested
namespace Force84.Pack.Nested
open Finset

structure Bundle (n : ℕ) where
  base : Band n
  points : Array (Cut n)
  dx : Adjust
  dy : Adjust

namespace Bundle
variable {n : ℕ} (b : Bundle n)
def ids := range b.points.size
def cut (j : ℕ) := b.points[j]?.getD ⟨0,0,0,0,0,∅⟩
def key (j : ℕ) := (b.cut j).d
def keys := b.ids.image b.key

def bill (f : Cut n → ℤ) (t z : ℕ) :=
  ∑ j ∈ b.ids, if (b.cut j).len = t then (b.cut j).rate * (f (b.cut j) + 2 * (z:ℤ))^2 else 0

def check [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :=
  b.base.accurate pins sc ∧ (∀ j ∈ b.ids, (b.cut j).correct b.base pins sc) ∧
  (∀ i ∈ b.ids, ∀ j ∈ b.ids, b.key i = b.key j → i = j) ∧
  checked n b.base.count b.base.X b.dx (b.bill Cut.bX) = true ∧
  checked n b.base.count b.base.Y b.dy (b.bill Cut.bY) = true

instance checkDec [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (b.check pins sc) := by unfold check;infer_instance

theorem collect [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (f : Cut n → ℤ) (c : ℕ → Fin n) :
    (∑ t ∈ range (b.base.count+1), b.bill f t (accum c t)) =
      ∑ j ∈ b.ids, (b.cut j).rate * (f (b.cut j) + 2 * (accum c (b.cut j).len : ℤ))^2 := by
  unfold bill
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  have small : (b.cut j).len ∈ range (b.base.count+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).1)
  simp only [sum_ite_eq,if_pos small]

theorem bounded [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) : b.keys ⊆ range (n*n+1) := by
  intro d h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).2.1)

theorem payment [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (q : Label n ≃ Cell n) (h : obey pins q) :
    (∑ i, b.base.grant i (q i)) ≤
      b.base.X.margin + b.base.Y.margin + ∑ d ∈ b.keys, sc * penalty n q d := by
  let X := fun j => x (q (b.base.tile j))
  let Y := fun j => y (q (b.base.tile j))
  have r := axis _ _ _ _ _ X ok.2.2.2.1
  have c := axis _ _ _ _ _ Y ok.2.2.2.2
  rw [b.collect ok Cut.bX X] at r
  rw [b.collect ok Cut.bY Y] at c
  have inj : Set.InjOn b.key ↑b.ids := fun i hi j hj eq => ok.2.2.1 i hi j hj eq
  rw [b.base.total ok.1,keys,sum_image inj]
  have s := sum_congr (show b.ids = b.ids from rfl)
    (fun j hj => Cut.price ok.1 (ok.2.1 j hj) q h)
  rw [sum_add_distrib] at s
  unfold key
  rw [← s]
  simp only [X,Y,x,y] at r c ⊢
  linarith only [r,c]

end Bundle

variable {n m : ℕ} [NeZero n]

theorem cap (q : Label n ≃ Cell n) (sc : ℤ) (pos : 0 < sc)
    (pins : Array (Option (Cell n))) (h : obey pins q)
    (b : Fin m → Bundle n) (menu : Label n → Finset (Fin m))
    (disjoint : ∀ i j, i ≠ j → Disjoint (b i).keys (b j).keys)
    (ok : ∀ i, (b i).check pins sc)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).base.grant i (q i))
    (T : ℕ) (total : (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).base.X.margin + (b j).base.Y.margin)) < sc * (4*((T:ℤ)+1))) :
    siteScore q ≤ T := by
  have nonneg (d : ℕ) : 0 ≤ sc * penalty n q d := by
    unfold penalty;split <;> positivity
  have sub : (univ.biUnion fun j => (b j).keys) ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
    exact (b j).bounded (ok j) hj
  have joint : (∑ j, ∑ d ∈ (b j).keys, sc * penalty n q d) ≤
      sc * ∑ d ∈ range (n*n+1), penalty n q d := by
    rw [← sum_biUnion (show (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => (b j).keys) from fun i _ j _ e => disjoint i j e),mul_sum]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have allowed (i) : sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).base.grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have all := sum_le_sum (s:=univ) (fun i _ => allowed i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp q col,sum_comm] at all
  have bill := sum_le_sum (s:=univ) (fun j _ => (b j).payment (ok j) q h)
  rw [sum_add_distrib] at bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n*n+1), penalty n q d <
      4*((T:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [all,bill,joint,total]
  apply place_deduction q T (fun _ => 0) (fun _ => 0) (-4*((T:ℤ)+1)+1)
  · simp only [zero_add,zero_sub,sum_neg_distrib];omega
  · simp only [sum_const_zero];omega
end Force84.Pack.Nested

namespace Force84.Pack.Fold10
open Finset

def fold (i : Fin 10) := min i i.rev
def canon (s : Cell 10) : Cell 10 :=
  if fold s.1 ≤ fold s.2 then (fold s.1,fold s.2) else (fold s.2,fold s.1)

def valid (b : Band 10) : Prop :=
  ∀ k ∈ range b.count, ∀ t : Fin 10,
    get b.X.rows k (fold t).val = get b.X.rows k t.val ∧
    get b.Y.rows k t.val = get b.X.rows k t.val
instance (b : Band 10) : Decidable (valid b) := by unfold valid;infer_instance

theorem grant (b : Band 10) (good : valid b) (i : Label 10) (s : Cell 10) :
    b.grant i (canon s) = b.grant i s := by
  unfold Band.grant
  by_cases h : b.index i < b.count
  · rw [if_pos h,if_pos h]
    have f := good (b.index i) (mem_range.mpr h)
    unfold canon
    split
    · simp only [(f s.1).1,(f (fold s.2)).2,(f s.2).1,(f s.2).2]
    · simp only [(f s.2).1,(f (fold s.1)).2,(f s.1).1,(f s.2).2,add_comm]
  rw [if_neg h,if_neg h]

theorem rad : ∀ s : Cell 10, radius 10 (canon s) = radius 10 s := by decide +kernel

end Force84.Pack.Fold10

namespace Force84.Pack.SymForce10k84d11
open Finset Force84.Pack.Nested

private abbrev I := Label 10
private abbrev S := Cell 10
private abbrev J := Fin 25
def ix (s : S) := 10*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2000,3152,6240,4160,13664,4544,13664,10592,18320,(-23120),35664,(-26432),18624,22800,22656,(-28672),40576,(-23120),44160,24944,20128,(-24512),58512,11840,16784,21216,45456,(-26432),63680,(-23120),39584,28704,12272,28576,66384,128,19232,23728,65088,320,65904,2048,49232,50112,20744,2208,71920,15456,53744,5824,32256,0,55056,16720,57872,10080,48,0,72496,0,2784,46496,39584,13792,64112,0,28960,9792,64480,0,71856,0,7936,49136,34224,18480,59072,0,71328,21216,8432,0,81376,11904,9040,7344,60368,0,72672,15744,35648,10080,10768,16720,72304,0,43136,51120,69824]
private noncomputable def cols : Array ℤ := #[210592,147840,105984,81920,71296,71296,81920,105984,147840,210592,147840,93376,61856,44320,35936,35936,44320,61856,93376,147840,105984,61856,35936,20960,14592,14592,20960,35936,61856,105984,81920,44320,20960,8800,4000,4000,8800,20960,44320,81920,71296,35936,14592,4000,800,800,4000,14592,35936,71296,71296,35936,14592,4000,800,800,4000,14592,35936,71296,81920,44320,20960,8800,4000,4000,8800,20960,44320,81920,105984,61856,35936,20960,14592,14592,20960,35936,61856,105984,147840,93376,61856,44320,35936,35936,44320,61856,93376,147840,210592,147840,105984,81920,71296,71296,81920,105984,147840,210592]
private noncomputable def weights : Array ℤ := #[100,150,166,200,180,248,184,248,232,270,190,330,184,276,294,296,180,344,190,360,298,280,188,410,260,270,286,362,184,440,190,344,316,262,312,450,172,276,298,440,180,446,184,370,408,282,192,490,268,390,246,320,100,398,270,410,256,234,100,562,100,240,364,344,264,438,100,312,254,444,100,530,100,222,374,326,274,416,100,488,286,230,100,564,260,234,250,418,100,584,268,332,256,242,270,538,100,360,382,480]
private noncomputable def rs : Array ℤ := #[162,130,106,90,82,82,90,106,130,162,130,98,74,58,50,50,58,74,98,130,106,74,50,34,26,26,34,50,74,106,90,58,34,18,10,10,18,34,58,90,82,50,26,10,2,2,10,26,50,82,82,50,26,10,2,2,10,26,50,82,90,58,34,18,10,10,18,34,58,90,106,74,50,34,26,26,34,50,74,106,130,98,74,58,50,50,58,74,98,130,162,130,106,90,82,82,90,106,130,162]
private noncomputable def coeff : Array ℕ := #[0,100,50,66,50,80,32,84,48,66,40,90,32,84,42,48,48,80,30,90,40,48,40,88,32,80,36,54,36,84,24,90,48,60,32,48,24,72,36,48,32,80,24,84,40,48,44,92,32,84,40]
private noncomputable def pins : Array (Option S) := #[]
private noncomputable def free (_s : S) : Bool := true
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0
private noncomputable def W (i : I) := weights[i.val]?.getD 0
private noncomputable def R (s : S) := rs[ix s]?.getD 0
private noncomputable def more (i : I) (s : S) : Bool := (i != 83 || !([0,9,90,99] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0],#[11],#[1],#[12],#[2],#[13],#[3],#[14],#[4],#[15],#[5],#[0,16],#[6],#[17],#[1,7],#[18],#[8],#[2,19],#[9],#[20],#[3,10],#[21],#[0],#[4,22],#[11],#[23],#[1,5],#[24],#[12],#[6],#[2],#[],#[7,13],#[0],#[3],#[8],#[14],#[],#[1,4,9],#[],#[15],#[10],#[5],#[2],#[0,16],#[],#[6],#[11],#[3,17],#[],#[1,7],#[],#[18],#[4,12],#[8],#[0],#[2,19],#[],#[5,9],#[13],#[20],#[],#[1,3,10],#[6],#[21],#[14],#[0],#[],#[4,7,22],#[2],#[11],#[15],#[23],#[8],#[1,5],#[],#[3,24],#[0,16],#[9,12]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def SymForce10k84d11Band0 : Bundle 10 := ⟨⟨11,40,(-81),(-81),#[43,87,21,65,10,32,54,76,98],∅,#[9,9,9,9,9,9,9,9,9,9,4,9,9,9,9,9,9,9,9,9,9,2,9,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,9,0,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,9,3,9,9,9,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,1,9,9,9,9,9,9,9,9,9,9,8,9],⟨#[(11, 527719109284896389732604148319040),(13, 903977598466318224809086047360919278912),(9, 1968933420627117643874304),(13, 1074146044020712021720965154751673014592),(14, 57327440002027214453677043693526712320),(10, 1148809452231370217234284676000),(10, 967934936211117668985241600),(9, 233930694787821976821104736),(11, 689938810699589382689842446599232)],#[(1, 0),(11, 527719109284896389732604148319040),(15, 337204657170189283288779838400099217020196597253407568218255291773888598097526784),(15, 14687334256465358442541873699241516635088192145992939744592829485433366527812550129996609306913341352833571548206928494592),(17, 1481397952793980795981748207017118721926727796249015387509240379168641809469631079168630017810652387198827481016648666107249384231465928734442481098310832556597584637496958470854803456),(17, 16914589662867752336738096331979691215047170028804875555838414909319067595335563301108936421688193252479702525105968428067326758461815237553317817134545826198263910352593225696099892325617853713720629550487136710185632716503908352),(17, 193130472555168634643079092904107476347259193757471187852865544039342542663817414742312821871558051415366846559505468254906098448334354491889416355056417707898147390964539334354507169032266306587116330136724319084653210831908249522775307237896347149998133397600843452033007616),(17, 2205160170764609135191226329532149478129364772774804008349936490957472897578263409297946300075426430980003953317978473512741032861812524465388006804113165153383474952837216211251326852082770673267739095303990717135592299590972623878594775364756321446701569210692454957061565860491985780440465957299360711292438897810735104),(17, 25178478126166951002809974399279458562833878603899974987383507310614000491969439597905763619325673216539833299718109356996944305593632967782155016618013937186500386773651007174922458290619077664474598505614930704125825862126469771286849091947579221688227920098570591600786482683118851891927520765898474174652877154142496037538516478730316875329145566599939299618062336),(1, 0)],30520⟩,⟨#[(11, 527719109284896389732604148319040),(13, 903977598466318224809086047360919278912),(9, 1968933420627117643874304),(13, 1074146044020712021720965154751673014592),(14, 57327440002027214453677043693526712320),(10, 1148809452231370217234284676000),(10, 967934936211117668985241600),(9, 233930694787821976821104736),(11, 689938810699589382689842446599232)],#[(1, 0),(11, 527719109284896389732604148319040),(15, 337204657170189283288779838400099217020196597253407568218255291773888598097526784),(15, 14687334256465358442541873699241516635088192145992939744592829485433366527812550129996609306913341352833571548206928494592),(17, 1481397952793980795981748207017118721926727796249015387509240379168641809469631079168630017810652387198827481016648666107249384231465928734442481098310832556597584637496958470854803456),(17, 16914589662867752336738096331979691215047170028804875555838414909319067595335563301108936421688193252479702525105968428067326758461815237553317817134545826198263910352593225696099892325617853713720629550487136710185632716503908352),(17, 193130472555168634643079092904107476347259193757471187852865544039342542663817414742312821871558051415366846559505468254906098448334354491889416355056417707898147390964539334354507169032266306587116330136724319084653210831908249522775307237896347149998133397600843452033007616),(17, 2205160170764609135191226329532149478129364772774804008349936490957472897578263409297946300075426430980003953317978473512741032861812524465388006804113165153383474952837216211251326852082770673267739095303990717135592299590972623878594775364756321446701569210692454957061565860491985780440465957299360711292438897810735104),(17, 25178478126166951002809974399279458562833878603899974987383507310614000491969439597905763619325673216539833299718109356996944305593632967782155016618013937186500386773651007174922458290619077664474598505614930704125825862126469771286849091947579221688227920098570591600786482683118851891927520765898474174652877154142496037538516478730316875329145566599939299618062336),(1, 0)],30520⟩⟩,#[⟨44,2,80,(-18),(-18),∅⟩,⟨22,4,40,(-36),(-36),∅⟩,⟨11,9,40,(-81),(-81),∅⟩],⟨#[(1, 0),(11, 527719109284896389732604148319040),(13, 173173445604394161076558609911521965851013960532245342850262219133380728960),(15, 14687334256465358442541873699241516635088192145992939744592829485433366527812550129996609306913341352833571548206928494592),(16, 1598790090534360743194247909879054929460298513170354456946764327370394801543787614093850932682877713727739985808443660782360048578256816857668904010059437433468192756211648567616),(17, 16914589662867752336738096331979691215047170028804875555838414909319067595335563301108936421688193252479702525105968428067326758461815237553317817134545826198263910352593225696099892325617853713720629550487136710185632716503908352),(17, 2056497077658417641127786701936015676959992852427693625667933505052506082785152947009097715637355826458622290475527594255209255845951703975056988048583459542145519473474553602911438009869602680873736632512596597163571835372573374828540820358684778399975819065286146625503802426272),(17, 2205160170764609135191226329532149478129364772774804008349936490957472897578263409297946300075426430980003953317978473512741032861812524465388006804113165153383474952837216211251326852082770673267739095303990717135592299590972623878594775364756321446701569210692454957061565860491985780440465957299360711292438897810735104),(17, 27757692367425218258231939384867506019606406259370532781936797735007644820308587160679072094143007347202543935377705667577111593701506772246449368870095514920923998505022333854294388175840542836895766058880251470034338641324994497923400709799879824885133698319004964775349405813562779447605550136206449784721833595431077817121099634372680486647448421820695809816648482912),(17, 3588979913235541826659461218821193543288165154626811386166190534713239330514916283542863849600456793718102100401464172414729281734034905900236805490432288817436683490297080529338826585475081998847391550437866198036513202747484640119535136708240921212812859040055258404347212516030453702296688029658203845550623114218792357217978981900902734616529417387445037451195570069582601391971075350343031851763809018484977828928)],#[0,0,(-19648),0,(-45376),0,928,0,96,94520]⟩,⟨#[(1, 0),(11, 527719109284896389732604148319040),(13, 173173445604394161076558609911521965851013960532245342850262219133380728960),(15, 14687334256465358442541873699241516635088192145992939744592829485433366527812550129996609306913341352833571548206928494592),(16, 1598790090534360743194247909879054929460298513170354456946764327370394801543787614093850932682877713727739985808443660782360048578256816857668904010059437433468192756211648567616),(17, 16914589662867752336738096331979691215047170028804875555838414909319067595335563301108936421688193252479702525105968428067326758461815237553317817134545826198263910352593225696099892325617853713720629550487136710185632716503908352),(17, 2056497077658417641127786701936015676959992852427693625667933505052506082785152947009097715637355826458622290475527594255209255845951703975056988048583459542145519473474553602911438009869602680873736632512596597163571835372573374828540820358684778399975819065286146625503802426272),(17, 2205160170764609135191226329532149478129364772774804008349936490957472897578263409297946300075426430980003953317978473512741032861812524465388006804113165153383474952837216211251326852082770673267739095303990717135592299590972623878594775364756321446701569210692454957061565860491985780440465957299360711292438897810735104),(17, 27757692367425218258231939384867506019606406259370532781936797735007644820308587160679072094143007347202543935377705667577111593701506772246449368870095514920923998505022333854294388175840542836895766058880251470034338641324994497923400709799879824885133698319004964775349405813562779447605550136206449784721833595431077817121099634372680486647448421820695809816648482912),(17, 3588979913235541826659461218821193543288165154626811386166190534713239330514916283542863849600456793718102100401464172414729281734034905900236805490432288817436683490297080529338826585475081998847391550437866198036513202747484640119535136708240921212812859040055258404347212516030453702296688029658203845550623114218792357217978981900902734616529417387445037451195570069582601391971075350343031851763809018484977828928)],#[0,0,(-19648),0,(-45376),0,928,0,96,94520]⟩⟩
private noncomputable def SymForce10k84d11Band1 : Bundle 10 := ⟨⟨12,16,(-72),(-72),#[47,95,23,71,11,35,59,83],∅,#[8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8,8,8,1,8,8,8,8],⟨#[(12, 1127028897612262736690762559878139280),(13, 701889825044685043995734162416951496832),(13, 776362622449910593467171061904162427456),(15, 1248177867469034139847135029129389315780669424),(10, 634018729057775316968824537600),(14, 703746555279619081346346868037849610199120),(15, 1364561386171638339330652048473244731996928608),(15, 1332510105045140021807268448317478775646353280)],#[(1, 0),(12, 1127028897612262736690762559878139280),(15, 270502900896926015348001802949045599331828854008871842827856817897404144166109184),(15, 11782063024151812165628276274091238156227498326515173863860408604653693795424634853767264033902965153911881211383971315712),(16, 34540215373437447855033196658472093608208428905604882825190134457319913709728108319260681326220614371761033611140057227889927998750415949512041368283859139402309928109473792),(16, 770272542145398779597280651576632905341848091997751304112484226210366573188124420036010160933525252900199240047061010389156661926690910890738217607543432431406504606946390225610965383547589166374794944735037211279360),(16, 17177651695808978888051012319379978439606645193307309057994838404387437492324565296910739679214167366224771630117425956745652054947266969884367774321561514861462243522227713063131784264478240569026318236466379734228133304746571106182901378816209448644795957248),(16, 383074433577343502170023511368666195984233451212631301961063065670803955705303775762738966024569412039828420638594852813964034877252350858906639432337587363207873334826399877359395363913908921022032368927296662674267304549621160981728664882001427390682504013775266449980733374119707461187116348462858240),(1, 0)],111728⟩,⟨#[(12, 1127028897612262736690762559878139280),(13, 701889825044685043995734162416951496832),(13, 776362622449910593467171061904162427456),(15, 1248177867469034139847135029129389315780669424),(10, 634018729057775316968824537600),(14, 703746555279619081346346868037849610199120),(15, 1364561386171638339330652048473244731996928608),(15, 1332510105045140021807268448317478775646353280)],#[(1, 0),(12, 1127028897612262736690762559878139280),(15, 270502900896926015348001802949045599331828854008871842827856817897404144166109184),(15, 11782063024151812165628276274091238156227498326515173863860408604653693795424634853767264033902965153911881211383971315712),(16, 34540215373437447855033196658472093608208428905604882825190134457319913709728108319260681326220614371761033611140057227889927998750415949512041368283859139402309928109473792),(16, 770272542145398779597280651576632905341848091997751304112484226210366573188124420036010160933525252900199240047061010389156661926690910890738217607543432431406504606946390225610965383547589166374794944735037211279360),(16, 17177651695808978888051012319379978439606645193307309057994838404387437492324565296910739679214167366224771630117425956745652054947266969884367774321561514861462243522227713063131784264478240569026318236466379734228133304746571106182901378816209448644795957248),(16, 383074433577343502170023511368666195984233451212631301961063065670803955705303775762738966024569412039828420638594852813964034877252350858906639432337587363207873334826399877359395363913908921022032368927296662674267304549621160981728664882001427390682504013775266449980733374119707461187116348462858240),(1, 0)],111728⟩⟩,#[⟨48,2,64,(-18),(-18),∅⟩,⟨24,4,32,(-36),(-36),∅⟩,⟨12,8,16,(-72),(-72),∅⟩],⟨#[(1, 0),(12, 1127028897612262736690762559878139280),(13, 212490376131378705962158257545402919924080394122730213006358298975976168976),(15, 386080249711152384388431832541321834300650326939903807089978032794059828621715798948031147794754958449920518528490774714126912),(16, 7087625765293211295048082763614337341404459736285795264181209737875603968718199783136945746101438965381868085152395502611708485327815884298037364691611409812350624339728408801264),(16, 2824827322941195400764136795151042439765711573690608946202280317308036915234994867226648557446252714716313070427893860426638311821798610177597899020340136703676522132155756700408688946658924386189403135690975973841306112),(17, 18329622663509346828459879603267743601024419822343229586614608501725109097677894085834335837866559880592607985456957248764002863776149562703670057914416597537607119446805712141049994389227254828581937783527099273543502394751216962563387652769539625949282793740954731476372726751312),(17, 792615037706489470529915345703488225026611026257864485225403280084226478633800952980695770239368659915471085748377024838253904334447565759763495274738525280739638026255289586449633718550570896441254549761009084110675502997009474274556859841164744169843745389059909763193846993476177717520374875354988214746204635353681630362208),(17, 8837447930347116510487823470733412482464076902127277105667760661438504020506190838074022154938212816341141393064707437929977258887779737510803038577612598412987089050366027470895794420472365254397903332061565408048798356141922868321295544018494866676822926916684183113858453996352267284013583051696985683606123603701607556029896932498081411120109637656530965297687039080320)],#[0,0,(-13040),4672,(-12816),512,8272,31328,92800]⟩,⟨#[(1, 0),(12, 1127028897612262736690762559878139280),(13, 212490376131378705962158257545402919924080394122730213006358298975976168976),(15, 386080249711152384388431832541321834300650326939903807089978032794059828621715798948031147794754958449920518528490774714126912),(16, 7087625765293211295048082763614337341404459736285795264181209737875603968718199783136945746101438965381868085152395502611708485327815884298037364691611409812350624339728408801264),(16, 2824827322941195400764136795151042439765711573690608946202280317308036915234994867226648557446252714716313070427893860426638311821798610177597899020340136703676522132155756700408688946658924386189403135690975973841306112),(17, 18329622663509346828459879603267743601024419822343229586614608501725109097677894085834335837866559880592607985456957248764002863776149562703670057914416597537607119446805712141049994389227254828581937783527099273543502394751216962563387652769539625949282793740954731476372726751312),(17, 792615037706489470529915345703488225026611026257864485225403280084226478633800952980695770239368659915471085748377024838253904334447565759763495274738525280739638026255289586449633718550570896441254549761009084110675502997009474274556859841164744169843745389059909763193846993476177717520374875354988214746204635353681630362208),(17, 8837447930347116510487823470733412482464076902127277105667760661438504020506190838074022154938212816341141393064707437929977258887779737510803038577612598412987089050366027470895794420472365254397903332061565408048798356141922868321295544018494866676822926916684183113858453996352267284013583051696985683606123603701607556029896932498081411120109637656530965297687039080320)],#[0,0,(-13040),4672,(-12816),512,8272,31328,92800]⟩⟩
private noncomputable def SymForce10k84d11Band2 : Bundle 10 := ⟨⟨13,48,(-63),(-63),#[25,51,77,12,38,64,90],∅,#[7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7,7,7,7,7,7],⟨#[(10, 967934862352013342645452800),(10, 951472977365366930742801171200),(12, 1225650872352870315895060433462365888),(14, 61315549947374648938646284931204382720),(10, 614908897878004807801598870000),(11, 485504724909427689708103729152),(11, 326961319419885204771606429696)],#[(1, 0),(10, 967934862352013342645452800),(10, 1198245321659806354274475549413989403007871436265914368),(16, 980208585280130595355548612219576961398933465194969973378006443089909243034409005786746883943106051084101927662024909507593764864),(16, 44563961846994314260750506912546893550389968485794761306007837254435896144577128270654076524176066979759420189525101055929335801271182277890227506898966997797314924818464768),(16, 993809558186860333918264800011265749134119359227499036894716550441687590495961633191116322338272649883994537312706478011136912829063798543280173381000992275911598320695964816146177904728839194340695290279877488410624),(16, 22162693732989465528177756298508979639352100062466589022763394177556604277265286011634761130190688143552537323884553352728316347315370924498616939562154708089004230767890533510392856454009715671660067466389269328044791227575630492397309021051014679805044981760),(1, 0)],23968⟩,⟨#[(10, 967934862352013342645452800),(10, 951472977365366930742801171200),(12, 1225650872352870315895060433462365888),(14, 61315549947374648938646284931204382720),(10, 614908897878004807801598870000),(11, 485504724909427689708103729152),(11, 326961319419885204771606429696)],#[(1, 0),(10, 967934862352013342645452800),(10, 1198245321659806354274475549413989403007871436265914368),(16, 980208585280130595355548612219576961398933465194969973378006443089909243034409005786746883943106051084101927662024909507593764864),(16, 44563961846994314260750506912546893550389968485794761306007837254435896144577128270654076524176066979759420189525101055929335801271182277890227506898966997797314924818464768),(16, 993809558186860333918264800011265749134119359227499036894716550441687590495961633191116322338272649883994537312706478011136912829063798543280173381000992275911598320695964816146177904728839194340695290279877488410624),(16, 22162693732989465528177756298508979639352100062466589022763394177556604277265286011634761130190688143552537323884553352728316347315370924498616939562154708089004230767890533510392856454009715671660067466389269328044791227575630492397309021051014679805044981760),(1, 0)],23968⟩⟩,#[⟨26,3,48,(-27),(-27),∅⟩,⟨13,7,48,(-63),(-63),∅⟩],⟨#[(1, 0),(10, 967934862352013342645452800),(11, 308839820477728616592056500303597325583574771647182635877335808),(13, 17323064120007573445784512694671713928096669963717628583847140266217705204764996727554276766122531449990811328),(16, 44563961846994314260750506912546893550389968485794761306007837254435896144577128270654076524176066979759420189525101055929335801271182277890227506898966997797314924818464768),(16, 2736799077132266549756440919471368766145117291032882094094494804848461156606621243727097021504991237442565213500539293412502505973954985588165842201028200723794617362508605952806002972265250111310399400388200784848749040),(16, 22162693732989465528177756298508979639352100062466589022763394177556604277265286011634761130190688143552537323884553352728316347315370924498616939562154708089004230767890533510392856454009715671660067466389269328044791227575630492397309021051014679805044981760),(16, 494244585852469555735589477986733070657871218163197240290297917732577006864034811653865424559527924351467564645944311368262156143299674760461832540907832882549171628791380525382090508220561234253219106733666555210774017840690409173039230595356641231662497715625889608980872348640115225229234323882770432)],#[0,0,768,(-31216),0,496,0,53920]⟩,⟨#[(1, 0),(10, 967934862352013342645452800),(11, 308839820477728616592056500303597325583574771647182635877335808),(13, 17323064120007573445784512694671713928096669963717628583847140266217705204764996727554276766122531449990811328),(16, 44563961846994314260750506912546893550389968485794761306007837254435896144577128270654076524176066979759420189525101055929335801271182277890227506898966997797314924818464768),(16, 2736799077132266549756440919471368766145117291032882094094494804848461156606621243727097021504991237442565213500539293412502505973954985588165842201028200723794617362508605952806002972265250111310399400388200784848749040),(16, 22162693732989465528177756298508979639352100062466589022763394177556604277265286011634761130190688143552537323884553352728316347315370924498616939562154708089004230767890533510392856454009715671660067466389269328044791227575630492397309021051014679805044981760),(16, 494244585852469555735589477986733070657871218163197240290297917732577006864034811653865424559527924351467564645944311368262156143299674760461832540907832882549171628791380525382090508220561234253219106733666555210774017840690409173039230595356641231662497715625889608980872348640115225229234323882770432)],#[0,0,768,(-31216),0,496,0,53920]⟩⟩
private noncomputable def SymForce10k84d11Band3 : Bundle 10 := ⟨⟨14,24,(-63),(-63),#[27,55,83,13,41,69,97],∅,#[7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7,7],⟨#[(12, 664735692354311289806884395122952192),(13, 882703458261133130713289891974755652800),(11, 1095626558797106382934865841882816),(10, 735745252118629098044620800),(14, 773168727814159135748276619798843156865920),(13, 1228356613028987190990474937795398606048),(11, 892822163477148417821419204248960)],#[(1, 0),(12, 664735692354311289806884395122952192),(11, 720159438267055068055012029055728680763645022544482434678261504),(16, 758175006944379814195971153644902865989392319862370673638984283783786991160362458002352093845017083437514430896627983696334422016),(16, 16907867645760799998537627769984153032453747444524631427371437993893977772940205006340588589250110702867887809660950240390858619638833858878450654146238804414104126779031552),(16, 377058048218591431470890134193036475158865066881649926664280532439459383852032600452208313748655655464658330364475796998081901674456210545710046924604272365931847405287388768573165176944299399527258111061253653790720),(16, 8408675458378081045785474563133530155435960876049859735036513831743076113688614235384266774998890861781411889858747544391108562648229522877845813940827738750867293222306899718738671079876083473924844548342114952623882670187436637491276122798925314988645023744),(1, 0)],25976⟩,⟨#[(12, 664735692354311289806884395122952192),(13, 882703458261133130713289891974755652800),(11, 1095626558797106382934865841882816),(10, 735745252118629098044620800),(14, 773168727814159135748276619798843156865920),(13, 1228356613028987190990474937795398606048),(11, 892822163477148417821419204248960)],#[(1, 0),(12, 664735692354311289806884395122952192),(11, 720159438267055068055012029055728680763645022544482434678261504),(16, 758175006944379814195971153644902865989392319862370673638984283783786991160362458002352093845017083437514430896627983696334422016),(16, 16907867645760799998537627769984153032453747444524631427371437993893977772940205006340588589250110702867887809660950240390858619638833858878450654146238804414104126779031552),(16, 377058048218591431470890134193036475158865066881649926664280532439459383852032600452208313748655655464658330364475796998081901674456210545710046924604272365931847405287388768573165176944299399527258111061253653790720),(16, 8408675458378081045785474563133530155435960876049859735036513831743076113688614235384266774998890861781411889858747544391108562648229522877845813940827738750867293222306899718738671079876083473924844548342114952623882670187436637491276122798925314988645023744),(1, 0)],25976⟩⟩,#[⟨28,3,48,(-27),(-27),∅⟩,⟨14,7,24,(-63),(-63),∅⟩],⟨#[(1, 0),(12, 664735692354311289806884395122952192),(13, 203210492928620715658182426500201932391802420908982920312740030396266716352),(12, 120323893578579225203822560243658269503416556993501612963955411578836750099883896785806976509990931904),(16, 16907867645760799998537627769984153032453747444524631427371437993893977772940205006340588589250110702867887809660950240390858619638833858878450654146238804414104126779031552),(16, 50127389702631356126657047272499711108246721494442230359369143317734860698130921717417824922628164268631043121914645165435420585989401023194597814295428134836966734236396670394518207332814882446558280306356837878836765568),(16, 909261609883682870982251444274752024320365136603484064151052740862248198520093427334706689184716109822682752280885170806625880590604689510428912848765451726210802150748107566527930439295436939902310872970108518998593898401605760103494818852268785937183374009441504),(16, 3862477798032266036467836003390628014690704982749564712327390664316524007804997820847509352591798875788415051850577574746592585975053225088010040177801816098177762797184477209623608413861104423863798891957175414318349677234180439204132599600484451265214424531714825168279411001085862857602844694159254619520)],#[0,0,5568,(-31472),0,9088,7392,35400]⟩,⟨#[(1, 0),(12, 664735692354311289806884395122952192),(13, 203210492928620715658182426500201932391802420908982920312740030396266716352),(12, 120323893578579225203822560243658269503416556993501612963955411578836750099883896785806976509990931904),(16, 16907867645760799998537627769984153032453747444524631427371437993893977772940205006340588589250110702867887809660950240390858619638833858878450654146238804414104126779031552),(16, 50127389702631356126657047272499711108246721494442230359369143317734860698130921717417824922628164268631043121914645165435420585989401023194597814295428134836966734236396670394518207332814882446558280306356837878836765568),(16, 909261609883682870982251444274752024320365136603484064151052740862248198520093427334706689184716109822682752280885170806625880590604689510428912848765451726210802150748107566527930439295436939902310872970108518998593898401605760103494818852268785937183374009441504),(16, 3862477798032266036467836003390628014690704982749564712327390664316524007804997820847509352591798875788415051850577574746592585975053225088010040177801816098177762797184477209623608413861104423863798891957175414318349677234180439204132599600484451265214424531714825168279411001085862857602844694159254619520)],#[0,0,5568,(-31472),0,9088,7392,35400]⟩⟩
private noncomputable def SymForce10k84d11Band4 : Bundle 10 := ⟨⟨15,32,(-54),(-54),#[29,59,89,14,44,74],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6],⟨#[(14, 794940817588578335765698422219649975329920),(13, 1244245678251619497082347905735913905472),(13, 1196373999052429518291740045540753677344),(11, 710270742669724081941284771005536),(13, 1281534820964594583238617919872776281632),(11, 766074573627166094383152615769272)],#[(1, 0),(14, 794940817588578335765698422219649975329920),(13, 206741598481865047481862913367325043312401582718572792519522624239128026432),(15, 4842073149539613497194726119808249614222600030771503089652718074625905022170528939197230759614482568760027385896049311744),(15, 210902030398424319437295467564471430570148755906112363054344609518664462403592877155394265168501540791766173246127525286108040131933234298321226302923319095066624),(15, 9186078987828178417278480264964374016832913702225411281097011326548979453298551869199136097678964070566606154418519807873932538899635127991372113738758632843697357168629840930365789034196226023196983296),(1, 0)],31736⟩,⟨#[(14, 794940817588578335765698422219649975329920),(13, 1244245678251619497082347905735913905472),(13, 1196373999052429518291740045540753677344),(11, 710270742669724081941284771005536),(13, 1281534820964594583238617919872776281632),(11, 766074573627166094383152615769272)],#[(1, 0),(14, 794940817588578335765698422219649975329920),(13, 206741598481865047481862913367325043312401582718572792519522624239128026432),(15, 4842073149539613497194726119808249614222600030771503089652718074625905022170528939197230759614482568760027385896049311744),(15, 210902030398424319437295467564471430570148755906112363054344609518664462403592877155394265168501540791766173246127525286108040131933234298321226302923319095066624),(15, 9186078987828178417278480264964374016832913702225411281097011326548979453298551869199136097678964070566606154418519807873932538899635127991372113738758632843697357168629840930365789034196226023196983296),(1, 0)],31736⟩⟩,#[⟨30,3,32,(-27),(-27),∅⟩,⟨15,6,32,(-54),(-54),∅⟩],⟨#[(1, 0),(14, 794940817588578335765698422219649975329920),(15, 31933512931126641518264882651453478424274014339612260740063567126363875475381192507840),(14, 9043259469978845225024419218196314989385352109401361557277882781578513986001121947732447514374069505719797121369520480),(15, 4031360682869472716395440906862852754828264253024695290291067910349343661676833043941165995822163553390255956550050063542985942081922995648912115555968268377468699744),(15, 1209012100857154519557204016828022434158433979433433300253238799920851041214015203564337569793789503766561349534041994500250929419284612481716978920301610020915789291192005458971792747959092653345973979848224),(15, 8248932344753491901729148873356015486874314037797509532507116255232111921275576664428319983444198415641897154936460527103202389322927804989733397961641355033787780410839756492034868809866704707726971372502102350909029635235712037295369789233693880)],#[0,0,9344,(-8640),1120,7712,22200]⟩,⟨#[(1, 0),(14, 794940817588578335765698422219649975329920),(15, 31933512931126641518264882651453478424274014339612260740063567126363875475381192507840),(14, 9043259469978845225024419218196314989385352109401361557277882781578513986001121947732447514374069505719797121369520480),(15, 4031360682869472716395440906862852754828264253024695290291067910349343661676833043941165995822163553390255956550050063542985942081922995648912115555968268377468699744),(15, 1209012100857154519557204016828022434158433979433433300253238799920851041214015203564337569793789503766561349534041994500250929419284612481716978920301610020915789291192005458971792747959092653345973979848224),(15, 8248932344753491901729148873356015486874314037797509532507116255232111921275576664428319983444198415641897154936460527103202389322927804989733397961641355033787780410839756492034868809866704707726971372502102350909029635235712037295369789233693880)],#[0,0,9344,(-8640),1120,7712,22200]⟩⟩
private noncomputable def SymForce10k84d11Band5 : Bundle 10 := ⟨⟨16,32,(-54),(-54),#[31,63,95,15,47,79],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6],⟨#[(11, 862304465596819054139388798600528),(11, 862304465596819054139388798600528),(15, 1247479730307337264470266969333845820102438880),(11, 1258034494774046345136391635404736),(14, 1193781909245739737461686954065769179920080),(14, 1235979498047133140502407177533744694704320)],#[(1, 0),(11, 862304465596819054139388798600528),(10, 1177531261760890466050607529423440992195432818167444275968),(16, 1061443687622298686554055213981368696714418629182462516512045659309910216515076713155789995941323032662294424572801393620682801152),(16, 23670985220253616055981455710167882537500618511676527993792088740981254471055894242028903387121769654733068867736554047876212400025957263779245264835209676453299638889349120),(16, 527880609995060173143380677487888160359382285016212008049345254815091599164447556846636546589215094076584825897633454879563249109662396128417158554560724993814620567869276898259763482990561889976689681432801661943808),(1, 0)],60240⟩,⟨#[(11, 862304465596819054139388798600528),(11, 862304465596819054139388798600528),(15, 1247479730307337264470266969333845820102438880),(11, 1258034494774046345136391635404736),(14, 1193781909245739737461686954065769179920080),(14, 1235979498047133140502407177533744694704320)],#[(1, 0),(11, 862304465596819054139388798600528),(10, 1177531261760890466050607529423440992195432818167444275968),(16, 1061443687622298686554055213981368696714418629182462516512045659309910216515076713155789995941323032662294424572801393620682801152),(16, 23670985220253616055981455710167882537500618511676527993792088740981254471055894242028903387121769654733068867736554047876212400025957263779245264835209676453299638889349120),(16, 527880609995060173143380677487888160359382285016212008049345254815091599164447556846636546589215094076584825897633454879563249109662396128417158554560724993814620567869276898259763482990561889976689681432801661943808),(1, 0)],60240⟩⟩,#[⟨32,3,64,(-27),(-27),∅⟩,⟨16,6,32,(-54),(-54),∅⟩],⟨#[(1, 0),(11, 862304465596819054139388798600528),(12, 286509506511300999405400757881450800062362160307946899599097506957984),(15, 2430114934122053763326061247069233245111824146685121557588768654418335655608756051824640009622973243121809777719110368983282400),(16, 490734675163563054081016093511962535630251825786420213568755893333916220263398165600471213756367275973264004774636884584315098625376927744646449268372841901897772579052358469568),(16, 77397341418108959177061929449928472657427367174471954272185961520653623940861805492600571760584868251325735585817823979956457971849349449799321542908444695065055264788077451840353240687811285905302347153258098471178614480),(16, 1787028886193896146387300173151406608092442410360270036561387892694881555741341919228752858984859810296488482433817589876479696022050217541031733783978463432512658749927071441223134346060938130686571518990325244147528509399743307972805585027930078539506918860273856)],#[0,0,1952,(-17248),1984,14032,59520]⟩,⟨#[(1, 0),(11, 862304465596819054139388798600528),(12, 286509506511300999405400757881450800062362160307946899599097506957984),(15, 2430114934122053763326061247069233245111824146685121557588768654418335655608756051824640009622973243121809777719110368983282400),(16, 490734675163563054081016093511962535630251825786420213568755893333916220263398165600471213756367275973264004774636884584315098625376927744646449268372841901897772579052358469568),(16, 77397341418108959177061929449928472657427367174471954272185961520653623940861805492600571760584868251325735585817823979956457971849349449799321542908444695065055264788077451840353240687811285905302347153258098471178614480),(16, 1787028886193896146387300173151406608092442410360270036561387892694881555741341919228752858984859810296488482433817589876479696022050217541031733783978463432512658749927071441223134346060938130686571518990325244147528509399743307972805585027930078539506918860273856)],#[0,0,1952,(-17248),1984,14032,59520]⟩⟩
private noncomputable def SymForce10k84d11Band6 : Bundle 10 := ⟨⟨17,64,(-45),(-45),#[33,67,16,50,84],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],⟨#[(12, 144552722147599364228363735662592),(11, 912946232708769714783902139680160),(15, 16525627077918610472657783198316835110912),(12, 294800734971488390926849194622976),(12, 164834820603636088854817559150592)],#[(1, 0),(12, 144552722147599364228363735662592),(15, 357584149636301817575424694250954825344289143156434376692186074265530844593520640),(16, 2103919489225055927214321263732338632989438136248816526006117855763018709693829738044822970419004271890291054481576913989010456576),(16, 46918972447430667079041588637253604685408952286878464327790633676779120506718331047104252266290739434123503656803478703450723831073951473880425187705307406870199959358013440),(1, 0)],25160⟩,⟨#[(12, 144552722147599364228363735662592),(11, 912946232708769714783902139680160),(15, 16525627077918610472657783198316835110912),(12, 294800734971488390926849194622976),(12, 164834820603636088854817559150592)],#[(1, 0),(12, 144552722147599364228363735662592),(15, 357584149636301817575424694250954825344289143156434376692186074265530844593520640),(16, 2103919489225055927214321263732338632989438136248816526006117855763018709693829738044822970419004271890291054481576913989010456576),(16, 46918972447430667079041588637253604685408952286878464327790633676779120506718331047104252266290739434123503656803478703450723831073951473880425187705307406870199959358013440),(1, 0)],25160⟩⟩,#[⟨34,2,64,(-18),(-18),∅⟩,⟨17,5,64,(-45),(-45),∅⟩],⟨#[(1, 0),(12, 144552722147599364228363735662592),(12, 151733642936814634789942827923449505035546659101340051345499321271712),(16, 2103919489225055927214321263732338632989438136248816526006117855763018709693829738044822970419004271890291054481576913989010456576),(16, 46918972447430667079041588637253604685408952286878464327790633676779120506718331047104252266290739434123503656803478703450723831073951473880425187705307406870199959358013440),(16, 1046328049527030048858556863063704655071185885173389117779880810669644220028207786075968194708127789419186165771298086779373652035007932216651245356904233301893029032055545065495638906852444789333137508420517949865984)],#[0,0,(-19296),0,0,44456]⟩,⟨#[(1, 0),(12, 144552722147599364228363735662592),(12, 151733642936814634789942827923449505035546659101340051345499321271712),(16, 2103919489225055927214321263732338632989438136248816526006117855763018709693829738044822970419004271890291054481576913989010456576),(16, 46918972447430667079041588637253604685408952286878464327790633676779120506718331047104252266290739434123503656803478703450723831073951473880425187705307406870199959358013440),(16, 1046328049527030048858556863063704655071185885173389117779880810669644220028207786075968194708127789419186165771298086779373652035007932216651245356904233301893029032055545065495638906852444789333137508420517949865984)],#[0,0,(-19296),0,0,44456]⟩⟩
private noncomputable def SymForce10k84d11Band7 : Bundle 10 := ⟨⟨18,24,(-45),(-45),#[35,71,17,53,89],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5],⟨#[(11, 1045054403978210673695965830153840),(11, 1166410625875438638141905289963312),(10, 1188964490271056631441117348800),(12, 1173713950325462540081262770617126432),(16, 795700595800133179061553927752473447725979962208)],#[(1, 0),(11, 1045054403978210673695965830153840),(14, 1441918035502427492206087085861032506862901767575063616184292057898724360192),(14, 122664820506688951461766771067444841684312788662232716866768830858767470835194494098845749668318883914091410227200),(14, 10435168864987046636977480656316718406935379433919517784874018407819708810522401770670238503681476455910521614166201870294493304242725819339207435354112),(1, 0)],42952⟩,⟨#[(11, 1045054403978210673695965830153840),(11, 1166410625875438638141905289963312),(10, 1188964490271056631441117348800),(12, 1173713950325462540081262770617126432),(16, 795700595800133179061553927752473447725979962208)],#[(1, 0),(11, 1045054403978210673695965830153840),(14, 1441918035502427492206087085861032506862901767575063616184292057898724360192),(14, 122664820506688951461766771067444841684312788662232716866768830858767470835194494098845749668318883914091410227200),(14, 10435168864987046636977480656316718406935379433919517784874018407819708810522401770670238503681476455910521614166201870294493304242725819339207435354112),(1, 0)],42952⟩⟩,#[⟨36,2,48,(-18),(-18),∅⟩,⟨18,5,24,(-45),(-45),∅⟩],⟨#[(1, 0),(11, 1045054403978210673695965830153840),(12, 367418976441708407064392796268946869793555381543251545938928921611680),(15, 79337368597075510792408843881988290224118521144477059510720698781448920762483346313076728316817173950777403690081347572859840),(15, 13015213535140753847267280395489308509553905061918817318645467346656467888583411281186318915854152537541547444705516292997889757140968162946289615462203133147915226656),(16, 196801750413158040108070378028989891643919510117196509569350396707344128599481260306397183243060174432609285592872099764570930651009079432585697890704804364884850511660478574212696319729616084686723701971163304490738682720)],#[0,0,(-12064),960,3616,50440]⟩,⟨#[(1, 0),(11, 1045054403978210673695965830153840),(12, 367418976441708407064392796268946869793555381543251545938928921611680),(15, 79337368597075510792408843881988290224118521144477059510720698781448920762483346313076728316817173950777403690081347572859840),(15, 13015213535140753847267280395489308509553905061918817318645467346656467888583411281186318915854152537541547444705516292997889757140968162946289615462203133147915226656),(16, 196801750413158040108070378028989891643919510117196509569350396707344128599481260306397183243060174432609285592872099764570930651009079432585697890704804364884850511660478574212696319729616084686723701971163304490738682720)],#[0,0,(-12064),960,3616,50440]⟩⟩
private noncomputable def SymForce10k84d11Band8 : Bundle 10 := ⟨⟨19,72,(-45),(-45),#[37,75,18,56,94],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5],⟨#[(9, 1362996484882791024181248),(10, 872012701388956617764726276800),(14, 57327440004348352027337659474543902720),(12, 205409545145232882118798669381632),(10, 967934936211117668985241600)],#[(1, 0),(9, 1362996484882791024181248),(15, 300149944665914439964084775441311327042307885455917260165228280156413109823602688),(16, 1868344716466524506935443697004435910650213138094051330434131017393756814542398154556043288974915006333289347777334887380336771072),(16, 41665479464940904868713041781411742182037583625370364579466906716371904263330756485386137597322253763979648666013379674917615415188908380864112213281763159792109676922929152),(1, 0)],18168⟩,⟨#[(9, 1362996484882791024181248),(10, 872012701388956617764726276800),(14, 57327440004348352027337659474543902720),(12, 205409545145232882118798669381632),(10, 967934936211117668985241600)],#[(1, 0),(9, 1362996484882791024181248),(15, 300149944665914439964084775441311327042307885455917260165228280156413109823602688),(16, 1868344716466524506935443697004435910650213138094051330434131017393756814542398154556043288974915006333289347777334887380336771072),(16, 41665479464940904868713041781411742182037583625370364579466906716371904263330756485386137597322253763979648666013379674917615415188908380864112213281763159792109676922929152),(1, 0)],18168⟩⟩,#[⟨38,2,72,(-18),(-18),∅⟩,⟨19,5,72,(-45),(-45),∅⟩],⟨#[(1, 0),(9, 1362996484882791024181248),(11, 283015784065016345798716985733480633493318201528027837720625856),(16, 1868344716466524506935443697004435910650213138094051330434131017393756814542398154556043288974915006333289347777334887380336771072),(16, 41665479464940904868713041781411742182037583625370364579466906716371904263330756485386137597322253763979648666013379674917615415188908380864112213281763159792109676922929152),(16, 929171241122257161212006087955633901136274139078758383585924953799728336235140925366194489765313954954659315344840782554828267159585498183558211328059108436901213283840878152932855909362751460293388373532430741536768)],#[0,0,(-22624),0,0,40792]⟩,⟨#[(1, 0),(9, 1362996484882791024181248),(11, 283015784065016345798716985733480633493318201528027837720625856),(16, 1868344716466524506935443697004435910650213138094051330434131017393756814542398154556043288974915006333289347777334887380336771072),(16, 41665479464940904868713041781411742182037583625370364579466906716371904263330756485386137597322253763979648666013379674917615415188908380864112213281763159792109676922929152),(16, 929171241122257161212006087955633901136274139078758383585924953799728336235140925366194489765313954954659315344840782554828267159585498183558211328059108436901213283840878152932855909362751460293388373532430741536768)],#[0,0,(-22624),0,0,40792]⟩⟩
private noncomputable def SymForce10k84d11Band9 : Bundle 10 := ⟨⟨20,32,(-45),(-45),#[39,79,19,59,99],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4],⟨#[(13, 1318755151720141990851593661330590015232),(12, 945228787705208353352797384902839136),(12, 810140286803494522632235330263058880),(11, 1095567108637389181513472680134336),(14, 1143414884938870753862515601288236740129920)],#[(1, 0),(13, 1318755151720141990851593661330590015232),(15, 251978060792028806863694191007661705911938189602186539529607284012538533431476224),(15, 10975192440122839612419418350366976247219663683046085094090242835952382265403546271139521954114882562106865753159981072384),(15, 478037051000037127164694475890403525119590118466988473458081665505744185061373038382741303999213462981306223457944375007709955342615014051941195150742892539019264),(1, 0)],26752⟩,⟨#[(13, 1318755151720141990851593661330590015232),(12, 945228787705208353352797384902839136),(12, 810140286803494522632235330263058880),(11, 1095567108637389181513472680134336),(14, 1143414884938870753862515601288236740129920)],#[(1, 0),(13, 1318755151720141990851593661330590015232),(15, 251978060792028806863694191007661705911938189602186539529607284012538533431476224),(15, 10975192440122839612419418350366976247219663683046085094090242835952382265403546271139521954114882562106865753159981072384),(15, 478037051000037127164694475890403525119590118466988473458081665505744185061373038382741303999213462981306223457944375007709955342615014051941195150742892539019264),(1, 0)],26752⟩⟩,#[⟨40,2,64,(-18),(-18),∅⟩,⟨20,5,32,(-45),(-45),∅⟩],⟨#[(1, 0),(13, 1318755151720141990851593661330590015232),(14, 78511828484618780483198897528629293839431233036023746659199854718826412590508640),(15, 206266731881166164900905323066800531078127628954388722588223579599448991042387247357420698983572213018259335074573656405313984),(15, 6219966270345571802044427409200049469338704779561741720133821868806950025601609668965713383706220150602154628519098302802316025334105968453741795303777275268315481792),(16, 74131863857278649191421401376880368715307866488827831904682798741993498237357584843446061221980479819793738994567972053355217355663298449417773823835470895498540070121098032560094270755804065566537931934081630221539226752)],#[0,0,(-9888),2496,1728,32416]⟩,⟨#[(1, 0),(13, 1318755151720141990851593661330590015232),(14, 78511828484618780483198897528629293839431233036023746659199854718826412590508640),(15, 206266731881166164900905323066800531078127628954388722588223579599448991042387247357420698983572213018259335074573656405313984),(15, 6219966270345571802044427409200049469338704779561741720133821868806950025601609668965713383706220150602154628519098302802316025334105968453741795303777275268315481792),(16, 74131863857278649191421401376880368715307866488827831904682798741993498237357584843446061221980479819793738994567972053355217355663298449417773823835470895498540070121098032560094270755804065566537931934081630221539226752)],#[0,0,(-9888),2496,1728,32416]⟩⟩
private noncomputable def SymForce10k84d11Band10 : Bundle 10 := ⟨⟨21,48,(-36),(-36),#[41,83,20,62],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(1, 0),(1, 0),(11, 263859612626064273247474810028448),(11, 1014556273837596066456972139693632)],#[(1, 0),(1, 0),(14, 1441912860989723900599181350534896539420054784472576469890236803147331796992),(14, 122664380307831341307648260336798973140802178922279418091745433088616839471402998172099259037839439459570391449600),(1, 0)],2016⟩,⟨#[(1, 0),(1, 0),(11, 263859612626064273247474810028448),(11, 1014556273837596066456972139693632)],#[(1, 0),(1, 0),(14, 1441912860989723900599181350534896539420054784472576469890236803147331796992),(14, 122664380307831341307648260336798973140802178922279418091745433088616839471402998172099259037839439459570391449600),(1, 0)],2016⟩⟩,#[⟨42,2,48,(-18),(-18),∅⟩,⟨21,4,48,(-36),(-36),∅⟩],⟨#[(1, 0),(1, 0),(1, 0),(15, 34384190842451775566636761434692402500725179740251244512579057414836102082902553677535739977378199353080295267307549134684576),(15, 5759143928986957050492522306137406709379979874676349730902203493870429508436028263178670886644005614495024894434054540565430840472977894664678807273932967717147510336)],#[0,0,(-15552),416,17152]⟩,⟨#[(1, 0),(1, 0),(1, 0),(15, 34384190842451775566636761434692402500725179740251244512579057414836102082902553677535739977378199353080295267307549134684576),(15, 5759143928986957050492522306137406709379979874676349730902203493870429508436028263178670886644005614495024894434054540565430840472977894664678807273932967717147510336)],#[0,0,(-15552),416,17152]⟩⟩
private noncomputable def SymForce10k84d11Band11 : Bundle 10 := ⟨⟨23,88,(-36),(-36),#[45,91,22,68],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4],⟨#[(9, 553333146929047842652907748),(10, 1209157934498346524484402152400),(14, 61896803228874381506095257142581002240),(12, 218085662704224089974692196909056)],#[(1, 0),(9, 553333146929047842652907748),(15, 358512578402381968681963814831528275818939305314490321078263993619345105602740224),(16, 2017272280514319734059066028096576790983093294417267449395312485773799706806198376575649260463233910555166594028780724863334612992),(1, 0)],18404⟩,⟨#[(9, 553333146929047842652907748),(10, 1209157934498346524484402152400),(14, 61896803228874381506095257142581002240),(12, 218085662704224089974692196909056)],#[(1, 0),(9, 553333146929047842652907748),(15, 358512578402381968681963814831528275818939305314490321078263993619345105602740224),(16, 2017272280514319734059066028096576790983093294417267449395312485773799706806198376575649260463233910555166594028780724863334612992),(1, 0)],18404⟩⟩,#[⟨46,2,88,(-18),(-18),∅⟩,⟨23,4,88,(-36),(-36),∅⟩],⟨#[(1, 0),(9, 553333146929047842652907748),(11, 483965463735102486856502759774900795909745627043965567524152500),(16, 2017272280514319734059066028096576790983093294417267449395312485773799706806198376575649260463233910555166594028780724863334612992),(16, 44986675123808636134373784828786737517613292037301948460300441890168129394236963035269890719110970786170337629035054122801950826046714613990024350115970792153263392246726656)],#[0,0,(-27308),0,45712]⟩,⟨#[(1, 0),(9, 553333146929047842652907748),(11, 483965463735102486856502759774900795909745627043965567524152500),(16, 2017272280514319734059066028096576790983093294417267449395312485773799706806198376575649260463233910555166594028780724863334612992),(16, 44986675123808636134373784828786737517613292037301948460300441890168129394236963035269890719110970786170337629035054122801950826046714613990024350115970792153263392246726656)],#[0,0,(-27308),0,45712]⟩⟩
private noncomputable def SymForce10k84d11Band12 : Bundle 10 := ⟨⟨25,80,(-36),(-36),#[49,99,24,74],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1],⟨#[(12, 934841664884496455891444217547066176),(12, 934841649406316955910386048463801152),(12, 142017730470088494239169603698688),(11, 654328107784459227569350407242760)],#[(1, 0),(12, 934841664884496455891444217547066176),(15, 314972576009015903266316622223090260519120030497062903262343861105096381540859904),(15, 13718990550980240521975478037989184484852646584295968486576128035824803468379667235599278964760855558015127553053367992320),(1, 0)],8264⟩,⟨#[(12, 934841664884496455891444217547066176),(12, 934841649406316955910386048463801152),(12, 142017730470088494239169603698688),(11, 654328107784459227569350407242760)],#[(1, 0),(12, 934841664884496455891444217547066176),(15, 314972576009015903266316622223090260519120030497062903262343861105096381540859904),(15, 13718990550980240521975478037989184484852646584295968486576128035824803468379667235599278964760855558015127553053367992320),(1, 0)],8264⟩⟩,#[⟨50,2,80,(-18),(-18),∅⟩,⟨25,4,80,(-36),(-36),∅⟩],⟨#[(1, 0),(12, 934841664884496455891444217547066176),(13, 159035649361464350795920661036363763095152354164556106425648750069013288576),(15, 13718990550980240521975478037989184484852646584295968486576128035824803468379667235599278964760855558015127553053367992320),(15, 3715014130086933080150653363182905193781467706118554796749780035185472292348687535703508608865110747234368554384258390476255066726513187051996650355932637967665071112)],#[0,0,(-20160),0,28424]⟩,⟨#[(1, 0),(12, 934841664884496455891444217547066176),(13, 159035649361464350795920661036363763095152354164556106425648750069013288576),(15, 13718990550980240521975478037989184484852646584295968486576128035824803468379667235599278964760855558015127553053367992320),(15, 3715014130086933080150653363182905193781467706118554796749780035185472292348687535703508608865110747234368554384258390476255066726513187051996650355932637967665071112)],#[0,0,(-20160),0,28424]⟩⟩
private noncomputable def SymForce10k84d11Band13 : Bundle 10 := ⟨⟨27,72,(-27),(-27),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(10, 1159844196362051174886959653800),(10, 713750143910863831361284276800),(10, 1159844196362051174886959653800)],#[(1, 0),(10, 1159844196362051174886959653800),(10, 883580302516479482997006365162910525420906485736932966976),(1, 0)],1800⟩,⟨#[(10, 1159844196362051174886959653800),(10, 713750143910863831361284276800),(10, 1159844196362051174886959653800)],#[(1, 0),(10, 1159844196362051174886959653800),(10, 883580302516479482997006365162910525420906485736932966976),(1, 0)],1800⟩⟩,#[⟨27,3,72,(-27),(-27),∅⟩],⟨#[(1, 0),(10, 1159844196362051174886959653800),(11, 607719318664989437681720874327501058762188770744638689940293096),(11, 385187879546523525694396825817737458287369370658595683679228029094662132757257492772397467112)],#[0,0,936,864]⟩,⟨#[(1, 0),(10, 1159844196362051174886959653800),(11, 607719318664989437681720874327501058762188770744638689940293096),(11, 385187879546523525694396825817737458287369370658595683679228029094662132757257492772397467112)],#[0,0,936,864]⟩⟩
private noncomputable def SymForce10k84d11Band14 : Bundle 10 := ⟨⟨29,112,(-27),(-27),#[28,57,86],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(14, 61315549947374648938646284931204382720),(13, 109700662330680396787080157825597440),(12, 266271633317669619101019365572608)],#[(1, 0),(14, 61315549947374648938646284931204382720),(15, 683666914022926519071533090666484593861416340925432919920114820062754563198812160),(1, 0)],24144⟩,⟨#[(14, 61315549947374648938646284931204382720),(13, 109700662330680396787080157825597440),(12, 266271633317669619101019365572608)],#[(1, 0),(14, 61315549947374648938646284931204382720),(15, 683666914022926519071533090666484593861416340925432919920114820062754563198812160),(1, 0)],24144⟩⟩,#[⟨29,3,112,(-27),(-27),∅⟩],⟨#[(1, 0),(14, 61315549947374648938646284931204382720),(15, 683666914022926519071533090666484593861416340925432919920114820062754563198812160),(15, 29777893848224902773481843146989303417089573418696251329101031178484255912983483270836481788917259678902033443951582642176)],#[0,0,0,24144]⟩,⟨#[(1, 0),(14, 61315549947374648938646284931204382720),(15, 683666914022926519071533090666484593861416340925432919920114820062754563198812160),(15, 29777893848224902773481843146989303417089573418696251329101031178484255912983483270836481788917259678902033443951582642176)],#[0,0,0,24144]⟩⟩
private noncomputable def SymForce10k84d11Band15 : Bundle 10 := ⟨⟨31,120,(-27),(-27),#[30,61,92],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[(14, 57327440002955669483141290005933588480),(13, 94121870047033476533293626536755200),(12, 205409545825253655661923184803840)],#[(1, 0),(14, 57327440002955669483141290005933588480),(15, 639200037764823310296821079947899985060905404615125385769420310986718851737059328),(1, 0)],21256⟩,⟨#[(14, 57327440002955669483141290005933588480),(13, 94121870047033476533293626536755200),(12, 205409545825253655661923184803840)],#[(1, 0),(14, 57327440002955669483141290005933588480),(15, 639200037764823310296821079947899985060905404615125385769420310986718851737059328),(1, 0)],21256⟩⟩,#[⟨31,3,120,(-27),(-27),∅⟩],⟨#[(1, 0),(14, 57327440002955669483141290005933588480),(15, 639200037764823310296821079947899985060905404615125385769420310986718851737059328),(15, 27841088228680803791809017715052966208428649422435765163982707974286041406814319918696225238322049342090065994503355891712)],#[0,0,0,21256]⟩,⟨#[(1, 0),(14, 57327440002955669483141290005933588480),(15, 639200037764823310296821079947899985060905404615125385769420310986718851737059328),(15, 27841088228680803791809017715052966208428649422435765163982707974286041406814319918696225238322049342090065994503355891712)],#[0,0,0,21256]⟩⟩
private noncomputable def SymForce10k84d11Band16 : Bundle 10 := ⟨⟨33,80,(-27),(-27),#[32,65,98],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3],⟨#[(11, 1136171599954388996032365951452928),(11, 1136171599954388996032365951452928),(11, 1136290442226494591439272674330368)],#[(1, 0),(11, 1136171599954388996032365951452928),(11, 720134305322224473854484110609428705861427671184211990869706496),(1, 0)],3504⟩,⟨#[(11, 1136171599954388996032365951452928),(11, 1136171599954388996032365951452928),(11, 1136290442226494591439272674330368)],#[(1, 0),(11, 1136171599954388996032365951452928),(11, 720134305322224473854484110609428705861427671184211990869706496),(1, 0)],3504⟩⟩,#[⟨33,3,80,(-27),(-27),∅⟩],⟨#[(1, 0),(11, 1136171599954388996032365951452928),(12, 377514963425734418820901572145574028242899586493233694981215216995840),(12, 122513813896078051726031847955809045922826840871340800145576600525270780585384896226535417284119236096)],#[0,0,1792,1712]⟩,⟨#[(1, 0),(11, 1136171599954388996032365951452928),(12, 377514963425734418820901572145574028242899586493233694981215216995840),(12, 122513813896078051726031847955809045922826840871340800145576600525270780585384896226535417284119236096)],#[0,0,1792,1712]⟩⟩
private noncomputable def SymForce10k84d11Band17 : Bundle 10 := ⟨⟨35,96,(-18),(-18),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 30453334036205494145898318921728),(12, 799717681515526127972081498015795616)],#[(1, 0),(12, 30453334036205494145898318921728),(1, 0)],2464⟩,⟨#[(12, 30453334036205494145898318921728),(12, 799717681515526127972081498015795616)],#[(1, 0),(12, 30453334036205494145898318921728),(1, 0)],2464⟩⟩,#[⟨35,2,96,(-18),(-18),∅⟩],⟨#[(1, 0),(12, 30453334036205494145898318921728),(13, 68033211380706040362233448498355490207685355166224363937638905488372664736)],#[0,0,2464]⟩,⟨#[(1, 0),(12, 30453334036205494145898318921728),(13, 68033211380706040362233448498355490207685355166224363937638905488372664736)],#[0,0,2464]⟩⟩
private noncomputable def SymForce10k84d11Band18 : Bundle 10 := ⟨⟨37,144,(-18),(-18),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 22291083364307183832164990976),(12, 677714551127089699684215556814047272)],#[(1, 0),(12, 22291083364307183832164990976),(1, 0)],2088⟩,⟨#[(12, 22291083364307183832164990976),(12, 677714551127089699684215556814047272)],#[(1, 0),(12, 22291083364307183832164990976),(1, 0)],2088⟩⟩,#[⟨37,2,144,(-18),(-18),∅⟩],⟨#[(1, 0),(12, 22291083364307183832164990976),(13, 57650423367525259463526985205434524109368190460880682875586675956609517608)],#[0,0,2088]⟩,⟨#[(1, 0),(12, 22291083364307183832164990976),(13, 57650423367525259463526985205434524109368190460880682875586675956609517608)],#[0,0,2088]⟩⟩
private noncomputable def SymForce10k84d11Band19 : Bundle 10 := ⟨⟨39,96,(-18),(-18),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 30438475128772098209189193056256),(12, 747842895413416897615146031190116608)],#[(1, 0),(12, 30438475128772098209189193056256),(1, 0)],2304⟩,⟨#[(12, 30438475128772098209189193056256),(12, 747842895413416897615146031190116608)],#[(1, 0),(12, 30438475128772098209189193056256),(1, 0)],2304⟩⟩,#[⟨39,2,96,(-18),(-18),∅⟩],⟨#[(1, 0),(12, 30438475128772098209189193056256),(13, 63615554138023076061842239554854201706503008548079125853949597238458059008)],#[0,0,2304]⟩,⟨#[(1, 0),(12, 30438475128772098209189193056256),(13, 63615554138023076061842239554854201706503008548079125853949597238458059008)],#[0,0,2304]⟩⟩
private noncomputable def SymForce10k84d11Band20 : Bundle 10 := ⟨⟨41,160,(-18),(-18),#[40,81],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 24767870663103227240233566208),(12, 825726075380727284806741014066170352)],#[(1, 0),(12, 24767870663103227240233566208),(1, 0)],2544⟩,⟨#[(12, 24767870663103227240233566208),(12, 825726075380727284806741014066170352)],#[(1, 0),(12, 24767870663103227240233566208),(1, 0)],2544⟩⟩,#[⟨41,2,160,(-18),(-18),∅⟩],⟨#[(1, 0),(12, 24767870663103227240233566208),(13, 70240745661307486853794834322426237825457018085799945364918933446912248304)],#[0,0,2544]⟩,⟨#[(1, 0),(12, 24767870663103227240233566208),(13, 70240745661307486853794834322426237825457018085799945364918933446912248304)],#[0,0,2544]⟩⟩
private noncomputable def SymForce10k84d11Band21 : Bundle 10 := ⟨⟨43,168,(-18),(-18),#[42,85],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 101649007752847934531567616),(11, 1217538976072886366201717758625664)],#[(1, 0),(11, 101649007752847934531567616),(1, 0)],1920⟩,⟨#[(11, 101649007752847934531567616),(11, 1217538976072886366201717758625664)],#[(1, 0),(11, 101649007752847934531567616),(1, 0)],1920⟩⟩,#[⟨43,2,168,(-18),(-18),∅⟩],⟨#[(1, 0),(11, 101649007752847934531567616),(12, 202248981415600635274345670690307861455614227733044615941633449920384)],#[0,0,1920]⟩,⟨#[(1, 0),(11, 101649007752847934531567616),(12, 202248981415600635274345670690307861455614227733044615941633449920384)],#[0,0,1920]⟩⟩
private noncomputable def SymForce10k84d11Band22 : Bundle 10 := ⟨⟨45,96,(-18),(-18),#[44,89],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 7792249284288402433118007337156608),(13, 781642531552934957081270240692638847584)],#[(1, 0),(13, 7792249284288402433118007337156608),(1, 0)],4704⟩,⟨#[(13, 7792249284288402433118007337156608),(13, 781642531552934957081270240692638847584)],#[(1, 0),(13, 7792249284288402433118007337156608),(1, 0)],4704⟩⟩,#[⟨45,2,96,(-18),(-18),∅⟩],⟨#[(1, 0),(13, 7792249284288402433118007337156608),(14, 34045121833480855024542076856642459561377017708676541728094761622435252852494944)],#[0,0,4704]⟩,⟨#[(1, 0),(13, 7792249284288402433118007337156608),(14, 34045121833480855024542076856642459561377017708676541728094761622435252852494944)],#[0,0,4704]⟩⟩
private noncomputable def SymForce10k84d11Band23 : Bundle 10 := ⟨⟨47,184,(-18),(-18),#[46,93],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[(12, 21363157212212366212025286656),(12, 669940684284775355769875010299758608)],#[(1, 0),(12, 21363157212212366212025286656),(1, 0)],2064⟩,⟨#[(12, 21363157212212366212025286656),(12, 669940684284775355769875010299758608)],#[(1, 0),(12, 21363157212212366212025286656),(1, 0)],2064⟩⟩,#[⟨47,2,184,(-18),(-18),∅⟩],⟨#[(1, 0),(12, 21363157212212366212025286656),(13, 56987774808778700641578814437148959360813351713254987177147453038217267216)],#[0,0,2064]⟩,⟨#[(1, 0),(12, 21363157212212366212025286656),(13, 56987774808778700641578814437148959360813351713254987177147453038217267216)],#[0,0,2064]⟩⟩
private noncomputable def SymForce10k84d11Band24 : Bundle 10 := ⟨⟨49,168,(-18),(-18),#[48,97],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[(11, 208177153696901450032762650624),(11, 1095576992796007805694654298523328)],#[(1, 0),(11, 208177153696901450032762650624),(1, 0)],1728⟩,⟨#[(11, 208177153696901450032762650624),(11, 1095576992796007805694654298523328)],#[(1, 0),(11, 208177153696901450032762650624),(1, 0)],1728⟩⟩,#[⟨49,2,168,(-18),(-18),∅⟩],⟨#[(1, 0),(11, 208177153696901450032762650624),(12, 182041365712720421043306531204603891611805293459759566984667194590912)],#[0,0,1728]⟩,⟨#[(1, 0),(11, 208177153696901450032762650624),(12, 182041365712720421043306531204603891611805293459759566984667194590912)],#[0,0,1728]⟩⟩
private noncomputable def pool : Array (Bundle 10) := #[SymForce10k84d11Band0,SymForce10k84d11Band1,SymForce10k84d11Band2,SymForce10k84d11Band3,SymForce10k84d11Band4,SymForce10k84d11Band5,SymForce10k84d11Band6,SymForce10k84d11Band7,SymForce10k84d11Band8,SymForce10k84d11Band9,SymForce10k84d11Band10,SymForce10k84d11Band11,SymForce10k84d11Band12,SymForce10k84d11Band13,SymForce10k84d11Band14,SymForce10k84d11Band15,SymForce10k84d11Band16,SymForce10k84d11Band17,SymForce10k84d11Band18,SymForce10k84d11Band19,SymForce10k84d11Band20,SymForce10k84d11Band21,SymForce10k84d11Band22,SymForce10k84d11Band23,SymForce10k84d11Band24]
private noncomputable def bank (j : J) := pool[j.val]?.getD SymForce10k84d11Band0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem table : ∀ d : Fin (100+1), mass 10 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 101 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem wcheck (i : I) : W i = weight 10 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem rcheck : ∀ s : S, R s = radius 10 s := by decide +kernel
private noncomputable def reps : List S := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]
private noncomputable def test (i : I) : Bool :=
  reps.all fun s => !more i s ||
    decide (4 * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (base j).grant i s)
private noncomputable def page (a : Fin 10) :=
  (List.finRange 10).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 25000000 in
theorem cap (q : Label 10 ≃ Cell 10)  (m83 : ([0,9,90,99] : List ℕ).contains (ix (q 83)) = false) :
    siteScore q ≤ 593368 := by
  have different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys := by decide +kernel
  have item0 : (bank 0).check pins 4 := by decide +kernel
  have item1 : (bank 1).check pins 4 := by decide +kernel
  have item2 : (bank 2).check pins 4 := by decide +kernel
  have item3 : (bank 3).check pins 4 := by decide +kernel
  have item4 : (bank 4).check pins 4 := by decide +kernel
  have item5 : (bank 5).check pins 4 := by decide +kernel
  have item6 : (bank 6).check pins 4 := by decide +kernel
  have item7 : (bank 7).check pins 4 := by decide +kernel
  have item8 : (bank 8).check pins 4 := by decide +kernel
  have item9 : (bank 9).check pins 4 := by decide +kernel
  have item10 : (bank 10).check pins 4 := by decide +kernel
  have item11 : (bank 11).check pins 4 := by decide +kernel
  have item12 : (bank 12).check pins 4 := by decide +kernel
  have item13 : (bank 13).check pins 4 := by decide +kernel
  have item14 : (bank 14).check pins 4 := by decide +kernel
  have item15 : (bank 15).check pins 4 := by decide +kernel
  have item16 : (bank 16).check pins 4 := by decide +kernel
  have item17 : (bank 17).check pins 4 := by decide +kernel
  have item18 : (bank 18).check pins 4 := by decide +kernel
  have item19 : (bank 19).check pins 4 := by decide +kernel
  have item20 : (bank 20).check pins 4 := by decide +kernel
  have item21 : (bank 21).check pins 4 := by decide +kernel
  have item22 : (bank 22).check pins 4 := by decide +kernel
  have item23 : (bank 23).check pins 4 := by decide +kernel
  have item24 : (bank 24).check pins 4 := by decide +kernel
  have passed (j : J) : (bank j).check pins 4 := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24

  have mirror : ∀ j : J, Fold10.valid (base j) := by decide +kernel
  have priceMirror : ∀ s, col (Fold10.canon s) = col s := by decide +kernel
  have maskMirror : ∀ s,
      ([0,9,90,99] : List ℕ).contains (ix (Fold10.canon s)) =
        ([0,9,90,99] : List ℕ).contains (ix s) := by decide +kernel
  have included : ∀ s : S, Fold10.canon s ∈ reps := by decide +kernel
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have lines8 : page 8 = true := by decide +kernel
  have lines9 : page 9 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=10) (n:=10)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
      · exact lines8
      · exact lines9
    exact List.all_eq_true.mp t b (List.mem_finRange b)

  have total :
      (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
      4 * (4*((593368:ℤ)+1)) := by decide +kernel

  have obeys : obey pins q := by
    intro i s eq
    have miss : ∀ j : I, seat pins j = none := by decide +kernel
    rw [miss] at eq
    contradiction
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e83 : i = 83
    · subst i; unfold more; rw [m83]; decide +kernel
    simp [more,e83]
  apply Force84.Pack.Nested.cap q 4 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  have t := List.all_eq_true.mp (allRows i) (Fold10.canon (q i)) (included _)
  have allowed : more i (Fold10.canon (q i)) = true := by
    unfold more
    rw [maskMirror]
    exact rest i
  simp only [allowed,Bool.not_true,Bool.false_or,decide_eq_true_eq,wcheck,rcheck,
    Fold10.rad,priceMirror] at t
  rw [sum_congr rfl (fun j _ => Fold10.grant (base j) (mirror j) i (q i))] at t
  exact t
end Force84.Pack.SymForce10k84d11

namespace Force84
open scoped Classical
open Finset

set_option maxHeartbeats 1200000 in
private theorem hall_of_val_bound (n T : ℕ)
    (x : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))} → Fin n × Fin n)
    (hx : Function.Injective x)
    (hbound : ∀ q : Fin (n*n) ≃ Fin n × Fin n,
      (∀ i : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))}, q i.val = x i) →
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ T) :
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let R := {s // s ∉ Set.range x}
    let P := {i // ¬C i}
    let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
    let X (s : S) : ℤ := s.1.val
    let Y (s : S) : ℤ := s.2.val
    let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
    let w (i : Subtype A) (s : R) :=
      (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
      2 * (∑ j, a i j * X (x j)) * X s.val -
      2 * (∑ j, a i j * Y (x j)) * Y s.val
    let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
    ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
      (∀ i, (L i).card = Fintype.card (Subtype A) ∧
        ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
      (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
      (∑ s, ∑ t, D s t) +
      (∑ i : {i // C i}, ∑ j : {j // C j}, (Wg i.val j.val - 1) * D (x i) (x j)) +
      2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1) := by
  let I := Fin (n*n)
  let S := Fin n × Fin n
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
    (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
    2 * (∑ j, a i j * X (x j)) * X s.val -
    2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  have e : Nonempty (P ≃ R) := by
    have h := Fintype.card_congr (Equiv.ofInjective x hx)
    have size : Fintype.card I = Fintype.card S := Fintype.card_congr
      (finProdFinEquiv (m:=n) (n:=n)).symm
    refine ⟨Fintype.equivOfCardEq ?_⟩
    unfold P R
    rw [Fintype.card_subtype_compl C,Fintype.card_subtype_compl (fun j => j ∈ Set.range x)]
    exact congrArg₂ Nat.sub size h
  let gain (i : P) (s : R) := ∑ j : Subtype C, (Wg i.val j.val - 1) * D s.val (x j)
  have free : ∀ i, ¬A i → ∀ j, gain i j = 0 := by
    intro i hi j
    apply sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
    have one : Wg i.val k.val = 1 := by
      rcases not_not.mp i.property with u|p
      · simp [Wg,u]
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.short_iff A gain equiv free w b moment
    ((∑ s, ∑ t, D s t) + (∑ i : Subtype C, ∑ j : Subtype C,
      (Wg i.val j.val - 1) * D (x i) (x j))) (2*((T:ℤ)+1))).mp
  obtain ⟨u, v, f, feas, eqf⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices equiv gain
  let q : I ≃ S := (Equiv.sumCompl C).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective x hx) f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc (i : Subtype C) : q i.val = x i := by
    rw [show i.val = Equiv.sumCompl C (.inl i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have qp (i : P) : q i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl C (.inr i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have hval := hbound q qc
  let σ : Equiv.Perm S := q.symm.trans finProdFinEquiv.symm
  have hfn : (fun s : S => (finProdFinEquiv (σ s)).val + 1) = (fun s : S => (q.symm s).val + 1) := by
    funext s; simp [σ]
  have hval' : OMA.S_oeis_a261177.val n (fun s => (finProdFinEquiv (σ s)).val + 1) ≤ T := by
    rwa [hfn]
  have hsum := (OMA.R_oeis_a261177_R1_H1_R1_H4_R2.undo n T σ).mp hval'
  have qeq : finProdFinEquiv.symm.trans σ.symm = q := by
    apply Equiv.ext; intro i; change q (finProdFinEquiv (finProdFinEquiv.symm i)) = q i
    rw [Equiv.apply_symm_apply]
  change (∑ i, ∑ j, Wg i j * D ((finProdFinEquiv.symm.trans σ.symm) i) ((finProdFinEquiv.symm.trans σ.symm) j)) < _ at hsum
  rw [qeq] at hsum
  have ind : ∀ i j : I, ¬C i → ¬C j → i ≠ j → Wg i j = 1 := by
    intro i j ha hb ij
    rcases not_not.mp ha with ha|ha
    · simp [Wg, ha]
    rcases not_not.mp hb with hb|hb
    · simp [Wg, hb]
    have ne : i.val + 1 ≠ j.val + 1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w1 : Nat.gcd (i.val + 1) (j.val + 1) = 1 := (Nat.coprime_primes ha hb).mpr ne
    simp [Wg, w1]
  rw [OMA.R_oeis_a261177_R1_H1_R1_H4_R2.expandPairs C Wg D q
    (fun i j => by unfold Wg; rw [Nat.gcd_comm])
    (fun s t => by unfold D; ring) (fun s => by simp [D]) ind] at hsum
  refine ⟨u, v, feas, ?_⟩
  rw [eqf]
  simp only [qc, qp] at hsum
  exact hsum

def corner (s : Cell 10) : Prop :=
  (s.1.val = 0 ∨ s.1.val = 9) ∧ (s.2.val = 0 ∨ s.2.val = 9)

theorem outside (q : Label 10 ≃ Cell 10) (h : ¬corner (q 83)) :
    siteScore q ≤ 593368 := by
  have mask : ∀ s : Cell 10, ¬corner s →
      ([0,9,90,99] : List ℕ).contains (Pack.SymForce10k84d11.ix s) = false := by
    unfold corner
    decide +kernel
  exact Pack.SymForce10k84d11.cap q (mask _ h)

theorem forced (q : Label 10 ≃ Cell 10) (high : 593368 < siteScore q) :
    corner (q 83) := by
  by_contra hn
  exact high.not_ge (outside q hn)

set_option maxHeartbeats 1600000 in
theorem solved : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H1_R1.H2 := by
  intro x hx _ pin
  let i : {j : Fin (10*10) // ¬(j.val+1 = 1 ∨ Nat.Prime (j.val+1))} := ⟨83, by decide⟩
  have out : ¬corner (x i) := ((pin i).2.1 rfl).1
  apply hall_of_val_bound 10 593378 x hx
  intro q hq
  have a : q 83 = x i := hq i
  exact (outside q (by rw [a];exact out)).trans (by decide)
end Force84

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H1_R1.H2 := Force84.solved
