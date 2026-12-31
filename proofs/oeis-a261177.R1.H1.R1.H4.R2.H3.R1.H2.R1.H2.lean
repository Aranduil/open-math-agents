import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1

/- Delacorte, side 13. Printed label 120 must be in a corner even to tie
the record. The other 168 labels are unrestricted. We verify an integer
price certificate on 28 representatives, including invariance of every
coordinate grant and the forbidden-cell predicate. Credit Liuning Peng
(@Magicalliuning), AI-assisted with Codex. Hall argument adapted from our
#406700 and the variance framework with Antigravity. Nested divisor costs
are also used by Cameron-Lyons in the public Delacorte search. -/
/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace PriceThirteenVariance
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

end PriceThirteenVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace PriceThirteen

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
  have h := PriceThirteenVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end PriceThirteen

namespace PriceThirteen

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

end PriceThirteen

namespace PriceThirteen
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
end PriceThirteen
namespace PriceThirteen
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

end PriceThirteen
namespace PriceThirteen.Pack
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
end PriceThirteen.Pack

namespace PriceThirteen.Pack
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
end PriceThirteen.Pack
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace PriceThirteen.Pack.Nested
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
end PriceThirteen.Pack.Nested
namespace PriceThirteen.Pack.Nested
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
end PriceThirteen.Pack.Nested

namespace PriceThirteen.Pack.Fold13
open Finset

def fold (i : Fin 13) := min i i.rev
def canon (s : Cell 13) : Cell 13 :=
  if fold s.1 ≤ fold s.2 then (fold s.1,fold s.2) else (fold s.2,fold s.1)

def valid (b : Band 13) : Prop :=
  ∀ k ∈ range b.count, ∀ t : Fin 13,
    get b.X.rows k (fold t).val = get b.X.rows k t.val ∧
    get b.Y.rows k t.val = get b.X.rows k t.val
instance (b : Band 13) : Decidable (valid b) := by unfold valid;infer_instance

theorem grant (b : Band 13) (good : valid b) (i : Label 13) (s : Cell 13) :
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

theorem rad : ∀ s : Cell 13, radius 13 (canon s) = radius 13 s := by decide +kernel

end PriceThirteen.Pack.Fold13

namespace PriceThirteen.Pack.Nested
open Finset
variable {n : ℕ} [NeZero n]

/-- The two accounts share an entire dynamic program when the arrays and
    the prefix biases agree. The coordinates of the labels need not agree. -/
def Bundle.oneAxis (b : Bundle n) (pins : Array (Option (Cell n))) (sc : ℤ) : Prop :=
  b.base.accurate pins sc ∧ (∀ j ∈ b.ids, (b.cut j).correct b.base pins sc) ∧
  (∀ i ∈ b.ids, ∀ j ∈ b.ids, b.key i = b.key j → i = j) ∧
  checked n b.base.count b.base.X b.dx (b.bill Cut.bX) = true ∧
  (∀ j ∈ b.ids, (b.cut j).bX = (b.cut j).bY)

instance (b : Bundle n) (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (b.oneAxis pins sc) := by unfold Bundle.oneAxis;infer_instance

theorem Bundle.bothAxes (b : Bundle n) {pins : Array (Option (Cell n))} {sc : ℤ}
    (e : b.base.X = b.base.Y) (r : b.dx = b.dy) (a : b.oneAxis pins sc) :
    b.check pins sc := by
  obtain ⟨size,verify,inj,xok,bias⟩ := a
  have same : b.bill Cut.bX = b.bill Cut.bY := by
    funext t z
    unfold Bundle.bill
    apply sum_congr rfl
    intro j hj
    rw [bias j hj]
  exact ⟨size,verify,inj,xok,by rw [← e,← r,← same];exact xok⟩

omit [NeZero n] in
theorem distinct_keys {m : ℕ} (b : Fin m → Bundle n) (assign : ℕ → ℕ)
    (ok : ∀ i, ∀ d ∈ (b i).keys, assign d = i.val) :
    ∀ i j, i ≠ j → Disjoint (b i).keys (b j).keys := by
  intro i j ne
  refine disjoint_left.mpr (fun d s t => ne ?_)
  exact Fin.ext ((ok _ d s).symm.trans (ok _ d t))

end PriceThirteen.Pack.Nested

namespace PriceThirteen.Pack.Nested
open Finset
variable {n : ℕ} [NeZero n]

/-- For an unpinned class, it suffices to verify divisibility over the
    prefix and to count the distinct labels in it. -/
def describes (b : Band n) (d k : ℕ) : Prop :=
  k = n*n/d ∧ k ≤ b.count ∧ ∀ j ∈ range k, d ∣ (b.tile j).val + 1

instance (b : Band n) (d k : ℕ) : Decidable (describes b d k) := by
  unfold describes;infer_instance

theorem described {b : Band n} {k d : ℕ}
    (undo : ∀ j ∈ range b.count, b.index (b.tile j) = j)
    (h : describes b d k) : group n d = (range k).image b.tile := by
  have small (i : ℕ) (hi : i ∈ range k) : b.index (b.tile i) = i :=
    undo i (mem_range.mpr ((mem_range.mp hi).trans_le h.2.1))
  have inj : Set.InjOn b.tile ↑(range k) := by
    intro i hi j hj eq
    simpa only [small i hi,small j hj] using congrArg b.index eq
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,h.2.2 j hj⟩
  rw [card_image_of_injOn inj,card_range,group_card,h.1]

def indices (b : Band n) :=
  (List.range (n*n)).all fun z =>
    let j := b.slot[z]?.getD b.count
    decide (b.count ≤ j) || (((b.free[j]?.getD 0).val == z))

theorem back {b : Band n} (t : indices b = true) :
    ∀ i : Label n, b.index i < b.count → b.tile (b.index i) = i := by
  intro i lt
  have a := List.all_eq_true.mp t i.val (List.mem_range.mpr i.isLt)
  change (decide (b.count ≤ b.index i) || ((b.tile (b.index i)).val == i.val)) = true at a
  rw [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact Fin.ext (a.resolve_left (not_le.mpr lt))

def basic (b : Band n) (sc : ℤ) : Prop :=
  b.rate = sc * (b.d.totient : ℤ) ∧ 1 < n*n/b.d ∧ b.frozen = ∅ ∧
  (∀ j ∈ range b.count, b.index (b.tile j) = j) ∧ indices b = true ∧
  describes b b.d b.count ∧ b.bX = (b.count:ℤ)*(1-n) ∧ b.bY = b.bX

instance (b : Band n) (sc : ℤ) : Decidable (basic b sc) := by unfold basic;infer_instance

theorem accurate {b : Band n} {sc : ℤ} (v : basic b sc)
    (pins : Array (Option (Cell n))) : b.accurate pins sc := by
  obtain ⟨rate,live,empty,undo,other,desc,bx,by'⟩ := v
  refine ⟨rate,live,?_,?_,undo,back other,?_,?_,?_⟩
  · rw [empty,union_empty];exact described undo desc
  · simp [empty]
  · simp [empty]
  · simp [Band.bias,empty,bx]
  simp [Band.bias,empty,by',bx]

def relates (c : Cut n) (b : Band n) (sc : ℤ) : Prop :=
  describes b c.d c.len ∧ c.d ≤ n*n ∧ 1 < n*n/c.d ∧ c.rate = sc * (c.d.totient : ℤ) ∧
    c.frozen = ∅ ∧ c.bX = (c.len:ℤ)*(1-n) ∧ c.bY = c.bX

instance (c : Cut n) (b : Band n) (sc : ℤ) : Decidable (relates c b sc) := by
  unfold relates;infer_instance

theorem checkpoint {c : Cut n} {b : Band n} {sc : ℤ} (g : basic b sc)
    (v : relates c b sc) (pins : Array (Option (Cell n))) : c.correct b pins sc := by
  obtain ⟨d,rangeD,live,rate,e,x,y⟩ := v
  refine ⟨d.2.1,rangeD,live,rate,?_,?_,?_,?_,?_⟩
  · rw [e,union_empty];exact described g.2.2.2.1 d
  · simp [e]
  · simp [e]
  · simp [Cut.bias,e,x]
  simp [Cut.bias,e,y,x]

def short (p : Bundle n) (sc : ℤ) : Prop :=
  basic p.base sc ∧ (∀ j ∈ p.ids, relates (p.cut j) p.base sc) ∧
  (∀ i ∈ p.ids, ∀ j ∈ p.ids, p.key i = p.key j → i = j) ∧
  checked n p.base.count p.base.X p.dx (p.bill Cut.bX) = true

instance (p : Bundle n) (sc : ℤ) : Decidable (short p sc) := by unfold short;infer_instance

theorem shortcut (p : Bundle n) {pins : Array (Option (Cell n))} {sc : ℤ}
    (e : p.base.X = p.base.Y) (r : p.dx = p.dy) (a : short p sc) :
    p.check pins sc := by
  apply p.bothAxes e r
  refine ⟨accurate a.1 pins,fun j h => checkpoint a.1 (a.2.1 j h) pins,
      a.2.2.1,a.2.2.2,fun j h => ?_⟩
  exact (a.2.1 j h).2.2.2.2.2.2.symm

end PriceThirteen.Pack.Nested

namespace PriceThirteen.Pack.SparseThirteen
open Finset PriceThirteen.Pack.Nested

private abbrev I := Label 13
private abbrev S := Cell 13
private abbrev J := Fin 35
def ix (s : S) := 13*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-14016),(-7296),(-5056),2496,(-3456),23104,(-1920),23104,14464,32384,(-960),82304,0,40384,53696,53696,(-1920),94272,(-1920),101888,62976,42048,(-320),166656,(-21184),26944,38080,116352,(-125568),177632,(-960),86976,60576,12352,69280,190272,(-122112),17312,63616,195520,(-107072),195552,(-3936),104736,141248,42048,(-2688),208480,28864,116032,58048,119552,0,175136,78816,185952,46912,(-192),(-113776),258528,(-110816),37984,159808,126080,74624,196448,(-102480),106752,60032,205024,(-95088),254912,(-92928),14656,139648,116096,87296,194784,(-8544),308640,86144,33984,(-7520),262464,30784,11904,(-21184),152672,(-14016),255744,40384,80256,26304,14976,30784,232672,(-14016),100800,122976,191264,(-14016),167872,(-14016),164480,214112,19840,(-14016),240880,(-14016),193344,(-16576),216800,(-14016),155488,34784,63360,124480,(-66144),35584,469664,(-960),(-62016),(-3520),75136,(-21440),258432,(-14016),126080,19296,188128,(-14016),254368,35584,(-50912),193888,152192,(-14016),180800,(-14016),262464,22560,13024,42880,262240,(-5440),13888,131488,73216,(-14016),260000,(-14016),160736,117248,200672,33184,262048,(-14016),17152,28224,293152,39584,214048,(-14016),86912,224256,19232,(-14016),262080,0]
private noncomputable def cols : Array ℤ := #[746432,569712,431008,341168,282688,251536,241984,251536,282688,341168,431008,569712,746432,569712,404224,293200,222880,178768,154720,147216,154720,178768,222880,293200,404224,569712,431008,293200,204928,147216,111616,91408,85120,91408,111616,147216,204928,293200,431008,341168,222880,147216,98144,67600,52000,46992,52000,67600,98144,147216,222880,341168,282688,178768,111616,67600,41984,27536,24832,27536,41984,67600,111616,178768,282688,251536,154720,91408,52000,27536,19424,16720,19424,27536,52000,91408,154720,251536,241984,147216,85120,46992,24832,16720,14016,16720,24832,46992,85120,147216,241984,251536,154720,91408,52000,27536,19424,16720,19424,27536,52000,91408,154720,251536,282688,178768,111616,67600,41984,27536,24832,27536,41984,67600,111616,178768,282688,341168,222880,147216,98144,67600,52000,46992,52000,67600,98144,147216,222880,341168,431008,293200,204928,147216,111616,91408,85120,91408,111616,147216,204928,293200,431008,569712,404224,293200,222880,178768,154720,147216,154720,178768,222880,293200,404224,569712,746432,569712,431008,341168,282688,251536,241984,251536,282688,341168,431008,569712,746432]
private noncomputable def weights : Array ℤ := #[169,253,281,337,301,421,313,421,389,449,319,561,325,469,501,501,313,583,313,597,521,473,323,701,421,481,497,625,309,745,319,581,531,461,541,771,313,469,533,745,329,781,295,617,681,473,307,829,439,629,521,637,325,745,571,781,497,449,285,981,289,463,701,645,553,781,301,609,523,809,309,959,313,469,701,625,583,793,325,889,605,493,333,1041,445,379,421,701,169,979,469,557,431,391,445,909,169,595,639,777,169,725,169,721,837,409,169,933,169,789,425,861,169,709,455,533,641,369,457,1185,319,373,441,547,421,1015,169,645,407,773,169,981,457,385,789,693,169,729,169,1029,419,393,475,1087,441,397,647,553,169,1005,169,709,629,809,451,1005,169,409,437,969,467,853,169,577,871,417,169,1253,325]
private noncomputable def rs : Array ℤ := #[288,244,208,180,160,148,144,148,160,180,208,244,288,244,200,164,136,116,104,100,104,116,136,164,200,244,208,164,128,100,80,68,64,68,80,100,128,164,208,180,136,100,72,52,40,36,40,52,72,100,136,180,160,116,80,52,32,20,16,20,32,52,80,116,160,148,104,68,40,20,8,4,8,20,40,68,104,148,144,100,64,36,16,4,0,4,16,36,64,100,144,148,104,68,40,20,8,4,8,20,40,68,104,148,160,116,80,52,32,20,16,20,32,52,80,116,160,180,136,100,72,52,40,36,40,52,72,100,136,180,208,164,128,100,80,68,64,68,80,100,128,164,208,244,200,164,136,116,104,100,104,116,136,164,200,244,288,244,208,180,160,148,144,148,160,180,208,244,288]
private noncomputable def coeff : Array ℕ := #[0,169,84,112,84,132,56,144,84,108,64,150,56,156,72,88,80,144,54,144,64,96,70,154,56,120,72,108,72,140,40,150,80,100,64,96,48,144,72,96,64,160,48,126,60,72,66,138,48,126,60,96,72,156,54,120,72,72,56,116,32,120,60,72,64,96,40,132,64,88,48,140,48,144,72,80,72,120,48,156,64,108,80,164,48]
private noncomputable def pins : Array (Option S) := #[]
private noncomputable def free (_s : S) : Bool := true
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0
private noncomputable def W (i : I) := weights[i.val]?.getD 0
private noncomputable def R (s : S) := rs[ix s]?.getD 0
private noncomputable def more (i : I) (s : S) : Bool := (i != 119 || !([0,12,156,168] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[6],#[7],#[8],#[9],#[10],#[11],#[12],#[13],#[],#[14],#[15],#[],#[16],#[17],#[],#[],#[18],#[],#[0],#[19],#[1],#[],#[2],#[20],#[3],#[21],#[4],#[22],#[5],#[23],#[],#[24],#[6],#[25],#[7],#[26],#[8],#[27],#[9],#[28],#[10],#[29],#[11],#[0,30],#[12],#[31],#[1,13],#[32],#[],#[2,33],#[14],#[34],#[3,15],#[],#[],#[4],#[16],#[],#[5,17],#[],#[],#[],#[],#[],#[6,18],#[],#[],#[7],#[0],#[],#[8,19],#[],#[1],#[9],#[],#[],#[2,10],#[],#[20],#[11],#[3],#[],#[12,21],#[],#[4],#[13],#[22],#[],#[5],#[],#[23],#[14],#[],#[0],#[15,24],#[],#[6],#[],#[1,25],#[],#[7,16],#[],#[26],#[2,17],#[8],#[],#[27],#[],#[3,9],#[],#[28],#[],#[10,18],#[4],#[29],#[],#[11],#[],#[0,5,30],#[],#[12],#[19],#[31],#[],#[1,13],#[],#[32],#[],#[6],#[],#[2,33],#[],#[14],#[7,20],#[34],#[],#[3,15],#[]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def SparseThirteenBand0 : Bundle 13 := ⟨⟨25,80,(-72),(-72),#[49,99,149,24,74,124],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],⟨#[(12, 85649236408410889171762948386356965695434329856),(14, 5352066511301814952167059554880475368981295269031720928),(12, 71378066974049784551243279878047655459722366080),(15, 966820785038385549938498814024388683042850535955759104),(14, 4454087021538427242642431949675429980613163721273912960),(15, 966820967731665572747372319515629169376489513154510848)],#[(1, 0),(12, 85649236408410889171762948386356965695434329856),(12, 1910070958030255806722716396052105511958842052152103091372617874839747577570925478788992768),(17, 1410855554953070110276649413077498280100902778588574972247400626184856329070065061873196612092571328866636801204582675083638182017162111304627098619190669347834720269618300180863385600),(17, 68921399757305500075527880682939471532749296324182043088535709518572687572816378141166946737982869166854733215376903145117690506670235747157106982356484485616101768170896448618867549816666100739848225616944933782987173140731849099017697399668736),(17, 1772038709337544757051086329523721765730979842257200490624563777880626235338976761516973369157972554898239338808122968927235587606930774058832123587848950033712211271900265693332463483767028127628220087450571442024835215727651699533208949921421448419652442561753587423589547623685117098737349534443211063296),(1, 0)],74464⟩,⟨#[(12, 85649236408410889171762948386356965695434329856),(14, 5352066511301814952167059554880475368981295269031720928),(12, 71378066974049784551243279878047655459722366080),(15, 966820785038385549938498814024388683042850535955759104),(14, 4454087021538427242642431949675429980613163721273912960),(15, 966820967731665572747372319515629169376489513154510848)],#[(1, 0),(12, 85649236408410889171762948386356965695434329856),(12, 1910070958030255806722716396052105511958842052152103091372617874839747577570925478788992768),(17, 1410855554953070110276649413077498280100902778588574972247400626184856329070065061873196612092571328866636801204582675083638182017162111304627098619190669347834720269618300180863385600),(17, 68921399757305500075527880682939471532749296324182043088535709518572687572816378141166946737982869166854733215376903145117690506670235747157106982356484485616101768170896448618867549816666100739848225616944933782987173140731849099017697399668736),(17, 1772038709337544757051086329523721765730979842257200490624563777880626235338976761516973369157972554898239338808122968927235587606930774058832123587848950033712211271900265693332463483767028127628220087450571442024835215727651699533208949921421448419652442561753587423589547623685117098737349534443211063296),(1, 0)],74464⟩⟩,#[⟨50,3,80,(-36),(-36),∅⟩,⟨25,6,80,(-72),(-72),∅⟩],⟨#[(1, 0),(12, 85649236408410889171762948386356965695434329856),(15, 42613188265567336676714933610430189138250007814071700697477204777614264761782717138046908956738013625521649239776),(13, 5366130583875729471627950284345945862383807966781692584457735230949890628531263231599772696042553608038273229681693003438511178022238339132300160),(17, 68921399757305500075527880682939471532749296324182043088535709518572687572816378141166946737982869166854733215376903145117690506670235747157106982356484485616101768170896448618867549816666100739848225616944933782987173140731849099017697399668736),(18, 154202980834306844996327013578399229179041729104566957576612433421865447354624407481170463710019324807294375670244226105582308695540983306340471117647939563322376643576674427877211914428045769289930220752482042131136996319404992623861097885732193866789306450247954144977415296374744133870229223235904055556685113577795838118211200),(18, 107577207910705969836450060586008174395154105882477282034537868116730415506155690445661869393090204728825403047729733580972629427025742233611236347874437471413088646404802713148516718403704434935303052565598656741861118822812364770715410860434223527269482745487870183477206723453155915353727012170876847345693842419431890056223953280507323726950339661532919606617241301046056119525324095488)],#[0,0,14304,(-96640),0,11904,144896]⟩,⟨#[(1, 0),(12, 85649236408410889171762948386356965695434329856),(15, 42613188265567336676714933610430189138250007814071700697477204777614264761782717138046908956738013625521649239776),(13, 5366130583875729471627950284345945862383807966781692584457735230949890628531263231599772696042553608038273229681693003438511178022238339132300160),(17, 68921399757305500075527880682939471532749296324182043088535709518572687572816378141166946737982869166854733215376903145117690506670235747157106982356484485616101768170896448618867549816666100739848225616944933782987173140731849099017697399668736),(18, 154202980834306844996327013578399229179041729104566957576612433421865447354624407481170463710019324807294375670244226105582308695540983306340471117647939563322376643576674427877211914428045769289930220752482042131136996319404992623861097885732193866789306450247954144977415296374744133870229223235904055556685113577795838118211200),(18, 107577207910705969836450060586008174395154105882477282034537868116730415506155690445661869393090204728825403047729733580972629427025742233611236347874437471413088646404802713148516718403704434935303052565598656741861118822812364770715410860434223527269482745487870183477206723453155915353727012170876847345693842419431890056223953280507323726950339661532919606617241301046056119525324095488)],#[0,0,14304,(-96640),0,11904,144896]⟩⟩
private noncomputable def SparseThirteenBand1 : Bundle 13 := ⟨⟨26,48,(-72),(-72),#[51,103,155,25,77,129],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6],⟨#[(13, 456034184167204885192962399035549519228959526491008),(14, 3304628400163336030726852789133175944420479673039331968),(17, 1860256981691099085618126953234738242828265830728970807434532690592),(14, 214853586684595975930366193900935043371303179386880),(15, 26825629578293443261231187551488671623354123278072163615840),(14, 4657629622837853536183889865114610226093689840841797792)],#[(1, 0),(13, 456034184167204885192962399035549519228959526491008),(13, 38451710734182909793554362875882523294549546070077248083873405318238171932414676687728012700160512),(17, 1668129794137230187808542630296120049855939434031632338885743538940881409268012099005883792942384224121356047400609268045159665347235428566303564928098479388728401015634076074900455424),(17, 42889299663376523849571079721676540337620372145132065414583983786552725528319594402042413032926691811280776617076260499947553500672480275762307705954989700414330412783427032336620285707851843303797870156333726219653081642641710223532523392073728),(17, 1102727157131264659327500304189985575083205222542325916235587471282694244730448961168604261181403915642130999749271928489703062524383186918862350062930338592629621406644943442261199182707584738621641149407667338261246567203159722114679101632369532716649579773844708290807173104699923418213033806150001229824),(1, 0)],120800⟩,⟨#[(13, 456034184167204885192962399035549519228959526491008),(14, 3304628400163336030726852789133175944420479673039331968),(17, 1860256981691099085618126953234738242828265830728970807434532690592),(14, 214853586684595975930366193900935043371303179386880),(15, 26825629578293443261231187551488671623354123278072163615840),(14, 4657629622837853536183889865114610226093689840841797792)],#[(1, 0),(13, 456034184167204885192962399035549519228959526491008),(13, 38451710734182909793554362875882523294549546070077248083873405318238171932414676687728012700160512),(17, 1668129794137230187808542630296120049855939434031632338885743538940881409268012099005883792942384224121356047400609268045159665347235428566303564928098479388728401015634076074900455424),(17, 42889299663376523849571079721676540337620372145132065414583983786552725528319594402042413032926691811280776617076260499947553500672480275762307705954989700414330412783427032336620285707851843303797870156333726219653081642641710223532523392073728),(17, 1102727157131264659327500304189985575083205222542325916235587471282694244730448961168604261181403915642130999749271928489703062524383186918862350062930338592629621406644943442261199182707584738621641149407667338261246567203159722114679101632369532716649579773844708290807173104699923418213033806150001229824),(1, 0)],120800⟩⟩,#[⟨52,3,96,(-36),(-36),∅⟩,⟨26,6,48,(-72),(-72),∅⟩],⟨#[(1, 0),(13, 456034184167204885192962399035549519228959526491008),(14, 1935251286859939507075992324712554788932793055143670504682439162204668020711489664922566161483458842998272),(17, 1308054062638212354250437507440643480951223848464849765047522085779711248573789823988658532733543087856104487503613365788362166323055021019641713760942039462090443290318515531479051694845088),(17, 42889299663376523849571079721676540337620372145132065414583983786552725528319594402042413032926691811280776617076260499947553500672480275762307705954989700414330412783427032336620285707851843303797870156333726219653081642641710223532523392073728),(18, 226743839311965143358477438755656043356947079959490640298470851577972025687523095104997043457831708543537654471492934197140368169107404346614929163114646530261861074703251676868897967568497753021115900329581184927320415247951409995597312804367666574344526093244275850035780369454946369159907832496626132882858597401908967234356320),(18, 16981550029859250812079776533374018099479583891723616855244931942967354916828346721766099205415119565347512272105653634231465173303189128674470628021847823056009466464205397583764890463633312355946775082197128480749113538599843393181515704590687605031045863652704613766600573016292939622459474167405371226357733776118286548541730010419814846905964284322952574739228718511665895817101404627021984)],#[0,0,9216,(-47456),0,17504,141536]⟩,⟨#[(1, 0),(13, 456034184167204885192962399035549519228959526491008),(14, 1935251286859939507075992324712554788932793055143670504682439162204668020711489664922566161483458842998272),(17, 1308054062638212354250437507440643480951223848464849765047522085779711248573789823988658532733543087856104487503613365788362166323055021019641713760942039462090443290318515531479051694845088),(17, 42889299663376523849571079721676540337620372145132065414583983786552725528319594402042413032926691811280776617076260499947553500672480275762307705954989700414330412783427032336620285707851843303797870156333726219653081642641710223532523392073728),(18, 226743839311965143358477438755656043356947079959490640298470851577972025687523095104997043457831708543537654471492934197140368169107404346614929163114646530261861074703251676868897967568497753021115900329581184927320415247951409995597312804367666574344526093244275850035780369454946369159907832496626132882858597401908967234356320),(18, 16981550029859250812079776533374018099479583891723616855244931942967354916828346721766099205415119565347512272105653634231465173303189128674470628021847823056009466464205397583764890463633312355946775082197128480749113538599843393181515704590687605031045863652704613766600573016292939622459474167405371226357733776118286548541730010419814846905964284322952574739228718511665895817101404627021984)],#[0,0,9216,(-47456),0,17504,141536]⟩⟩
private noncomputable def SparseThirteenBand2 : Bundle 13 := ⟨⟨27,72,(-72),(-72),#[53,107,161,26,80,134],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6],⟨#[(14, 4489981498406212114484257268247409425123692536995524320),(14, 3277673741295352248196996492701523632071244486842655288),(15, 34230800687476007316258895341384680477389904087755726542656),(13, 77794147169820601909646966445795832600757534720),(13, 675296902642337787239017290965993911845812728765664),(14, 4082892639868843296652152448764607925464152961842686624)],#[(1, 0),(14, 4489981498406212114484257268247409425123692536995524320),(14, 1226325525372887581453540820808466778248898341885662837246369740900772181847933979817757239111592910922296),(17, 1161881265002194490482297688045333002197162891432251649451161037274273313049595681757622781181919999293462219333365827083368983190618391826674123609023259208012612162366151886190411776),(17, 29873139322300608307414205102419889551110773219189544916335827993430214308146687219644838874026901687802477094033553134280416916786297354428438256217965906731820824406572209155279322071935928096845113800347727301756419537971991979587252168687616),(17, 768068545255265242846598251443440390211253295303111819615178197153463813300010535042706062699329650926210231174366836923814679706861096618723238413828538826457139076197990765026174875881912909910164196610163970867650472296012684075793544793190818497416911173407000812817313549962034292702164330348787269632),(1, 0)],62296⟩,⟨#[(14, 4489981498406212114484257268247409425123692536995524320),(14, 3277673741295352248196996492701523632071244486842655288),(15, 34230800687476007316258895341384680477389904087755726542656),(13, 77794147169820601909646966445795832600757534720),(13, 675296902642337787239017290965993911845812728765664),(14, 4082892639868843296652152448764607925464152961842686624)],#[(1, 0),(14, 4489981498406212114484257268247409425123692536995524320),(14, 1226325525372887581453540820808466778248898341885662837246369740900772181847933979817757239111592910922296),(17, 1161881265002194490482297688045333002197162891432251649451161037274273313049595681757622781181919999293462219333365827083368983190618391826674123609023259208012612162366151886190411776),(17, 29873139322300608307414205102419889551110773219189544916335827993430214308146687219644838874026901687802477094033553134280416916786297354428438256217965906731820824406572209155279322071935928096845113800347727301756419537971991979587252168687616),(17, 768068545255265242846598251443440390211253295303111819615178197153463813300010535042706062699329650926210231174366836923814679706861096618723238413828538826457139076197990765026174875881912909910164196610163970867650472296012684075793544793190818497416911173407000812817313549962034292702164330348787269632),(1, 0)],62296⟩⟩,#[⟨54,3,72,(-36),(-36),∅⟩,⟨27,6,72,(-72),(-72),∅⟩],⟨#[(1, 0),(14, 4489981498406212114484257268247409425123692536995524320),(15, 48757151693109433341988173216081785590041643761068873053592089335088589861207905110436728075788410791769969283352),(15, 111921871246755386783176869588049403265217151127355831783599425720066727516753382482727344370617782959942621859699069819500133493875214192005475163598092942758151747960),(17, 29873139322300608307414205102419889551110773219189544916335827993430214308146687219644838874026901687802477094033553134280416916786297354428438256217965906731820824406572209155279322071935928096845113800347727301756419537971991979587252168687616),(17, 83054824551348578230618647778375010855582184386767860184597565678673443602963252896798433382081051668066274164436730979824346176384858767933697209509938761001877555529006797630613610924663645479010183861485918056437677149453977530318438219419784425529587599324063703257824214372224779343113184796449321812761824),(17, 3152282159900714341420818432953288724721767265142645631782340874127611184056302738992576594915497875121612082703246805570484158536952727122673622339934342492772824770608763785644512215567608058864927518164232372194424765222180722371776147683667724454208678369435348257462804585045558150762507239276752199617051909283741698312080180924976008097431363368152282884366183443104)],#[0,0,12000,(-62216),0,7392,105120]⟩,⟨#[(1, 0),(14, 4489981498406212114484257268247409425123692536995524320),(15, 48757151693109433341988173216081785590041643761068873053592089335088589861207905110436728075788410791769969283352),(15, 111921871246755386783176869588049403265217151127355831783599425720066727516753382482727344370617782959942621859699069819500133493875214192005475163598092942758151747960),(17, 29873139322300608307414205102419889551110773219189544916335827993430214308146687219644838874026901687802477094033553134280416916786297354428438256217965906731820824406572209155279322071935928096845113800347727301756419537971991979587252168687616),(17, 83054824551348578230618647778375010855582184386767860184597565678673443602963252896798433382081051668066274164436730979824346176384858767933697209509938761001877555529006797630613610924663645479010183861485918056437677149453977530318438219419784425529587599324063703257824214372224779343113184796449321812761824),(17, 3152282159900714341420818432953288724721767265142645631782340874127611184056302738992576594915497875121612082703246805570484158536952727122673622339934342492772824770608763785644512215567608058864927518164232372194424765222180722371776147683667724454208678369435348257462804585045558150762507239276752199617051909283741698312080180924976008097431363368152282884366183443104)],#[0,0,12000,(-62216),0,7392,105120]⟩⟩
private noncomputable def SparseThirteenBand3 : Bundle 13 := ⟨⟨28,48,(-72),(-72),#[55,111,167,27,83,139],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6],⟨#[(15, 33593174782191992703404557318895189689404448210277264020896),(16, 233210129544521530153101967613642160832081131601996238427296032),(18, 21322012817198105177095850012696044306628723133224572528401563774555872),(11, 5227758210941641044962054841277107525125056),(17, 2065945534691835300103581947490729668278292438677997895094366190048),(17, 2042908709420213076808499126207995480996355022307764879166038685280)],#[(1, 0),(15, 33593174782191992703404557318895189689404448210277264020896),(15, 44567070187444105974494075658819119044888493621004846739367245477034786637392200565581135854012497757769802205728),(17, 1319566085799208868670718249545364464640380932502415137567786667476304151972112877175862664248748929956542216206744909839349960157209818051460475123085271154586434689603795665886904320),(17, 33927375122954746565218277768338838342633982337675486072924227139959845943135923212783232372068205640065128020121775060599498463815609125812663428408193228674334810129890645625046480036101405944788877282367041280752404048434249424724878193328128),(17, 872307037230752322840594200717829575572843452863669900286837498854614052580614577436083423332530887427570405722973425167797391981924937556219408763939321807849505297999572230882611949414667446037363050516666450425580979619602983104122863250518068357226716767674719053116599433122865327759960962493283565568),(1, 0)],409632⟩,⟨#[(15, 33593174782191992703404557318895189689404448210277264020896),(16, 233210129544521530153101967613642160832081131601996238427296032),(18, 21322012817198105177095850012696044306628723133224572528401563774555872),(11, 5227758210941641044962054841277107525125056),(17, 2065945534691835300103581947490729668278292438677997895094366190048),(17, 2042908709420213076808499126207995480996355022307764879166038685280)],#[(1, 0),(15, 33593174782191992703404557318895189689404448210277264020896),(15, 44567070187444105974494075658819119044888493621004846739367245477034786637392200565581135854012497757769802205728),(17, 1319566085799208868670718249545364464640380932502415137567786667476304151972112877175862664248748929956542216206744909839349960157209818051460475123085271154586434689603795665886904320),(17, 33927375122954746565218277768338838342633982337675486072924227139959845943135923212783232372068205640065128020121775060599498463815609125812663428408193228674334810129890645625046480036101405944788877282367041280752404048434249424724878193328128),(17, 872307037230752322840594200717829575572843452863669900286837498854614052580614577436083423332530887427570405722973425167797391981924937556219408763939321807849505297999572230882611949414667446037363050516666450425580979619602983104122863250518068357226716767674719053116599433122865327759960962493283565568),(1, 0)],409632⟩⟩,#[⟨56,3,96,(-36),(-36),∅⟩,⟨28,6,48,(-72),(-72),∅⟩],⟨#[(1, 0),(15, 33593174782191992703404557318895189689404448210277264020896),(16, 2327588863793407345840281469818707923319407185027551005341078330070321159575924859913216315020167829980845431804617877184),(18, 258639525782432173638733579907088535995284508806568266641206987193412157554579015464419555068407897727607498639711591185800222833748286818712168755936148752527487322281535146230364546153273196722479360),(17, 419552322164755486065347139165345986847328139628648856880336975225737993661795429610931239568123580598346081391728184294937932948682253579881009846632961396236088016488915336978927290470237131766516363182849203909495587592037662687000457658476004288),(18, 1040863728320972034859916335323046174907869220945744587090514714314858018092255642418154547995226760127150082924277347178518126133941919178740196415030754621077051730618429283929193419323497559409733862576791054523242659580706015012721388206578920765777327108472748640935131047819017763176238095512976908765642211255236872330361312),(18, 108393426995585993312851368028886097001310874957530721957195096662136819180719255897393786234618386568454219037945708701227360176271880765849121227156069460790189534997526986289809033581949382389809874141870220130770152198473384075690294963864566618369261120491269282740267991951341162064308334408404874295863543833474757246322315505112359052612732027929023216279690581112133089783951018141234784)],#[0,0,40096,97024,960,80352,191200]⟩,⟨#[(1, 0),(15, 33593174782191992703404557318895189689404448210277264020896),(16, 2327588863793407345840281469818707923319407185027551005341078330070321159575924859913216315020167829980845431804617877184),(18, 258639525782432173638733579907088535995284508806568266641206987193412157554579015464419555068407897727607498639711591185800222833748286818712168755936148752527487322281535146230364546153273196722479360),(17, 419552322164755486065347139165345986847328139628648856880336975225737993661795429610931239568123580598346081391728184294937932948682253579881009846632961396236088016488915336978927290470237131766516363182849203909495587592037662687000457658476004288),(18, 1040863728320972034859916335323046174907869220945744587090514714314858018092255642418154547995226760127150082924277347178518126133941919178740196415030754621077051730618429283929193419323497559409733862576791054523242659580706015012721388206578920765777327108472748640935131047819017763176238095512976908765642211255236872330361312),(18, 108393426995585993312851368028886097001310874957530721957195096662136819180719255897393786234618386568454219037945708701227360176271880765849121227156069460790189534997526986289809033581949382389809874141870220130770152198473384075690294963864566618369261120491269282740267991951341162064308334408404874295863543833474757246322315505112359052612732027929023216279690581112133089783951018141234784)],#[0,0,40096,97024,960,80352,191200]⟩⟩
private noncomputable def SparseThirteenBand4 : Bundle 13 := ⟨⟨29,112,(-60),(-60),#[57,115,28,86,144],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],⟨#[(15, 736339327608693032058087505766826012903326209605107712),(12, 14986376033295562611734431191860001123336192),(16, 3868103490228048457085906033755998456200180755627841159168),(15, 966820785038385549938498814024388683042850535955759104),(15, 802190572290773846940904463804693271571865339353366528)],#[(1, 0),(15, 736339327608693032058087505766826012903326209605107712),(17, 131373432748874807669040758257833806000918311583224836155361109980184977274552896219181405130357458629996776527018250469376),(18, 179932380968816103379507942481146166428853551051042476546227752655126619233172883147288087922013937579626103140395980959728844687825342442443581434391163159795821525186055117983744766049007960064),(18, 18949091385226885802377082038695933968398619690229755208706235849936987594103608071019858274978527088437747823899341526188767836421145855893260734182559561472937544509694904315077775846724447717391199538961441782127147216830769993196802285545924168806249267200),(1, 0)],119680⟩,⟨#[(15, 736339327608693032058087505766826012903326209605107712),(12, 14986376033295562611734431191860001123336192),(16, 3868103490228048457085906033755998456200180755627841159168),(15, 966820785038385549938498814024388683042850535955759104),(15, 802190572290773846940904463804693271571865339353366528)],#[(1, 0),(15, 736339327608693032058087505766826012903326209605107712),(17, 131373432748874807669040758257833806000918311583224836155361109980184977274552896219181405130357458629996776527018250469376),(18, 179932380968816103379507942481146166428853551051042476546227752655126619233172883147288087922013937579626103140395980959728844687825342442443581434391163159795821525186055117983744766049007960064),(18, 18949091385226885802377082038695933968398619690229755208706235849936987594103608071019858274978527088437747823899341526188767836421145855893260734182559561472937544509694904315077775846724447717391199538961441782127147216830769993196802285545924168806249267200),(1, 0)],119680⟩⟩,#[⟨58,2,112,(-24),(-24),∅⟩,⟨29,5,112,(-60),(-60),∅⟩],⟨#[(1, 0),(15, 736339327608693032058087505766826012903326209605107712),(15, 1128441775721064077456439779421642579678503756275787327462655372864068878484289033310602006874894285246824448),(18, 179932380968816103379507942481146166428853551051042476546227752655126619233172883147288087922013937579626103140395980959728844687825342442443581434391163159795821525186055117983744766049007960064),(18, 18949091385226885802377082038695933968398619690229755208706235849936987594103608071019858274978527088437747823899341526188767836421145855893260734182559561472937544509694904315077775846724447717391199538961441782127147216830769993196802285545924168806249267200),(18, 1995572238815158125632797221317372352884273599592163189039701177953672246586986438362485804132786364555292264327853403894943289635146318234144247489250439986906151860960859217639280336524194343487503047393980021847080158919480349984981155569888258130753344322667967344043344220900298806886269782237542245173466315307272372224)],#[0,0,(-64512),0,0,184192]⟩,⟨#[(1, 0),(15, 736339327608693032058087505766826012903326209605107712),(15, 1128441775721064077456439779421642579678503756275787327462655372864068878484289033310602006874894285246824448),(18, 179932380968816103379507942481146166428853551051042476546227752655126619233172883147288087922013937579626103140395980959728844687825342442443581434391163159795821525186055117983744766049007960064),(18, 18949091385226885802377082038695933968398619690229755208706235849936987594103608071019858274978527088437747823899341526188767836421145855893260734182559561472937544509694904315077775846724447717391199538961441782127147216830769993196802285545924168806249267200),(18, 1995572238815158125632797221317372352884273599592163189039701177953672246586986438362485804132786364555292264327853403894943289635146318234144247489250439986906151860960859217639280336524194343487503047393980021847080158919480349984981155569888258130753344322667967344043344220900298806886269782237542245173466315307272372224)],#[0,0,(-64512),0,0,184192]⟩⟩
private noncomputable def SparseThirteenBand5 : Bundle 13 := ⟨⟨30,32,(-60),(-60),#[59,119,29,89,149],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],⟨#[(16, 405155448846551831442957101345619643534914859584004493710261280),(16, 367391828558596026457454593793424324156621350726476079833343136),(14, 3556080124048176819597879256849128270847031745442489632),(16, 362972632488303834820365929041723396025307559493009211494818272),(16, 398325808906184458993393590969217829455085603170316705115207648)],#[(1, 0),(16, 405155448846551831442957101345619643534914859584004493710261280),(16, 1052841287682317067583576825888246945906850463522605388862851289815344401337464684255927853049871876919891562678808766560),(16, 22704821351706130316228778405775128757006651961911832517629034969135871006212435171330438900936717956298084678741713178378656665005134675928039328961726049835921604941447168),(16, 142520473508439113481497392267677592236176516410107914718170706067848846997715608720971361282617892760424267637795545251878676041983441921174367200556934543911813388698992177233753798256472291295493952649508322502545080210218287104),(1, 0)],251952⟩,⟨#[(16, 405155448846551831442957101345619643534914859584004493710261280),(16, 367391828558596026457454593793424324156621350726476079833343136),(14, 3556080124048176819597879256849128270847031745442489632),(16, 362972632488303834820365929041723396025307559493009211494818272),(16, 398325808906184458993393590969217829455085603170316705115207648)],#[(1, 0),(16, 405155448846551831442957101345619643534914859584004493710261280),(16, 1052841287682317067583576825888246945906850463522605388862851289815344401337464684255927853049871876919891562678808766560),(16, 22704821351706130316228778405775128757006651961911832517629034969135871006212435171330438900936717956298084678741713178378656665005134675928039328961726049835921604941447168),(16, 142520473508439113481497392267677592236176516410107914718170706067848846997715608720971361282617892760424267637795545251878676041983441921174367200556934543911813388698992177233753798256472291295493952649508322502545080210218287104),(1, 0)],251952⟩⟩,#[⟨60,2,64,(-24),(-24),∅⟩,⟨30,5,32,(-60),(-60),∅⟩],⟨#[(1, 0),(16, 405155448846551831442957101345619643534914859584004493710261280),(17, 81358101549575904807699549195939015116746952225662294389230253919609683951155119847681988365662343804818011392392386348390146240),(17, 615683642265211755677656574925078732658572080952281323935255045829037750098238925725671390418732662775990850731379869799030733846170101856090985146042089284863551954753762544397095461227904),(17, 25269011370509310899815079007379364881506906711160529032333825660689321435419251446434897797239693371301137566244207154717159203833717642051481076095384859651966789519245873573582956037755441474977702894103982084215703935705855847793778804424697766368),(17, 712971052523105625674050861796059266170880645166384272101370822221211646886810960934473179556319008203119785993553618869155758665451693387415210121058862443100486206776413857296512972813798751366590439117414754980130135641023038606019965989223857242267037667965468702079591786269068061616262434842819388938188768)],#[0,0,59488,36224,57824,98416]⟩,⟨#[(1, 0),(16, 405155448846551831442957101345619643534914859584004493710261280),(17, 81358101549575904807699549195939015116746952225662294389230253919609683951155119847681988365662343804818011392392386348390146240),(17, 615683642265211755677656574925078732658572080952281323935255045829037750098238925725671390418732662775990850731379869799030733846170101856090985146042089284863551954753762544397095461227904),(17, 25269011370509310899815079007379364881506906711160529032333825660689321435419251446434897797239693371301137566244207154717159203833717642051481076095384859651966789519245873573582956037755441474977702894103982084215703935705855847793778804424697766368),(17, 712971052523105625674050861796059266170880645166384272101370822221211646886810960934473179556319008203119785993553618869155758665451693387415210121058862443100486206776413857296512972813798751366590439117414754980130135641023038606019965989223857242267037667965468702079591786269068061616262434842819388938188768)],#[0,0,59488,36224,57824,98416]⟩⟩
private noncomputable def SparseThirteenBand6 : Bundle 13 := ⟨⟨32,64,(-60),(-60),#[63,127,31,95,159],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[(12, 47109629885726391370489905815092554354736498752),(12, 47109629885726391370489905815092554354736498752),(13, 415109286222535497086820042051119034834307801682368),(16, 247672939751510073852443591412588693488970302894109135990725152),(16, 260930521899295723960756348788183175082445240286856277827560032)],#[(1, 0),(12, 47109629885726391370489905815092554354736498752),(17, 58424262957333150656058752247167369746002420089320814535241011694920882096376968700353604911109760400591020169916172992512),(17, 1502146733662878472532162077376310064198251877543670059392342330622754331424665137498010846739870355073141030901104356048011449858662761119462291142383614789936821607420280332374507520),(17, 38621707750116100552261559926114010848103429615806609708428654157489412289467429442007101157911903547003638413939839034020285934288326699457620590704836907381829247636610663717878745619312270015044375520707536606867692509585036019081423404138496),(1, 0)],86400⟩,⟨#[(12, 47109629885726391370489905815092554354736498752),(12, 47109629885726391370489905815092554354736498752),(13, 415109286222535497086820042051119034834307801682368),(16, 247672939751510073852443591412588693488970302894109135990725152),(16, 260930521899295723960756348788183175082445240286856277827560032)],#[(1, 0),(12, 47109629885726391370489905815092554354736498752),(17, 58424262957333150656058752247167369746002420089320814535241011694920882096376968700353604911109760400591020169916172992512),(17, 1502146733662878472532162077376310064198251877543670059392342330622754331424665137498010846739870355073141030901104356048011449858662761119462291142383614789936821607420280332374507520),(17, 38621707750116100552261559926114010848103429615806609708428654157489412289467429442007101157911903547003638413939839034020285934288326699457620590704836907381829247636610663717878745619312270015044375520707536606867692509585036019081423404138496),(1, 0)],86400⟩⟩,#[⟨64,2,128,(-24),(-24),∅⟩,⟨32,5,64,(-60),(-60),∅⟩],⟨#[(1, 0),(12, 47109629885726391370489905815092554354736498752),(13, 35247893258583416522234139442610182713735433248216405341661636065298449082525321658109143964717184),(17, 77233804641940425940935620870849884165401006168638248524470996732996878274196634752113213845092437189051524868464220383377269819481778408995016299143944778730293085372673925136451402469824),(17, 17242244647561647153302489210039367447180152385493005361913960924696536679243818737994670562500545071243764272076815309405992425089912088924738061850297841480512084146245718454962440106742881660089506748334317702820236593918866873820381698693022128672),(17, 467045232705062193686701372888823579771255438536772329066209690639451986808291752430099337896072427992503283213466760442129267987713718889985768042931373405632597422928311187941889671545958680861620228983189922933267720426883931313223709895908491578944426408433522285023813166262304814163558479839044817729397344)],#[0,0,(-69504),4544,39456,111904]⟩,⟨#[(1, 0),(12, 47109629885726391370489905815092554354736498752),(13, 35247893258583416522234139442610182713735433248216405341661636065298449082525321658109143964717184),(17, 77233804641940425940935620870849884165401006168638248524470996732996878274196634752113213845092437189051524868464220383377269819481778408995016299143944778730293085372673925136451402469824),(17, 17242244647561647153302489210039367447180152385493005361913960924696536679243818737994670562500545071243764272076815309405992425089912088924738061850297841480512084146245718454962440106742881660089506748334317702820236593918866873820381698693022128672),(17, 467045232705062193686701372888823579771255438536772329066209690639451986808291752430099337896072427992503283213466760442129267987713718889985768042931373405632597422928311187941889671545958680861620228983189922933267720426883931313223709895908491578944426408433522285023813166262304814163558479839044817729397344)],#[0,0,(-69504),4544,39456,111904]⟩⟩
private noncomputable def SparseThirteenBand7 : Bundle 13 := ⟨⟨33,80,(-60),(-60),#[65,131,32,98,164],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5],⟨#[(14, 4274501353428766876713494863976718731251991483366517920),(14, 3520150932245612122466281792894672258205016313373402304),(12, 20214283148754138067164149142895050986356736),(12, 46395134023272824875356298065477776711950927904),(15, 43842922898024748499763505223761604800794678351077807779776)],#[(1, 0),(14, 4274501353428766876713494863976718731251991483366517920),(16, 4809944382444809056414331513535918914945859113468242139242983863653383832954151448951929224454599747651019554684928),(16, 30192510230157727437573547461084207754054267444320523440518925156930522507100552130454876495674263285808521842131840021736813488242956450023288591913074842417474963349962752),(16, 189521458361403183139967295324438594281614671648807744513850394053682345689231871709801757933626853182199561581858444226467342719135115488928073088216032994707418950579905706687892935719921731207942897680219684862530552072060796928),(1, 0)],54848⟩,⟨#[(14, 4274501353428766876713494863976718731251991483366517920),(14, 3520150932245612122466281792894672258205016313373402304),(12, 20214283148754138067164149142895050986356736),(12, 46395134023272824875356298065477776711950927904),(15, 43842922898024748499763505223761604800794678351077807779776)],#[(1, 0),(14, 4274501353428766876713494863976718731251991483366517920),(16, 4809944382444809056414331513535918914945859113468242139242983863653383832954151448951929224454599747651019554684928),(16, 30192510230157727437573547461084207754054267444320523440518925156930522507100552130454876495674263285808521842131840021736813488242956450023288591913074842417474963349962752),(16, 189521458361403183139967295324438594281614671648807744513850394053682345689231871709801757933626853182199561581858444226467342719135115488928073088216032994707418950579905706687892935719921731207942897680219684862530552072060796928),(1, 0)],54848⟩⟩,#[⟨66,2,80,(-24),(-24),∅⟩,⟨33,5,80,(-60),(-60),∅⟩],⟨#[(1, 0),(14, 4274501353428766876713494863976718731251991483366517920),(15, 48926378067482144699780012619073382030948897266453411750342252418476999842923276197478691468679128565062220927328),(16, 30192510230157727437573547461084207754054267444320523440518925156930522507100552130454876495674263285808521842131840021736813488242956450023288591913074842417474963349962752),(16, 3229476428451572090751018522147348857905119893407293036688231587134369124313021846428318188025849781644414074917525073342685217523903321122843792597125228347771827668003529205670001334288234855957840226464195168823516811649749843183648),(17, 321430670604267508801384492301500594708954156118401434868171119824355451467057309778429503559904148845411814706195031314135372134213523536518244838491683931355649963750705029562566242119308846343544425260878582331770962054851786918606010672699921389692450791130502796496758010239159298053243049002994243379163072)],#[0,0,(-25248),0,2080,78016]⟩,⟨#[(1, 0),(14, 4274501353428766876713494863976718731251991483366517920),(15, 48926378067482144699780012619073382030948897266453411750342252418476999842923276197478691468679128565062220927328),(16, 30192510230157727437573547461084207754054267444320523440518925156930522507100552130454876495674263285808521842131840021736813488242956450023288591913074842417474963349962752),(16, 3229476428451572090751018522147348857905119893407293036688231587134369124313021846428318188025849781644414074917525073342685217523903321122843792597125228347771827668003529205670001334288234855957840226464195168823516811649749843183648),(17, 321430670604267508801384492301500594708954156118401434868171119824355451467057309778429503559904148845411814706195031314135372134213523536518244838491683931355649963750705029562566242119308846343544425260878582331770962054851786918606010672699921389692450791130502796496758010239159298053243049002994243379163072)],#[0,0,(-25248),0,2080,78016]⟩⟩
private noncomputable def SparseThirteenBand8 : Bundle 13 := ⟨⟨34,64,(-48),(-48),#[67,135,33,101],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 1743777073052701109369231804534348890374464),(13, 456041325109832941540078929237026809991056183006080),(14, 274779435857706212852907710194001687692838361366528),(13, 564205649925852152446415400603656963030439256397856)],#[(1, 0),(11, 1743777073052701109369231804534348890374464),(17, 60683738988873549204699605145634136423064161452124718631232114291893134797099767177126331847003877893558963341583349448704),(17, 1560241661195236424977034920866155658397730029260230814991992170614549710432344362258797013748362088535611677755874849781446421575570767900592911684010440140614797574965216899294560256),(1, 0)],23264⟩,⟨#[(11, 1743777073052701109369231804534348890374464),(13, 456041325109832941540078929237026809991056183006080),(14, 274779435857706212852907710194001687692838361366528),(13, 564205649925852152446415400603656963030439256397856)],#[(1, 0),(11, 1743777073052701109369231804534348890374464),(17, 60683738988873549204699605145634136423064161452124718631232114291893134797099767177126331847003877893558963341583349448704),(17, 1560241661195236424977034920866155658397730029260230814991992170614549710432344362258797013748362088535611677755874849781446421575570767900592911684010440140614797574965216899294560256),(1, 0)],23264⟩⟩,#[⟨68,2,128,(-24),(-24),∅⟩,⟨34,4,64,(-48),(-48),∅⟩],⟨#[(1, 0),(11, 1743777073052701109369231804534348890374464),(13, 44327402764054544935071676906045095146395009826130709813302766058261194957746358971470244237284544),(17, 1560241661195236424977034920866155658397730029260230814991992170614549710432344362258797013748362088535611677755874849781446421575570767900592911684010440140614797574965216899294560256),(17, 2698941788533573751025613533478397168523321798267199398305890365928073109321176027837458775741187591151519100751000309950375784642267049195964585658356484308618961926933265057264065082733930461050528787398236062201603828161611397406510632444287260704)],#[0,0,(-68416),0,91680]⟩,⟨#[(1, 0),(11, 1743777073052701109369231804534348890374464),(13, 44327402764054544935071676906045095146395009826130709813302766058261194957746358971470244237284544),(17, 1560241661195236424977034920866155658397730029260230814991992170614549710432344362258797013748362088535611677755874849781446421575570767900592911684010440140614797574965216899294560256),(17, 2698941788533573751025613533478397168523321798267199398305890365928073109321176027837458775741187591151519100751000309950375784642267049195964585658356484308618961926933265057264065082733930461050528787398236062201603828161611397406510632444287260704)],#[0,0,(-68416),0,91680]⟩⟩
private noncomputable def SparseThirteenBand9 : Bundle 13 := ⟨⟨35,96,(-48),(-48),#[69,139,34,104],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(15, 29081522879884410964513964045154131269726661906164444318240),(14, 3292663086570693158819212109737992771428280265761890912),(11, 2681531279458635345637656557089118453760),(15, 39870602785922022066420820486525549448258692433752802485664)],#[(1, 0),(15, 29081522879884410964513964045154131269726661906164444318240),(16, 5310187475519418854232841735226347512500092827753816832731933961849745874054877786496870858264038113609227941445632),(16, 33332587017811561465241774181330006921610154863231875690963871396510803913160227904042386733414357753678018808315092560857739062602601826547955565292962522661936562092113920),(1, 0)],54416⟩,⟨#[(15, 29081522879884410964513964045154131269726661906164444318240),(14, 3292663086570693158819212109737992771428280265761890912),(11, 2681531279458635345637656557089118453760),(15, 39870602785922022066420820486525549448258692433752802485664)],#[(1, 0),(15, 29081522879884410964513964045154131269726661906164444318240),(16, 5310187475519418854232841735226347512500092827753816832731933961849745874054877786496870858264038113609227941445632),(16, 33332587017811561465241774181330006921610154863231875690963871396510803913160227904042386733414357753678018808315092560857739062602601826547955565292962522661936562092113920),(1, 0)],54416⟩⟩,#[⟨70,2,96,(-24),(-24),∅⟩,⟨35,4,96,(-48),(-48),∅⟩],⟨#[(1, 0),(15, 29081522879884410964513964045154131269726661906164444318240),(15, 65235109595839613758849739636771803633057266002361141487653944660541731962649407984556628554366507194407230401664),(16, 33332587017811561465241774181330006921610154863231875690963871396510803913160227904042386733414357753678018808315092560857739062602601826547955565292962522661936562092113920),(17, 11368977945170788417317100665362245715433155488895738355461549096623669268609225893893208473913473080639502161651518267756235943043065041750149949248019474190690506271194491577241412042607599774245919686646096656957439055505680651407277298008262206880)],#[0,0,(-27520),0,81936]⟩,⟨#[(1, 0),(15, 29081522879884410964513964045154131269726661906164444318240),(15, 65235109595839613758849739636771803633057266002361141487653944660541731962649407984556628554366507194407230401664),(16, 33332587017811561465241774181330006921610154863231875690963871396510803913160227904042386733414357753678018808315092560857739062602601826547955565292962522661936562092113920),(17, 11368977945170788417317100665362245715433155488895738355461549096623669268609225893893208473913473080639502161651518267756235943043065041750149949248019474190690506271194491577241412042607599774245919686646096656957439055505680651407277298008262206880)],#[0,0,(-27520),0,81936]⟩⟩
private noncomputable def SparseThirteenBand10 : Bundle 13 := ⟨⟨36,48,(-48),(-48),#[71,143,35,107],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(16, 348309172650111333561827823169671128618141175918500348740819136),(16, 270572263571811350213740365215288916033549447870688049829554272),(14, 4430124605499857596838259715045685411818634304727297600),(16, 280414953723572934599460280536129191264248678501396038256995968)],#[(1, 0),(16, 348309172650111333561827823169671128618141175918500348740819136),(16, 5541071229221258502973770720041022199346566270290719897662853233247274193270439760418075485765832517214733751812096),(16, 34781867828845970105389631642063898405779579025617780301810444625784308041311188552608870658705573546155477118447262585377096340656140955549362045939406075575854630227148800),(1, 0)],155104⟩,⟨#[(16, 348309172650111333561827823169671128618141175918500348740819136),(16, 270572263571811350213740365215288916033549447870688049829554272),(14, 4430124605499857596838259715045685411818634304727297600),(16, 280414953723572934599460280536129191264248678501396038256995968)],#[(1, 0),(16, 348309172650111333561827823169671128618141175918500348740819136),(16, 5541071229221258502973770720041022199346566270290719897662853233247274193270439760418075485765832517214733751812096),(16, 34781867828845970105389631642063898405779579025617780301810444625784308041311188552608870658705573546155477118447262585377096340656140955549362045939406075575854630227148800),(1, 0)],155104⟩⟩,#[⟨72,2,96,(-24),(-24),∅⟩,⟨36,4,48,(-48),(-48),∅⟩],⟨#[(1, 0),(16, 348309172650111333561827823169671128618141175918500348740819136),(17, 65175329259979621702372991403008437339345396844367600731427847559751055951399904843305495111968221284204285758125457994544152864),(17, 201240293129071869612529894486182767642727697228370978936639478774954926695156661168625255017593328324302972278120136306895257791651062291394649282309041443359448033306811681628780702477888),(17, 19521620030876419269633947634427389360140305321983501040365033196786274500470678842404977659854928386824905787845744937048995489614502132341953954839436571778762532746160041859163580771182042495922799012551970369475964664240045385822994896143912054400)],#[0,0,43296,11840,99968]⟩,⟨#[(1, 0),(16, 348309172650111333561827823169671128618141175918500348740819136),(17, 65175329259979621702372991403008437339345396844367600731427847559751055951399904843305495111968221284204285758125457994544152864),(17, 201240293129071869612529894486182767642727697228370978936639478774954926695156661168625255017593328324302972278120136306895257791651062291394649282309041443359448033306811681628780702477888),(17, 19521620030876419269633947634427389360140305321983501040365033196786274500470678842404977659854928386824905787845744937048995489614502132341953954839436571778762532746160041859163580771182042495922799012551970369475964664240045385822994896143912054400)],#[0,0,43296,11840,99968]⟩⟩
private noncomputable def SparseThirteenBand11 : Bundle 13 := ⟨⟨37,144,(-48),(-48),#[73,147,36,110],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(14, 285010571778002043564474502987153070983617744732160),(12, 61386637417933606985010804412019998272814582464),(16, 3800671815669317375157966052430806688622769769336180572160),(15, 941377137583414790914917045917194811083355318331113472)],#[(1, 0),(14, 285010571778002043564474502987153070983617744732160),(17, 129759521650439739667155307636542327821972591776188988600707399036976187034674455334600395086261905900864960125726906908672),(18, 176795685639767357309405402038026458486831476256821592734560448043000345786949793581864420052643033292009167457313543582272952902611307747029560460463079151849932158045832418013757968414792482816),(1, 0)],95552⟩,⟨#[(14, 285010571778002043564474502987153070983617744732160),(12, 61386637417933606985010804412019998272814582464),(16, 3800671815669317375157966052430806688622769769336180572160),(15, 941377137583414790914917045917194811083355318331113472)],#[(1, 0),(14, 285010571778002043564474502987153070983617744732160),(17, 129759521650439739667155307636542327821972591776188988600707399036976187034674455334600395086261905900864960125726906908672),(18, 176795685639767357309405402038026458486831476256821592734560448043000345786949793581864420052643033292009167457313543582272952902611307747029560460463079151849932158045832418013757968414792482816),(1, 0)],95552⟩⟩,#[⟨74,2,144,(-24),(-24),∅⟩,⟨37,4,144,(-48),(-48),∅⟩],⟨#[(1, 0),(14, 285010571778002043564474502987153070983617744732160),(14, 385366245149909034438776063217570022472526211268688497774537258132004198431065043708526201983222604106432),(18, 176795685639767357309405402038026458486831476256821592734560448043000345786949793581864420052643033292009167457313543582272952902611307747029560460463079151849932158045832418013757968414792482816),(18, 18618758811858921776666125442873705755801156489365487748456816529789750880541932677264548509705886564087571054730298068849945185039840320860326637293753038438771951043363613983303490963644802886082669606094443354929752774610059562595375006007451334272067043328)],#[0,0,(-80192),0,175744]⟩,⟨#[(1, 0),(14, 285010571778002043564474502987153070983617744732160),(14, 385366245149909034438776063217570022472526211268688497774537258132004198431065043708526201983222604106432),(18, 176795685639767357309405402038026458486831476256821592734560448043000345786949793581864420052643033292009167457313543582272952902611307747029560460463079151849932158045832418013757968414792482816),(18, 18618758811858921776666125442873705755801156489365487748456816529789750880541932677264548509705886564087571054730298068849945185039840320860326637293753038438771951043363613983303490963644802886082669606094443354929752774610059562595375006007451334272067043328)],#[0,0,(-80192),0,175744]⟩⟩
private noncomputable def SparseThirteenBand12 : Bundle 13 := ⟨⟨38,72,(-48),(-48),#[75,151,37,113],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 2963689274900945893255311920593163804607008),(13, 517432958975847228034091920109739805758846879667744),(14, 253586413201171691355026745342840921710931874414592),(13, 529124971464655285931132784764133097724978786211488)],#[(1, 0),(11, 2963689274900945893255311920593163804607008),(17, 67623643892754342957174448409565321326800915046887599955540501784678335063541895853098718024957721299718823490719177506816),(17, 1738672097003025290340979077789643311370055321033455965689232838929945418189093074849017011801818053298635537421087283240847826077278800055503243159683648069154351806829464587379671040),(1, 0)],22816⟩,⟨#[(11, 2963689274900945893255311920593163804607008),(13, 517432958975847228034091920109739805758846879667744),(14, 253586413201171691355026745342840921710931874414592),(13, 529124971464655285931132784764133097724978786211488)],#[(1, 0),(11, 2963689274900945893255311920593163804607008),(17, 67623643892754342957174448409565321326800915046887599955540501784678335063541895853098718024957721299718823490719177506816),(17, 1738672097003025290340979077789643311370055321033455965689232838929945418189093074849017011801818053298635537421087283240847826077278800055503243159683648069154351806829464587379671040),(1, 0)],22816⟩⟩,#[⟨76,2,144,(-24),(-24),∅⟩,⟨38,4,72,(-48),(-48),∅⟩],⟨#[(1, 0),(11, 2963689274900945893255311920593163804607008),(13, 51804172315573040927387553908603845356782783710409322389345948416223918500438568971697415020877888),(17, 1738672097003025290340979077789643311370055321033455965689232838929945418189093074849017011801818053298635537421087283240847826077278800055503243159683648069154351806829464587379671040),(17, 2531139018244209590458852890681595903542675245001591543653989445715130612896175524881545707465305165980109511517698480010204605685681756904140516273890355944073116436274203950716594343600877123171839066880842213945284615045494691551854285428489197216)],#[0,0,(-76736),0,99552]⟩,⟨#[(1, 0),(11, 2963689274900945893255311920593163804607008),(13, 51804172315573040927387553908603845356782783710409322389345948416223918500438568971697415020877888),(17, 1738672097003025290340979077789643311370055321033455965689232838929945418189093074849017011801818053298635537421087283240847826077278800055503243159683648069154351806829464587379671040),(17, 2531139018244209590458852890681595903542675245001591543653989445715130612896175524881545707465305165980109511517698480010204605685681756904140516273890355944073116436274203950716594343600877123171839066880842213945284615045494691551854285428489197216)],#[0,0,(-76736),0,99552]⟩⟩
private noncomputable def SparseThirteenBand13 : Bundle 13 := ⟨⟨39,96,(-48),(-48),#[77,155,38,116],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(12, 405098067934069691377734288641359872),(12, 55676251191419377292664160976951679897516640704),(12, 13418184843996593935195707259599493678104576),(11, 9411701756248436641575110948537545385445056)],#[(1, 0),(12, 405098067934069691377734288641359872),(16, 5310190998682700235131618560559007189420751018074108893047542679485629870430357376583383237568012899017853318987776),(16, 33332609133065909071914150813575676392134868675339135988049317821282635021593710308793533122694145754942919784066243659942818375165005563598640403323772103940970456633311232),(1, 0)],6304⟩,⟨#[(12, 405098067934069691377734288641359872),(12, 55676251191419377292664160976951679897516640704),(12, 13418184843996593935195707259599493678104576),(11, 9411701756248436641575110948537545385445056)],#[(1, 0),(12, 405098067934069691377734288641359872),(16, 5310190998682700235131618560559007189420751018074108893047542679485629870430357376583383237568012899017853318987776),(16, 33332609133065909071914150813575676392134868675339135988049317821282635021593710308793533122694145754942919784066243659942818375165005563598640403323772103940970456633311232),(1, 0)],6304⟩⟩,#[⟨78,2,96,(-24),(-24),∅⟩,⟨39,4,96,(-48),(-48),∅⟩],⟨#[(1, 0),(12, 405098067934069691377734288641359872),(13, 20828416131513868264188894700046266084806784588086529749566613070453093891488212310524559757937088),(16, 33332609133065909071914150813575676392134868675339135988049317821282635021593710308793533122694145754942919784066243659942818375165005563598640403323772103940970456633311232),(16, 2683001431834532243614240908477012244025926718896422446414798618732869578134773443145199969936398608492813005383184045868883726865748224396286849846969428633648325091532542061924255521550110014327366114394063472282227874440511200691904)],#[0,0,(-52800),0,59104]⟩,⟨#[(1, 0),(12, 405098067934069691377734288641359872),(13, 20828416131513868264188894700046266084806784588086529749566613070453093891488212310524559757937088),(16, 33332609133065909071914150813575676392134868675339135988049317821282635021593710308793533122694145754942919784066243659942818375165005563598640403323772103940970456633311232),(16, 2683001431834532243614240908477012244025926718896422446414798618732869578134773443145199969936398608492813005383184045868883726865748224396286849846969428633648325091532542061924255521550110014327366114394063472282227874440511200691904)],#[0,0,(-52800),0,59104]⟩⟩
private noncomputable def SparseThirteenBand14 : Bundle 13 := ⟨⟨41,160,(-48),(-48),#[81,163,40,122],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4],⟨#[(14, 182698855719568404981209397657594836726828120408064),(12, 45683078921831163970949252075832407011075557376),(16, 3714844582355426704530861463335510891568892160988814508032),(15, 802190115529696156946413669533656959091256363516428288)],#[(1, 0),(14, 182698855719568404981209397657594836726828120408064),(17, 114588729737635708640054599238454304423617900734224878334905765367352269930437064174346965363965925132949546070587467628544),(18, 172803483744855274817243432802508720290199516345572169933972597749687946414717434180423800504084640744903262190297181584351887930359141574436310969403723260759021661561043662928975844719651192832),(1, 0)],80192⟩,⟨#[(14, 182698855719568404981209397657594836726828120408064),(12, 45683078921831163970949252075832407011075557376),(16, 3714844582355426704530861463335510891568892160988814508032),(15, 802190115529696156946413669533656959091256363516428288)],#[(1, 0),(14, 182698855719568404981209397657594836726828120408064),(17, 114588729737635708640054599238454304423617900734224878334905765367352269930437064174346965363965925132949546070587467628544),(18, 172803483744855274817243432802508720290199516345572169933972597749687946414717434180423800504084640744903262190297181584351887930359141574436310969403723260759021661561043662928975844719651192832),(1, 0)],80192⟩⟩,#[⟨82,2,160,(-24),(-24),∅⟩,⟨41,4,160,(-48),(-48),∅⟩],⟨#[(1, 0),(14, 182698855719568404981209397657594836726828120408064),(14, 286773181829869703832332920123461844809088476735451129088340247459447307973477005962743775193729321666560),(18, 172803483744855274817243432802508720290199516345572169933972597749687946414717434180423800504084640744903262190297181584351887930359141574436310969403723260759021661561043662928975844719651192832),(18, 18198330881506325221499751066044327696174649535323393957006108475702194586550590513591133681144009395223555379675474604893833496205465405778846478994870349968404243204450067678813181082294089116993925223930092258120932243579236012252894076291323657041871896576)],#[0,0,(-90112),0,170304]⟩,⟨#[(1, 0),(14, 182698855719568404981209397657594836726828120408064),(14, 286773181829869703832332920123461844809088476735451129088340247459447307973477005962743775193729321666560),(18, 172803483744855274817243432802508720290199516345572169933972597749687946414717434180423800504084640744903262190297181584351887930359141574436310969403723260759021661561043662928975844719651192832),(18, 18198330881506325221499751066044327696174649535323393957006108475702194586550590513591133681144009395223555379675474604893833496205465405778846478994870349968404243204450067678813181082294089116993925223930092258120932243579236012252894076291323657041871896576)],#[0,0,(-90112),0,170304]⟩⟩
private noncomputable def SparseThirteenBand15 : Bundle 13 := ⟨⟨42,48,(-48),(-48),#[83,167,41,125],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4],⟨#[(14, 5543653298592858713293413769326877571229720642166733280),(14, 5615430609111830927430624305901893855668067957749627552),(14, 4609744984452423051633516248304249351725521997076639776),(17, 2032213595178933745208047153433864527393020243428977429251469948096)],#[(1, 0),(14, 5543653298592858713293413769326877571229720642166733280),(16, 5079287593407279585797496503837306351853659559445560461022881336035611956632447555965701705616725882521395153338368),(16, 31883204967104872055999922150883816030430185251557671232239669404198348925806195376852589248068353407329152923352879542908292100084893075174177185799197882182880015398469632),(1, 0)],121184⟩,⟨#[(14, 5543653298592858713293413769326877571229720642166733280),(14, 5615430609111830927430624305901893855668067957749627552),(14, 4609744984452423051633516248304249351725521997076639776),(17, 2032213595178933745208047153433864527393020243428977429251469948096)],#[(1, 0),(14, 5543653298592858713293413769326877571229720642166733280),(16, 5079287593407279585797496503837306351853659559445560461022881336035611956632447555965701705616725882521395153338368),(16, 31883204967104872055999922150883816030430185251557671232239669404198348925806195376852589248068353407329152923352879542908292100084893075174177185799197882182880015398469632),(1, 0)],121184⟩⟩,#[⟨84,2,96,(-24),(-24),∅⟩,⟨42,4,48,(-48),(-48),∅⟩],⟨#[(1, 0),(14, 5543653298592858713293413769326877571229720642166733280),(15, 70045044064912877382940026951687426597761237085888108550620826259486332004809397947557940503076918369174041949312),(17, 209398535349110276762987684530792172908916795741134823661767080964651880959039215409252188976963560278506312983169610266706100673055505043511950498955002107990202202425122185153543327985696),(18, 9722210479624128377654982900368471255394931882288424366978621267003225750038900165345159335766497910247689002672482091622072917782321122484809200202304029151595193566288515920195924499481562098005585232938433483850813331097434360981804075289312274007221691725460672)],#[0,0,(-25472),12320,134336]⟩,⟨#[(1, 0),(14, 5543653298592858713293413769326877571229720642166733280),(15, 70045044064912877382940026951687426597761237085888108550620826259486332004809397947557940503076918369174041949312),(17, 209398535349110276762987684530792172908916795741134823661767080964651880959039215409252188976963560278506312983169610266706100673055505043511950498955002107990202202425122185153543327985696),(18, 9722210479624128377654982900368471255394931882288424366978621267003225750038900165345159335766497910247689002672482091622072917782321122484809200202304029151595193566288515920195924499481562098005585232938433483850813331097434360981804075289312274007221691725460672)],#[0,0,(-25472),12320,134336]⟩⟩
private noncomputable def SparseThirteenBand16 : Bundle 13 := ⟨⟨44,80,(-36),(-36),#[43,87,131],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(13, 681111683378314458704906129669373889632827714444576),(14, 3412375049164088836292076994122533037793022369769202592),(16, 364579539881260609426569893802061344962036588650578337561895648)],#[(1, 0),(13, 681111683378314458704906129669373889632827714444576),(13, 52069687372747092496589356450644425378810819914378603953971023550835912739606465502725366671087712),(1, 0)],68416⟩,⟨#[(13, 681111683378314458704906129669373889632827714444576),(14, 3412375049164088836292076994122533037793022369769202592),(16, 364579539881260609426569893802061344962036588650578337561895648)],#[(1, 0),(13, 681111683378314458704906129669373889632827714444576),(13, 52069687372747092496589356450644425378810819914378603953971023550835912739606465502725366671087712),(1, 0)],68416⟩⟩,#[⟨44,3,80,(-36),(-36),∅⟩],⟨#[(1, 0),(13, 681111683378314458704906129669373889632827714444576),(15, 38930534734002013542994054044159069961242188593010167660449387934137449804999163581033344278514108309741255540928),(16, 15908530544581554168109106363962032419111876008371311008386563038746176181144836729814450875195135170055059557812553250341617545268444743132944387209915245574201704011938672999232)],#[0,0,10336,58080]⟩,⟨#[(1, 0),(13, 681111683378314458704906129669373889632827714444576),(15, 38930534734002013542994054044159069961242188593010167660449387934137449804999163581033344278514108309741255540928),(16, 15908530544581554168109106363962032419111876008371311008386563038746176181144836729814450875195135170055059557812553250341617545268444743132944387209915245574201704011938672999232)],#[0,0,10336,58080]⟩⟩
private noncomputable def SparseThirteenBand17 : Bundle 13 := ⟨⟨45,96,(-36),(-36),#[44,89,134],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(14, 3376441472377428248340877709479327535734140056173028160),(14, 3125001077070673683299955252211571776421324971231944864),(13, 701593581823820249427351423675583944631198386494976)],#[(1, 0),(14, 3376441472377428248340877709479327535734140056173028160),(14, 1169201712844801708255644419821118168728978579566541290764801016238284004844014827815193910279879663296672),(1, 0)],17376⟩,⟨#[(14, 3376441472377428248340877709479327535734140056173028160),(14, 3125001077070673683299955252211571776421324971231944864),(13, 701593581823820249427351423675583944631198386494976)],#[(1, 0),(14, 3376441472377428248340877709479327535734140056173028160),(14, 1169201712844801708255644419821118168728978579566541290764801016238284004844014827815193910279879663296672),(1, 0)],17376⟩⟩,#[⟨45,3,96,(-36),(-36),∅⟩],⟨#[(1, 0),(14, 3376441472377428248340877709479327535734140056173028160),(15, 40809383709396910389507423661680759676234060192232855379424961860417171516411261091909351771034313023212844237792),(14, 839711540598683082986674342933338826852910389601598868053112190809928234576634754363368859418099772058057146786195772840780678542610040999075548142888304288)],#[0,0,9024,8352]⟩,⟨#[(1, 0),(14, 3376441472377428248340877709479327535734140056173028160),(15, 40809383709396910389507423661680759676234060192232855379424961860417171516411261091909351771034313023212844237792),(14, 839711540598683082986674342933338826852910389601598868053112190809928234576634754363368859418099772058057146786195772840780678542610040999075548142888304288)],#[0,0,9024,8352]⟩⟩
private noncomputable def SparseThirteenBand18 : Bundle 13 := ⟨⟨48,64,(-36),(-36),#[47,95,143],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(15, 41439860257913519283225636499000063215751863715813517191584),(14, 3544065480292487363940060439791359528022569530356147456),(17, 2022749166318961279895760322360095714428247202406011206832924734288)],#[(1, 0),(15, 41439860257913519283225636499000063215751863715813517191584),(14, 1325994507828107984531013281130408721193171234603166359843949284424953907408493154031204510580966418294016),(1, 0)],107248⟩,⟨#[(15, 41439860257913519283225636499000063215751863715813517191584),(14, 3544065480292487363940060439791359528022569530356147456),(17, 2022749166318961279895760322360095714428247202406011206832924734288)],#[(1, 0),(15, 41439860257913519283225636499000063215751863715813517191584),(14, 1325994507828107984531013281130408721193171234603166359843949284424953907408493154031204510580966418294016),(1, 0)],107248⟩⟩,#[⟨48,3,64,(-36),(-36),∅⟩],⟨#[(1, 0),(15, 41439860257913519283225636499000063215751863715813517191584),(16, 1438666925140501615213177451621990111242369428587222833413384551332855290108254037796152438492535751218851319456685133472),(17, 1498143269194082829522348039296423550525453329966975990784023151685444573985802667259906869644582229410675613955947738271794295901519038214029301636298049524288473161639476100531946409515088)],#[0,0,27040,80208]⟩,⟨#[(1, 0),(15, 41439860257913519283225636499000063215751863715813517191584),(16, 1438666925140501615213177451621990111242369428587222833413384551332855290108254037796152438492535751218851319456685133472),(17, 1498143269194082829522348039296423550525453329966975990784023151685444573985802667259906869644582229410675613955947738271794295901519038214029301636298049524288473161639476100531946409515088)],#[0,0,27040,80208]⟩⟩
private noncomputable def SparseThirteenBand19 : Bundle 13 := ⟨⟨51,128,(-36),(-36),#[50,101,152],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 16728961909636928449130506678584890007486464),(11, 6625129121327026913357030898122980416947392),(12, 53532939146819852212392316417802739784683096416)],#[(1, 0),(12, 16728961909636928449130506678584890007486464),(12, 373098689248988859879620499293948393408038342411475974703086916475688946292330097278976),(1, 0)],5472⟩,⟨#[(12, 16728961909636928449130506678584890007486464),(11, 6625129121327026913357030898122980416947392),(12, 53532939146819852212392316417802739784683096416)],#[(1, 0),(12, 16728961909636928449130506678584890007486464),(12, 373098689248988859879620499293948393408038342411475974703086916475688946292330097278976),(1, 0)],5472⟩⟩,#[⟨51,3,128,(-36),(-36),∅⟩],⟨#[(1, 0),(12, 16728961909636928449130506678584890007486464),(13, 10150306422610554125684337968751528543121891508694557605401361224575548607937073814881109869593792),(13, 1829658698639922355926681992547382507066026144057668794791296922328691374106492204869404723216424262307649766316390392059263846175324575529437536)],#[0,0,1216,4256]⟩,⟨#[(1, 0),(12, 16728961909636928449130506678584890007486464),(13, 10150306422610554125684337968751528543121891508694557605401361224575548607937073814881109869593792),(13, 1829658698639922355926681992547382507066026144057668794791296922328691374106492204869404723216424262307649766316390392059263846175324575529437536)],#[0,0,1216,4256]⟩⟩
private noncomputable def SparseThirteenBand20 : Bundle 13 := ⟨⟨55,160,(-36),(-36),#[54,109,164],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3],⟨#[(13, 682603337234623397292868640206156461727091867000112),(15, 29326621141880516396697231212764497961230655670695608470208),(13, 625595943699178276262795989115013532490183002626752)],#[(1, 0),(13, 682603337234623397292868640206156461727091867000112),(13, 62351618530003766950635101725501625054692739168669247152975359975716458874830781824483369374194992),(1, 0)],26608⟩,⟨#[(13, 682603337234623397292868640206156461727091867000112),(15, 29326621141880516396697231212764497961230655670695608470208),(13, 625595943699178276262795989115013532490183002626752)],#[(1, 0),(13, 682603337234623397292868640206156461727091867000112),(13, 62351618530003766950635101725501625054692739168669247152975359975716458874830781824483369374194992),(1, 0)],26608⟩⟩,#[⟨55,3,160,(-36),(-36),∅⟩],⟨#[(1, 0),(13, 682603337234623397292868640206156461727091867000112),(15, 62491920112180629956767404598675138205697334132965291560976414286601469072670741117085482507322448815425239148528),(14, 750044677093481990733812377767054530010789401869457651030141152740396762936735299903595720064070363992411292092106696387219409469960618884442248513578874864)],#[0,0,19136,7472]⟩,⟨#[(1, 0),(13, 682603337234623397292868640206156461727091867000112),(15, 62491920112180629956767404598675138205697334132965291560976414286601469072670741117085482507322448815425239148528),(14, 750044677093481990733812377767054530010789401869457651030141152740396762936735299903595720064070363992411292092106696387219409469960618884442248513578874864)],#[0,0,19136,7472]⟩⟩
private noncomputable def SparseThirteenBand21 : Bundle 13 := ⟨⟨57,144,(-24),(-24),#[56,113],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 6425402646401698866795989327585028695931748352),(13, 420947442604401018634015670221612690909429550813696)],#[(1, 0),(13, 6425402646401698866795989327585028695931748352),(1, 0)],4608⟩,⟨#[(13, 6425402646401698866795989327585028695931748352),(13, 420947442604401018634015670221612690909429550813696)],#[(1, 0),(13, 6425402646401698866795989327585028695931748352),(1, 0)],4608⟩⟩,#[⟨57,2,144,(-24),(-24),∅⟩],⟨#[(1, 0),(13, 6425402646401698866795989327585028695931748352),(14, 645090781045593604476222689382846741171469711249410136085145108823264000161959479635950295713678229508608)],#[0,0,4608]⟩,⟨#[(1, 0),(13, 6425402646401698866795989327585028695931748352),(14, 645090781045593604476222689382846741171469711249410136085145108823264000161959479635950295713678229508608)],#[0,0,4608]⟩⟩
private noncomputable def SparseThirteenBand22 : Bundle 13 := ⟨⟨59,232,(-24),(-24),#[58,117],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 2485016571732715472690261289597501456479872118485314699264),(16, 3828230918956850420883013835711455735640419907896038391808)],#[(1, 0),(16, 2485016571732715472690261289597501456479872118485314699264),(1, 0)],91320⟩,⟨#[(16, 2485016571732715472690261289597501456479872118485314699264),(16, 3828230918956850420883013835711455735640419907896038391808)],#[(1, 0),(16, 2485016571732715472690261289597501456479872118485314699264),(1, 0)],91320⟩⟩,#[⟨59,2,232,(-24),(-24),∅⟩],⟨#[(1, 0),(16, 2485016571732715472690261289597501456479872118485314699264),(17, 201579417331288843539710067218876179050725367665528560248181981963893880788837715341513214075306752534413276644731032436736)],#[0,0,91320]⟩,⟨#[(1, 0),(16, 2485016571732715472690261289597501456479872118485314699264),(17, 201579417331288843539710067218876179050725367665528560248181981963893880788837715341513214075306752534413276644731032436736)],#[0,0,91320]⟩⟩
private noncomputable def SparseThirteenBand23 : Bundle 13 := ⟨⟨61,240,(-24),(-24),#[60,121],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 2456663381478993062667126239764326338090180418976646955008),(16, 3684174093212546545528029271153807962496694896591839952896)],#[(1, 0),(16, 2456663381478993062667126239764326338090180418976646955008),(1, 0)],88432⟩,⟨#[(16, 2456663381478993062667126239764326338090180418976646955008),(16, 3684174093212546545528029271153807962496694896591839952896)],#[(1, 0),(16, 2456663381478993062667126239764326338090180418976646955008),(1, 0)],88432⟩⟩,#[⟨61,2,240,(-24),(-24),∅⟩],⟨#[(1, 0),(16, 2456663381478993062667126239764326338090180418976646955008),(17, 193993989052221702260458192478927134811630917565300956712149404250791182901680331973074205096719557234483489106606329692160)],#[0,0,88432]⟩,⟨#[(1, 0),(16, 2456663381478993062667126239764326338090180418976646955008),(17, 193993989052221702260458192478927134811630917565300956712149404250791182901680331973074205096719557234483489106606329692160)],#[0,0,88432]⟩⟩
private noncomputable def SparseThirteenBand24 : Bundle 13 := ⟨⟨63,144,(-24),(-24),#[62,125],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 181254753820184282907254310636827095642858357524416),(12, 70656601277496535331790104343482344888501668960)],#[(1, 0),(13, 181254753820184282907254310636827095642858357524416),(1, 0)],5152⟩,⟨#[(13, 181254753820184282907254310636827095642858357524416),(12, 70656601277496535331790104343482344888501668960)],#[(1, 0),(13, 181254753820184282907254310636827095642858357524416),(1, 0)],5152⟩⟩,#[⟨63,2,144,(-24),(-24),∅⟩],⟨#[(1, 0),(13, 181254753820184282907254310636827095642858357524416),(14, 721246750604633175457476659552161566151180618685355843784444759998679929953100051516240304072880203240480)],#[0,0,5152]⟩,⟨#[(1, 0),(13, 181254753820184282907254310636827095642858357524416),(14, 721246750604633175457476659552161566151180618685355843784444759998679929953100051516240304072880203240480)],#[0,0,5152]⟩⟩
private noncomputable def SparseThirteenBand25 : Bundle 13 := ⟨⟨65,192,(-24),(-24),#[64,129],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 4183772532253142197436246578117399179952128),(12, 57098271508534955147361472934249910960625027584)],#[(1, 0),(12, 4183772532253142197436246578117399179952128),(1, 0)],2560⟩,⟨#[(12, 4183772532253142197436246578117399179952128),(12, 57098271508534955147361472934249910960625027584)],#[(1, 0),(12, 4183772532253142197436246578117399179952128),(1, 0)],2560⟩⟩,#[⟨65,2,192,(-24),(-24),∅⟩],⟨#[(1, 0),(12, 4183772532253142197436246578117399179952128),(13, 21363260528239118627777941665167300305004168355126959096423810082859524875856393141295622427511296)],#[0,0,2560]⟩,⟨#[(1, 0),(12, 4183772532253142197436246578117399179952128),(13, 21363260528239118627777941665167300305004168355126959096423810082859524875856393141295622427511296)],#[0,0,2560]⟩⟩
private noncomputable def SparseThirteenBand26 : Bundle 13 := ⟨⟨67,264,(-24),(-24),#[66,133],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 4540087316073426985346051003852615726479476030735376711680),(16, 3224419818700142636350854312382608918869393821023642583040)],#[(1, 0),(16, 4540087316073426985346051003852615726479476030735376711680),(1, 0)],81064⟩,⟨#[(16, 4540087316073426985346051003852615726479476030735376711680),(16, 3224419818700142636350854312382608918869393821023642583040)],#[(1, 0),(16, 4540087316073426985346051003852615726479476030735376711680),(1, 0)],81064⟩⟩,#[⟨67,2,264,(-24),(-24),∅⟩],⟨#[(1, 0),(16, 4540087316073426985346051003852615726479476030735376711680),(17, 239062971241443706957073201436745913777752477130590788104023930155294212802251368910184242170639500500637535958571053744128)],#[0,0,81064]⟩,⟨#[(1, 0),(16, 4540087316073426985346051003852615726479476030735376711680),(17, 239062971241443706957073201436745913777752477130590788104023930155294212802251368910184242170639500500637535958571053744128)],#[0,0,81064]⟩⟩
private noncomputable def SparseThirteenBand27 : Bundle 13 := ⟨⟨69,176,(-24),(-24),#[68,137],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 3834812819649743828448655713410570393485312),(12, 70662178420604104323922648595590499783780469856)],#[(1, 0),(12, 3834812819649743828448655713410570393485312),(1, 0)],3168⟩,⟨#[(12, 3834812819649743828448655713410570393485312),(12, 70662178420604104323922648595590499783780469856)],#[(1, 0),(12, 3834812819649743828448655713410570393485312),(1, 0)],3168⟩⟩,#[⟨69,2,176,(-24),(-24),∅⟩],⟨#[(1, 0),(12, 3834812819649743828448655713410570393485312),(13, 26436783840189375119114326844617190218876764771707013242884421698114963256758935756904473467030624)],#[0,0,3168]⟩,⟨#[(1, 0),(12, 3834812819649743828448655713410570393485312),(13, 26436783840189375119114326844617190218876764771707013242884421698114963256758935756904473467030624)],#[0,0,3168]⟩⟩
private noncomputable def SparseThirteenBand28 : Bundle 13 := ⟨⟨71,280,(-24),(-24),#[70,141],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 4176881967697675168568221910198314817153912423650034188288),(12, 87431119876104660493231324532154725814909013840)],#[(1, 0),(16, 4176881967697675168568221910198314817153912423650034188288),(1, 0)],46968⟩,⟨#[(16, 4176881967697675168568221910198314817153912423650034188288),(12, 87431119876104660493231324532154725814909013840)],#[(1, 0),(16, 4176881967697675168568221910198314817153912423650034188288),(1, 0)],46968⟩⟩,#[⟨71,2,280,(-24),(-24),∅⟩],⟨#[(1, 0),(16, 4176881967697675168568221910198314817153912423650034188288),(16, 154484439848329571164479847929253121931830171316311454100333678777469247231087429138650475052544541163327778708496322384)],#[0,0,46968]⟩,⟨#[(1, 0),(16, 4176881967697675168568221910198314817153912423650034188288),(16, 154484439848329571164479847929253121931830171316311454100333678777469247231087429138650475052544541163327778708496322384)],#[0,0,46968]⟩⟩
private noncomputable def SparseThirteenBand29 : Bundle 13 := ⟨⟨73,288,(-24),(-24),#[72,145],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 3990682648724990121446294874046646635777583190287038021632),(13, 473565069319149308790495220706626320182666264056896)],#[(1, 0),(16, 3990682648724990121446294874046646635777583190287038021632),(1, 0)],46272⟩,⟨#[(16, 3990682648724990121446294874046646635777583190287038021632),(13, 473565069319149308790495220706626320182666264056896)],#[(1, 0),(16, 3990682648724990121446294874046646635777583190287038021632),(1, 0)],46272⟩⟩,#[⟨73,2,288,(-24),(-24),∅⟩],⟨#[(1, 0),(16, 3990682648724990121446294874046646635777583190287038021632),(16, 204288166850903151862410346759202510960062672184199684045347746158026986314506051292493778314960829689695692894723118144)],#[0,0,46272]⟩,⟨#[(1, 0),(16, 3990682648724990121446294874046646635777583190287038021632),(16, 204288166850903151862410346759202510960062672184199684045347746158026986314506051292493778314960829689695692894723118144)],#[0,0,46272]⟩⟩
private noncomputable def SparseThirteenBand30 : Bundle 13 := ⟨⟨75,160,(-24),(-24),#[74,149],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 14618584873690278775644718306065581063486067179520),(14, 3831428856298145475227362857310455636693022846306232320)],#[(1, 0),(14, 14618584873690278775644718306065581063486067179520),(1, 0)],10240⟩,⟨#[(14, 14618584873690278775644718306065581063486067179520),(14, 3831428856298145475227362857310455636693022846306232320)],#[(1, 0),(14, 14618584873690278775644718306065581063486067179520),(1, 0)],10240⟩⟩,#[⟨75,2,160,(-24),(-24),∅⟩],⟨#[(1, 0),(14, 14618584873690278775644718306065581063486067179520),(15, 24049855865131280743058817287519815367059310941751096042305550241187845885503096872058786436272408748533680711680)],#[0,0,10240]⟩,⟨#[(1, 0),(14, 14618584873690278775644718306065581063486067179520),(15, 24049855865131280743058817287519815367059310941751096042305550241187845885503096872058786436272408748533680711680)],#[0,0,10240]⟩⟩
private noncomputable def SparseThirteenBand31 : Bundle 13 := ⟨⟨77,240,(-24),(-24),#[76,153],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 10708627197026313889595854674142483592385134592),(15, 35751045241174621642594134622591668869995198934280829950752)],#[(1, 0),(13, 10708627197026313889595854674142483592385134592),(1, 0)],23328⟩,⟨#[(13, 10708627197026313889595854674142483592385134592),(15, 35751045241174621642594134622591668869995198934280829950752)],#[(1, 0),(13, 10708627197026313889595854674142483592385134592),(1, 0)],23328⟩⟩,#[⟨77,2,240,(-24),(-24),∅⟩],⟨#[(1, 0),(13, 10708627197026313889595854674142483592385134592),(15, 54788542194282879946984863384851227358049467085007767609339944840797542884623716785082345597597254661719741979424)],#[0,0,23328]⟩,⟨#[(1, 0),(13, 10708627197026313889595854674142483592385134592),(15, 54788542194282879946984863384851227358049467085007767609339944840797542884623716785082345597597254661719741979424)],#[0,0,23328]⟩⟩
private noncomputable def SparseThirteenBand32 : Bundle 13 := ⟨⟨79,312,(-24),(-24),#[78,157],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 3398001331302351386212630790894142881792000),(13, 456030261239839870712538106105793695386863215580032)],#[(1, 0),(13, 3398001331302351386212630790894142881792000),(1, 0)],4992⟩,⟨#[(13, 3398001331302351386212630790894142881792000),(13, 456030261239839870712538106105793695386863215580032)],#[(1, 0),(13, 3398001331302351386212630790894142881792000),(1, 0)],4992⟩⟩,#[⟨79,2,312,(-24),(-24),∅⟩],⟨#[(1, 0),(13, 3398001331302351386212630790894142881792000),(14, 698843014853737557276897996347424737777412388590836703874483372438142651593769562575198547120168185631616)],#[0,0,4992]⟩,⟨#[(1, 0),(13, 3398001331302351386212630790894142881792000),(14, 698843014853737557276897996347424737777412388590836703874483372438142651593769562575198547120168185631616)],#[0,0,4992]⟩⟩
private noncomputable def SparseThirteenBand33 : Bundle 13 := ⟨⟨81,216,(-24),(-24),#[80,161],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(14, 19734063598191788044372059803858341654140504506368),(14, 4849165256052284051357847013275366653646211177101406880)],#[(1, 0),(14, 19734063598191788044372059803858341654140504506368),(1, 0)],12960⟩,⟨#[(14, 19734063598191788044372059803858341654140504506368),(14, 4849165256052284051357847013275366653646211177101406880)],#[(1, 0),(14, 19734063598191788044372059803858341654140504506368),(1, 0)],12960⟩⟩,#[⟨81,2,216,(-24),(-24),∅⟩],⟨#[(1, 0),(14, 19734063598191788044372059803858341654140504506368),(15, 30438102698448231182419084129163852381063624032658165215424339411142370788555372354311480744298536396129262645920)],#[0,0,12960]⟩,⟨#[(1, 0),(14, 19734063598191788044372059803858341654140504506368),(15, 30438102698448231182419084129163852381063624032658165215424339411142370788555372354311480744298536396129262645920)],#[0,0,12960]⟩⟩
private noncomputable def SparseThirteenBand34 : Bundle 13 := ⟨⟨83,328,(-24),(-24),#[82,165],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(13, 3572257809830424242993678989935601141153792),(13, 483801468678128246311418522750754059284737825051824)],#[(1, 0),(13, 3572257809830424242993678989935601141153792),(1, 0)],5296⟩,⟨#[(13, 3572257809830424242993678989935601141153792),(13, 483801468678128246311418522750754059284737825051824)],#[(1, 0),(13, 3572257809830424242993678989935601141153792),(1, 0)],5296⟩⟩,#[⟨83,2,328,(-24),(-24),∅⟩],⟨#[(1, 0),(13, 3572257809830424242993678989935601141153792),(14, 741400762540647187915697374601536669618750660683125020639296672502460972456228864273756114608875650159792)],#[0,0,5296]⟩,⟨#[(1, 0),(13, 3572257809830424242993678989935601141153792),(14, 741400762540647187915697374601536669618750660683125020639296672502460972456228864273756114608875650159792)],#[0,0,5296]⟩⟩
private noncomputable def pool : Array (Bundle 13) := #[SparseThirteenBand0,SparseThirteenBand1,SparseThirteenBand2,SparseThirteenBand3,SparseThirteenBand4,SparseThirteenBand5,SparseThirteenBand6,SparseThirteenBand7,SparseThirteenBand8,SparseThirteenBand9,SparseThirteenBand10,SparseThirteenBand11,SparseThirteenBand12,SparseThirteenBand13,SparseThirteenBand14,SparseThirteenBand15,SparseThirteenBand16,SparseThirteenBand17,SparseThirteenBand18,SparseThirteenBand19,SparseThirteenBand20,SparseThirteenBand21,SparseThirteenBand22,SparseThirteenBand23,SparseThirteenBand24,SparseThirteenBand25,SparseThirteenBand26,SparseThirteenBand27,SparseThirteenBand28,SparseThirteenBand29,SparseThirteenBand30,SparseThirteenBand31,SparseThirteenBand32,SparseThirteenBand33,SparseThirteenBand34]
private noncomputable def bank (j : J) := pool[j.val]?.getD SparseThirteenBand0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem table : ∀ d : Fin (169+1), mass 13 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 170 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem wcheck (i : I) : W i = weight 13 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem rcheck : ∀ s : S, R s = radius 13 s := by decide +kernel
private noncomputable def reps : List S := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,2),(2,3),(2,4),(2,5),(2,6),(3,3),(3,4),(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]
private noncomputable def authority : Array ℕ := #[999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,0,1,2,3,4,5,999,6,7,8,9,10,11,12,13,999,14,15,999,16,17,999,999,18,999,0,19,1,999,2,20,3,21,4,22,5,23,999,24,6,25,7,26,8,27,9,28,10,29,11,30,12,31,13,32,999,33,14,34,15,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999]
private noncomputable def assigned (d : ℕ) : ℕ := authority[d]?.getD 999
private noncomputable def test (i : I) : Bool :=
  reps.all fun s => !more i s ||
    decide (4 * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (base j).grant i s)
private noncomputable def page (a : Fin 13) :=
  (List.finRange 13).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 25000000 in
theorem cap (q : Label 13 ≃ Cell 13)  (m119 : ([0,12,156,168] : List ℕ).contains (ix (q 119)) = false) :
    siteScore q ≤ 3216070 := by
  have different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys :=
    distinct_keys bank assigned (by decide +kernel)
  have item0 : (bank 0).check pins 4 :=
    shortcut (bank 0) rfl rfl (by decide +kernel)
  have item1 : (bank 1).check pins 4 :=
    shortcut (bank 1) rfl rfl (by decide +kernel)
  have item2 : (bank 2).check pins 4 :=
    shortcut (bank 2) rfl rfl (by decide +kernel)
  have item3 : (bank 3).check pins 4 :=
    shortcut (bank 3) rfl rfl (by decide +kernel)
  have item4 : (bank 4).check pins 4 :=
    shortcut (bank 4) rfl rfl (by decide +kernel)
  have item5 : (bank 5).check pins 4 :=
    shortcut (bank 5) rfl rfl (by decide +kernel)
  have item6 : (bank 6).check pins 4 :=
    shortcut (bank 6) rfl rfl (by decide +kernel)
  have item7 : (bank 7).check pins 4 :=
    shortcut (bank 7) rfl rfl (by decide +kernel)
  have item8 : (bank 8).check pins 4 :=
    shortcut (bank 8) rfl rfl (by decide +kernel)
  have item9 : (bank 9).check pins 4 :=
    shortcut (bank 9) rfl rfl (by decide +kernel)
  have item10 : (bank 10).check pins 4 :=
    shortcut (bank 10) rfl rfl (by decide +kernel)
  have item11 : (bank 11).check pins 4 :=
    shortcut (bank 11) rfl rfl (by decide +kernel)
  have item12 : (bank 12).check pins 4 :=
    shortcut (bank 12) rfl rfl (by decide +kernel)
  have item13 : (bank 13).check pins 4 :=
    shortcut (bank 13) rfl rfl (by decide +kernel)
  have item14 : (bank 14).check pins 4 :=
    shortcut (bank 14) rfl rfl (by decide +kernel)
  have item15 : (bank 15).check pins 4 :=
    shortcut (bank 15) rfl rfl (by decide +kernel)
  have item16 : (bank 16).check pins 4 :=
    shortcut (bank 16) rfl rfl (by decide +kernel)
  have item17 : (bank 17).check pins 4 :=
    shortcut (bank 17) rfl rfl (by decide +kernel)
  have item18 : (bank 18).check pins 4 :=
    shortcut (bank 18) rfl rfl (by decide +kernel)
  have item19 : (bank 19).check pins 4 :=
    shortcut (bank 19) rfl rfl (by decide +kernel)
  have item20 : (bank 20).check pins 4 :=
    shortcut (bank 20) rfl rfl (by decide +kernel)
  have item21 : (bank 21).check pins 4 :=
    shortcut (bank 21) rfl rfl (by decide +kernel)
  have item22 : (bank 22).check pins 4 :=
    shortcut (bank 22) rfl rfl (by decide +kernel)
  have item23 : (bank 23).check pins 4 :=
    shortcut (bank 23) rfl rfl (by decide +kernel)
  have item24 : (bank 24).check pins 4 :=
    shortcut (bank 24) rfl rfl (by decide +kernel)
  have item25 : (bank 25).check pins 4 :=
    shortcut (bank 25) rfl rfl (by decide +kernel)
  have item26 : (bank 26).check pins 4 :=
    shortcut (bank 26) rfl rfl (by decide +kernel)
  have item27 : (bank 27).check pins 4 :=
    shortcut (bank 27) rfl rfl (by decide +kernel)
  have item28 : (bank 28).check pins 4 :=
    shortcut (bank 28) rfl rfl (by decide +kernel)
  have item29 : (bank 29).check pins 4 :=
    shortcut (bank 29) rfl rfl (by decide +kernel)
  have item30 : (bank 30).check pins 4 :=
    shortcut (bank 30) rfl rfl (by decide +kernel)
  have item31 : (bank 31).check pins 4 :=
    shortcut (bank 31) rfl rfl (by decide +kernel)
  have item32 : (bank 32).check pins 4 :=
    shortcut (bank 32) rfl rfl (by decide +kernel)
  have item33 : (bank 33).check pins 4 :=
    shortcut (bank 33) rfl rfl (by decide +kernel)
  have item34 : (bank 34).check pins 4 :=
    shortcut (bank 34) rfl rfl (by decide +kernel)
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
    · exact item25
    · exact item26
    · exact item27
    · exact item28
    · exact item29
    · exact item30
    · exact item31
    · exact item32
    · exact item33
    · exact item34

  have mirror : ∀ j : J, Fold13.valid (base j) := by decide +kernel
  have priceMirror : ∀ s, col (Fold13.canon s) = col s := by decide +kernel
  have maskMirror : ∀ s,
      ([0,12,156,168] : List ℕ).contains (ix (Fold13.canon s)) =
        ([0,12,156,168] : List ℕ).contains (ix s) := by decide +kernel
  have included : ∀ s : S, Fold13.canon s ∈ reps := by decide +kernel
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
  have lines10 : page 10 = true := by decide +kernel
  have lines11 : page 11 = true := by decide +kernel
  have lines12 : page 12 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=13) (n:=13)).surjective i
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
      · exact lines10
      · exact lines11
      · exact lines12
    exact List.all_eq_true.mp t b (List.mem_finRange b)

  have total :
      (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
      4 * (4*((3216070:ℤ)+1)) := by decide +kernel

  have obeys : obey pins q := by
    intro i s eq
    have miss : ∀ j : I, seat pins j = none := by decide +kernel
    rw [miss] at eq
    contradiction
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e119 : i = 119
    · subst i; unfold more; rw [m119]; decide +kernel
    simp [more,e119]
  apply PriceThirteen.Pack.Nested.cap q 4 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  have t := List.all_eq_true.mp (allRows i) (Fold13.canon (q i)) (included _)
  have allowed : more i (Fold13.canon (q i)) = true := by
    unfold more
    rw [maskMirror]
    exact rest i
  simp only [allowed,Bool.not_true,Bool.false_or,decide_eq_true_eq,wcheck,rcheck,
    Fold13.rad,priceMirror] at t
  rw [sum_congr rfl (fun j _ => Fold13.grant (base j) (mirror j) i (q i))] at t
  exact t
end PriceThirteen.Pack.SparseThirteen

namespace PriceThirteen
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
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.short_iff A gain equiv free w b moment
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

def corner (s : Cell 13) : Prop :=
  (s.1.val = 0 ∨ s.1.val = 12) ∧ (s.2.val = 0 ∨ s.2.val = 12)

theorem outside (q : Label 13 ≃ Cell 13) (h : ¬corner (q 119)) :
    siteScore q ≤ 3216070 := by
  have mask : ∀ s : Cell 13, ¬corner s →
      ([0,12,156,168] : List ℕ).contains (Pack.SparseThirteen.ix s) = false := by
    unfold corner
    decide +kernel
  exact Pack.SparseThirteen.cap q (mask _ h)

theorem forced (q : Label 13 ≃ Cell 13) (high : 3216070 < siteScore q) :
    corner (q 119) := by
  by_contra hn
  exact high.not_ge (outside q hn)

set_option maxHeartbeats 1600000 in
theorem solved : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1.H2 := by
  intro x hx _ pin
  let i : {j : Fin (13*13) // ¬(j.val+1 = 1 ∨ Nat.Prime (j.val+1))} := ⟨119, by decide⟩
  have out : ¬corner (x i) := ((pin i).2 rfl).1
  apply hall_of_val_bound 13 3216080 x hx
  intro q hq
  have a : q 119 = x i := hq i
  exact (outside q (by rw [a];exact out)).trans (by decide)
end PriceThirteen

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1.H2 := PriceThirteen.solved
