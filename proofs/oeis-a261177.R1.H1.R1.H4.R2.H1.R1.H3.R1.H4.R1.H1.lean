import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1

/- Order nine. Printed 60,72,80 occupy 0,8,1 in row-major order.
A single nested price certificate suffices without any other pins.
Liuning Peng (@Magicalliuning), with Codex. Parts of the earlier base
use AI assistance from Antigravity. Nested divisor costs also occur
in the public Delacorte search by Cameron-Lyons. -/
/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace OneEdgeVariance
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

end OneEdgeVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace OneEdge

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
  have h := OneEdgeVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end OneEdge

namespace OneEdge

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

end OneEdge

namespace OneEdge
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
end OneEdge
namespace OneEdge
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

end OneEdge
namespace OneEdge.Pack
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
end OneEdge.Pack

namespace OneEdge.Pack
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
end OneEdge.Pack
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace OneEdge.Pack.Nested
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
end OneEdge.Pack.Nested
namespace OneEdge.Pack.Nested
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
end OneEdge.Pack.Nested

namespace OneEdge.Pack.NearAll1
open Finset OneEdge.Pack.Nested

private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 20
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[31382,32022,32254,32894,32454,34334,32494,34334,32230,34634,28646,37756,29006,34792,36176,36046,28007,38701,28838,39415,35929,35016,28270,40763,33782,35453,36212,38785,27060,40933,27516,38324,35701,34680,37254,39756,30535,35481,36129,42274,31382,40893,31382,37238,39289,32059,31382,41583,32494,38355,33168,37988,31382,40422,34648,40687,33958,31342,31382,57472,31382,31710,39246,38324,34779,41225,31382,37266,33403,41615,31382,55168,31382,32814,39640,37937,34637,41628,31382,40100,36136]
private def cols : Array ℤ := #[0,0,(-16614),(-19957),(-20951),(-19957),(-16612),(-10144),0,(-10144),(-18801),(-23753),(-26294),(-27050),(-26294),(-23753),(-18801),(-10144),(-16612),(-23753),(-27742),(-29554),(-30086),(-29554),(-27742),(-23753),(-16613),(-19957),(-26294),(-29554),(-30734),(-31058),(-30734),(-29554),(-26294),(-19956),(-20949),(-27050),(-30086),(-31058),(-31382),(-31058),(-30086),(-27050),(-20947),(-19957),(-26294),(-29554),(-30734),(-31058),(-30734),(-29554),(-26294),(-19953),(-16608),(-23753),(-27742),(-29554),(-30086),(-29554),(-27742),(-23753),(-16610),(-10140),(-18797),(-23753),(-26294),(-27050),(-26294),(-23753),(-18797),(-10140),2,(-10142),(-16610),(-19957),(-20945),(-19957),(-16609),(-10138),0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (0,8),none,none,none,none,none,none,none,some (0,1),none]
private def emptySeats : Array Bool := #[false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[0],#[9],#[1],#[10],#[2],#[11],#[3],#[12],#[4],#[0,13],#[5],#[14],#[1,6],#[15],#[7],#[2,16],#[8],#[17],#[0,3],#[18],#[9],#[4,19],#[1],#[],#[5,10],#[],#[2],#[0,6],#[11],#[],#[3,7],#[],#[1,12],#[8],#[4],#[],#[0,13],#[2],#[5],#[9],#[14],#[],#[],#[],#[15],#[0,10],#[7],#[4],#[2,16],#[],#[8],#[11],#[1,5,17],#[],#[],#[],#[18],#[6,12],#[9],#[2],#[4,19],#[],#[],#[0,13]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def NearAll1Band0 : Bundle 9 := ⟨⟨9,6,(-72),(-56),#[35,17,53,8,26,44,62,80],{71},#[8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7],⟨#[(11, 509957977309644083900319845934),(8, 1998696534964439047280),(11, 323880815113598106365820212250),(10, 960759229077901778138118),(8, 2637962528955757035663),(9, 1645741772377830827622236),(8, 4128026298210655913951),(7, 8719962629318656121)],#[(1, 0),(12, 248596865641993557858857240997888),(12, 19670933106550034498117137976497217555584591973502906861858816),(14, 1083125828526763205170584750470194596506207609897670987208690142233618096200914796537739532090660948066304),(14, 5619569236702326392662840088622107386300855668073080590542836926392906585761100871821427971308108848620724916740635022524060247872317734912),(14, 29178471694048448498142175464047434027358281041271496684803997878976015731131108620093338987699417897813250393970565591156306910625748285332585506257914870044664943232991232),(14, 151503286913855149256950582052544903755794251835611612601244056908619691276324283930198079614437871127654710934192364919177915319521559307607252066907534719069086809917730266731930405659741412159156767997952),(14, 786650040700510751808698069237960100342656079783852791440571614489706248543263557989449436061428882992353076735288417952011912495833696043699174956844411469347152792792006123464989282154713068724772202450277783724250098964756531688487043072),(1, 0)],4453⟩,⟨#[(12, 180353535167230839189170533024623),(8, 1962306317478241329256),(11, 325738331332608502558344946714),(10, 958321950763161849998338),(2, 174754),(9, 1646599545977258321819996),(8, 4115560334442127890911),(7, 7207223018262823012)],#[(1, 0),(11, 1058844479430945313670795),(11, 327696494115963117006978865247479815122802800070281),(13, 765087818381615050040538084129468237495339629177347529392913793196473758977170542978825926791),(14, 35982391729621897656065332519686332712271170468644986425168486307180852323356991586826487495636489043287694472042371339403737393043593),(14, 186831259540285341965194614274068707846682545769217822288969382308045633826622124168411005681265278990840939962135715778942076601744413424265698885618826568880328841353),(14, 970083361987128624984632018309871211163848868315753028641074306807569135462320184050503962650739459430470895862673572940047127704957122169572827138740084228783686218460067460325497268200234900712626313),(14, 5036960792962671979918032158559636387361312019968853642795967736568020942645963679170157852407821625026659605596356284940395637367482548850250176090602679364348416326656294405863008939615528037300014531635079055982326569062702087182473),(1, 0)],3519⟩⟩,#[⟨36,1,12,(-16),0,{71}⟩,⟨18,3,6,(-32),(-16),{71}⟩,⟨9,8,6,(-72),(-56),{71}⟩],⟨#[(1, 0),(11, 509957977309644083900319845934),(12, 20374140182328327678525244464769589566260974822064265777819760),(13, 34872585696503044820418765724615066534143609581721477818742538680961659049925604559733297052820506),(14, 5623930535240637772737830061619154471556614708561453056794311724204067762870220048373625852346341517457255784037466029687313509514172055558),(14, 29718181262055741856663994735637032211070418362297457942017435848537211836701426281775498014613868172999609226509177382731831008774833700443147660627987059555317369046597775),(14, 158322948721414166451227538941965506385742686540662915748232813930579437824048672628239461542114756848453976916163832355605572600234697171910607081636841489549928118532166944019044709473979113963037566943580),(14, 809340744761613838897750851837771497656384961946406162614476965951944243782739416378469752560152508195851724267216874471261030526244314038158691351883015130158347631042503975606496735883552941268179380601384154844342832847628369124669817055),(14, 4148448075190370131275180916884963851255094588732155620635234024422703467678803684554455685441075671400263462323816513744032419155007889187882386616712435696948555321647828274384412083529789510150852231822923575951259718687206871909454700136678613770686775893985891734454393)],#[0,(-1490),112,(-5094),6,143,348,223,10205]⟩,⟨#[(1, 0),(12, 180353535167230839189170533024623),(11, 10158070490079059798097980337133637808754571952671645427),(12, 523312656707487997921550128692484349511956819736416751647407987750365345381117177769941667),(14, 35982391729621897656065332519686332712271170468644986425168486307180852323356991586826487495636489043287694472042371339403737393043593),(14, 7735216826075856789822806804338378969554896825852592049050339585961138019425470539303502291198052344534321115327335597954104288477064904481079046718796302242340829730955),(14, 6820631890921004322901941521438912501159598553919618900017398096266554116859851018225432431639536460258696452867330110000597327840842821425524587556445510565070092300655137354574629311505902038781511571941),(14, 22695741021896049761032700631969956950116243474573340027548147429974563260418504352699486656576033025123674191534052875534058426047985477008366645214694263490559186666824508435913316737779488071444478165638006199148716209440900138269956456),(14, 52858831160010838310233086384058210123436139529208635671057806930137455647427311122462874440384223905491483698761255381153972245298573440326855096618166853970202548839831138720881101177124798345115701669343734676243672557607939972356099031827168980381502335972591066781933)],#[0,(-796),106,(-5092),0,2,348,223,8728]⟩⟩
private noncomputable def NearAll1Band1 : Bundle 9 := ⟨⟨10,4,(-64),(-62),#[39,19,9,29,49,69],{59,79},#[6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6],⟨#[(11, 549919126168017987585764271862),(8, 534999803802954317345),(8, 14540374739396446476),(12, 186231645703938840910833447662065),(8, 3333190561850710996148),(11, 572207655216381682936865998648)],#[(1, 0),(12, 324121750569096440323111529603072),(14, 331034329541650540033098969699757402340743068446413702549709554264801280),(14, 1717150836875269533668053728233171461691503982743719089245239156134299434157484641064995996085581702463488),(14, 10262871261186410127308988134233554565673161385411452167120490323307356793178820233152925592817911124039587499510920215480979671925671297024),(14, 53287874209005561754859950810081819426756513080093254937507793191806771024246932727081585849758563348338072570745492119429890312257990696278456639310300368419545285286395904),(1, 0)],6384⟩,⟨#[(12, 171095951082212835801985133906035),(9, 752623092793918309119140),(8, 14685052868869475074),(11, 571588237022066907524231819657),(8, 3277922103549586551474),(11, 572207504248372298920331165495)],#[(1, 0),(12, 243133175658296768610869555089408),(14, 275844257882673373737768119270656456175653333825832522794158975919013888),(14, 1431985946456717076282936771236928896747767246148990970827483148106826386089279987443082194803793254629376),(14, 8491457260614306497504688946117214805709612118283802829743334724438393636683933280488091660617528179587786388612790769729924491200996261888),(14, 44086392665887148940633447366355186219664686481983781555026618971777394704579356717948756303151375377456109698744794958891126345571773913253862662959527136697234405789220864),(1, 0)],6424⟩⟩,#[⟨40,1,16,(-16),(-14),{79}⟩,⟨20,2,8,(-32),(-30),{59,79}⟩,⟨10,6,4,(-64),(-62),{59,79}⟩],⟨#[(1, 0),(11, 549919126168017987585764271862),(13, 1694663730707484678478431883643942374635787502338417200399858524193),(14, 1718830747965538767516514318524548196312120400974203089335872804798930031393220575734887970854386042830860),(14, 10624132156776536110187324230822288127691868572531638121617652741998540963717525357559983405484850525998894340598421975503791511259270857201),(14, 53967228909993763185167135907187607350310252365300758617916316510135549338950829084443744065455074184236985786528360108825654911326769540473569840615286341230156730366460084),(14, 312901217659076870235492316174262459117177609299845207354852884273871093895619184608080791660544924030662919229684803294040862779699400588119387261969658444806674986526748332837136887797126031101267231475512)],#[0,(-2314),(-8159),12,497,180,16168]⟩,⟨#[(1, 0),(12, 171095951082212835801985133906035),(12, 20261297972979444130889751523600791385758822470565222292656292),(14, 1432265931638428615257680202952158352517869982520738304175922089550931485628569309888064190598593978023938),(14, 8777122314873701892416532177423798889961829270272199369214933981069450737331239344657052868621767988380558196555221738923013128742454264201),(14, 44758198981308814799492774851270909832956717552911201861208380919902519926897654226895779427562369426289479434352297748404715782428677436957919050916679932032172390368395442),(14, 265124393948876937305563952012506133721566198780262772075464884355030702764089586144185311243032194565643369017677072624596226864850402813508056132353266286551201739357520753692380506720384309095154966136631)],#[0,(-973),(-7036),2,393,178,13860]⟩⟩
private noncomputable def NearAll1Band2 : Bundle 9 := ⟨⟨11,10,(-56),(-56),#[21,43,65,10,32,54,76],∅,#[7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(7, 65808127527549446),(8, 4719052068434971449599),(10, 1102407865607210521717523344),(11, 283940398394125231146575878),(9, 1362702642036345604030748),(8, 1080255757495210839872),(8, 14467965297325819906)],#[(1, 0),(7, 65808127527549446),(7, 4742138756288524290209830494075398),(13, 1055417920336868763129953199904583839610841399574817448515500179288958542344690082629573255175),(13, 38803071640681887617252952258408300646972221488077107705181624965937544738155359371376811644090457865722650673451005102489613),(13, 787019792896150097022876796591021645141897485589291554907479582924337903613650380714125494791248076948179227416787491245734446352505287897427331526077120521),(13, 15962657805700823431677690089602928402258519111392350028932508579433007760833525077236189493058393264377673565674445284174664718682836111720117984422476765260226583374745478322530829451279),(1, 0)],3838⟩,⟨#[(7, 65240744897329538),(8, 4677258663901532360702),(10, 1099987647021258206488705933),(11, 283638093116198881215553538),(9, 1357971034096671985123103),(8, 1098702501568920391486),(8, 14467965297325819904)],#[(1, 0),(7, 65240744897329538),(7, 4701091140615820375367028832008707),(13, 1054399278002715316919617319492466895672923000753637126594863228125394376253254720576808910851),(13, 38761748076523710112631365502136659981033218119105763860934270557040220258442062863159963669448435229308290091304857744629765),(13, 786181651441611161647587377511882667800404590832228520697205161246643839373514370854384988673840128624324216359752598625576969577859516418769885339222466565),(13, 15945658277414064348887516413311248744442511026764596338845784644736597856223262732003940166780001735339240315107934953592626603294658374397946994659985067928769394004800988421535367381000),(1, 0)],3831⟩⟩,#[⟨22,3,10,(-24),(-24),∅⟩,⟨11,7,10,(-56),(-56),∅⟩],⟨#[(1, 0),(7, 65808127527549446),(9, 5702880884891777418756761589176708985931884293),(11, 27019439954775774502356907996255927968977817405348910900123072026024416570863788950),(13, 38803071640681887617252952258408300646972221488077107705181624965937544738155359371376811644090457865722650673451005102489613),(13, 989438567855129514650675582673134465176512281192517620157197801973512501157023266614906926738473770707867192673923637841846989348060445641970840507640995316009),(13, 4054260115718155387605587364284098363083726798631848887289235982486128766796715719213222989889950427008139942447198001993061627144512640224445279084164395073748440646262295336471821257211977),(13, 323761163978151681295232951426073523035051049302683389491387823710713420391501035764448404626916112991061911195560628642818391169033698751551225327374995810079705999081583052220658277602001409393707725898930013520789521)],#[0,0,255,(-4849),0,288,58,8086]⟩,⟨#[(1, 0),(7, 65240744897329538),(9, 5658148459388802203100933101511195594454131456),(11, 26960110961840283848225914268681233784979446146717210140024988017597548892367358864),(13, 38761748076523710112631365502136659981033218119105763860934270557040220258442062863159963669448435229308290091304857744629765),(13, 986004911838458887643933443580872883686909085576555944870896241710200820414819902770900683450260242889297091088399565274398355291765980633151650376814852751652),(13, 4123868934429738534801657702231849708161798174676884177345016559825685732047896529180680168156721898129856031073899139191943157346811183247687335009914695071390918182114549982056158388723779),(13, 323416372582370770646896525238205083704093541704391623096425114489843959256462109561831338708652345389157857441380473468512718275754823839503328048459498553038952280878573364835237781183972557702454647293441182567972872)],#[0,0,253,(-4851),0,287,59,8083]⟩⟩
private noncomputable def NearAll1Band3 : Bundle 9 := ⟨⟨12,4,(-48),(-32),#[23,47,11,35],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 383608400063611635956315094395),(11, 283300162529520295223045479480),(8, 981280494144471643707),(12, 185834574466372618784762579904878)],#[(1, 0),(11, 383608400063611635956315094395),(12, 23651788222597412706045640236434823964519994872363747127406592),(12, 1870903054171484849751923100300598523530079525637702269125148305895448310587704478753697792),(1, 0)],4205⟩,⟨#[(11, 386394521099719997414711555291),(10, 1113053027032520547241915283),(8, 1019687198363807205220),(12, 75613286916783518672161770289452)],#[(1, 0),(11, 386394521099719997414711555291),(13, 26521148264496386645977342562526305902443922808008382375784438),(13, 537912792259691344400264082078324989617382649763380455360300394903311897629842909545272807459),(1, 0)],4054⟩⟩,#[⟨24,2,8,(-24),(-8),{71}⟩,⟨12,4,4,(-48),(-32),{59,71}⟩],⟨#[(1, 0),(11, 383608400063611635956315094395),(12, 13524007181752490856778620350619709760636795211196532836166067),(13, 31876936852917191015185025729408726821490790172495435049785535445477244588016246464861320801009723),(13, 1033448849943304963704282954813675941542467288092086660528586705126223644615267107828166296741278894779028264359111933220914473326)],#[0,0,(-2125),59,6271]⟩,⟨#[(1, 0),(11, 386394521099719997414711555291),(12, 13611760945147145641632541558380852497028814168619557853558894),(13, 459497402869271258310001314363901267450948106535456076720382059614425557944990039227505628442714),(13, 161477365511381566268909578141965535660811529921321771051782408535468087118272737513579450221074680657441619344333017837482219855)],#[0,0,(-2440),55,6439]⟩⟩
private noncomputable def NearAll1Band4 : Bundle 9 := ⟨⟨13,12,(-48),(-48),#[25,51,77,12,38,64],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6],⟨#[(7, 5535381359278306381),(8, 2683208757976896861841),(11, 433176932579481985850448471415),(11, 275316760267213280510535686),(9, 1741710493846870063270260),(8, 10403351664187707398)],#[(1, 0),(7, 5535381359278306381),(5, 1090866690055339538183041),(13, 1153228476454643337614798629003358708659500476097423599449340447549909725990495255499281104897),(14, 80792500657101450338375461038176149580132835941527385159422432895703214344086392333245180097210775848393983675509466602601278842830855),(14, 419498647355040857508676078239761098125625301526047818400297934755048163497844566574593490413192200404192106103449345303578437069969945678900296382817509690555616493579),(1, 0)],3918⟩,⟨#[(7, 5463891113777198284),(8, 2642496217354040656016),(11, 433796204830651637256401124729),(11, 275014381166264237942167554),(9, 1741673564329926162071920),(8, 11777831350591267586)],#[(1, 0),(7, 5463891113777198284),(6, 2130340209055412820538795990620),(13, 1155265761122957641633807275231043908199562526198506596289518354561379900485298614320438829058),(14, 80703775226889584264100339631283547148214352078348156094925674623284825502188155616579956973666862264341179951371074223439978682597380),(14, 419037958582479634205470010346189995216540901323859110752612348290526434482257201080979674422898984517672950635926661345036286892736457389596786644024265691397970411524),(1, 0)],3933⟩⟩,#[⟨26,3,12,(-24),(-24),∅⟩,⟨13,6,12,(-48),(-48),∅⟩],⟨#[(1, 0),(7, 5535381359278306381),(8, 75534678242386264362191967989523610728926),(11, 41490906511723704429849936273274620424135001345471105245613356378295456005117222264),(14, 80792500657101450338375461038176149580132835941527385159422432895703214344086392333245180097210775848393983675509466602601278842830855),(14, 1389322442889900187263309319050072849252437052836866905542492415406924047113685952951431390025502012260404544373300227665533425422128940300132556297687473033607287780180347),(14, 2178161508821188121640571976983169645655247603528158132033524622222064712966573061412119718005580127370322545302514774720509449379632117257077576524927154081473999771697173558418306723576201102288879633)],#[0,0,221,(-5513),0,368,8842]⟩,⟨#[(1, 0),(7, 5463891113777198284),(8, 74512496133220463449023428888143242852828),(11, 42321338639836654769220374633322265343268107325009715118489208301076582954135557525),(14, 80703775226889584264100339631283547148214352078348156094925674623284825502188155616579956973666862264341179951371074223439978682597380),(14, 1389321982201127626040006112982179278149527968436664716834844729820459525384670365585937776209511719044518025217832704981574883271951706811843252787948679789608130134098292),(14, 2175769475954656216186979185086057062887902715332098139938502540056569842680224430241611602260707026190887769264010010734843764340793454239902610708614012260518206401413534537557889557883081654406725638)],#[0,0,192,(-5485),0,368,8858]⟩⟩
private noncomputable def NearAll1Band5 : Bundle 9 := ⟨⟨14,6,(-40),(-40),#[27,55,13,41,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(8, 2739097319803843476631),(10, 972860359556739234338161448),(8, 933818875849169411887),(11, 367218997008542173676248966306),(8, 4254883860738021042407)],#[(1, 0),(8, 2739097319803843476631),(12, 1067122909282943656469052655926539659586384265403102380039),(12, 84546187279363619924890963989956434059576483267817204134202632916870578871636931088388),(12, 6698439065730849133597332893567231773369899471711609860278809453138073288488334955304244267063437544419302964957188),(1, 0)],2373⟩,⟨#[(8, 2775991090525767630229),(10, 976489500506919367859748646),(8, 915372131775459860270),(11, 366599875725778223079788584098),(8, 4273330604811730594535)],#[(1, 0),(8, 2775991090525767630229),(12, 13621326754292068198628148961892961592295919311329518387200),(12, 2571526738345641858490554415733560124752117027337677637452165424685519490814539060707328),(12, 124914081983565383299395355379085209777577343013796770757434303187987743876908334065719559459762904619913741823868928),(1, 0)],2373⟩⟩,#[⟨28,2,12,(-16),(-16),∅⟩,⟨14,5,6,(-40),(-40),∅⟩],⟨#[(1, 0),(8, 2739097319803843476631),(10, 1392675383917846443760261779746940120144015269991359),(12, 24956780330557582011481004375581875372416943927296342852927126312457545789657188899139638),(13, 200746053775467810071466377327345681055143611809553463487173504288738415852333181276360723007960080588809866204088902836195910822),(12, 718708207895983186343390576330203427103639469685540374670157142339365714086117386534021185430273786296587514916224396039117642327835094019867279595)],#[0,0,(-2120),50,1186,3257]⟩,⟨#[(1, 0),(8, 2775991090525767630229),(10, 1399987179428213886613138645810832231835967819780027),(12, 25453982150161602778722178754398125548040895075843921234341655209862940684737246871314478),(13, 201253765422541818177801332853159654363303398842212099393801418406803681389714538276826145959186192672816657284270457129072805026),(12, 731196726946879933958811483030068836769000073140093291877941334550292319445072933267581272289857457420009476272025938238028724555029371781889257703)],#[0,0,(-2117),46,1186,3258]⟩⟩
private noncomputable def NearAll1Band6 : Bundle 9 := ⟨⟨15,8,(-40),(-40),#[29,14,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(11, 9678205416118678625263427),(6, 9302006414975079),(6, 9009398815797475),(9, 1343481491340322194456864)],#[(1, 0),(8, 3502402634710316204032),(8, 62558421507594233056446148002647539171328),(8, 1135094048968300175682899040356803270570640658436894981406720),(1, 0)],356⟩,⟨#[(11, 76799294627052685289339752192),(6, 8739194906099937),(6, 9581144845459616),(9, 1357676278954624844162333)],#[(1, 0),(10, 651074271862259382533229602),(10, 782711948763023921098078220823542852329496830282785),(10, 946240684221639943764036258582974044649143460407671887049834107424478331935),(1, 0)],600⟩⟩,#[⟨30,1,8,(-16),(-16),{59}⟩,⟨15,4,8,(-40),(-40),{59}⟩],⟨#[(1, 0),(11, 9678205416118678625263427),(9, 4961847787491243190038364685470974241634111015),(9, 22693035032476338100926067194985368916183199075167707091038823630371),(9, 231240649486768740833744960041150036248290923604055264012378759575710660764071869064397088)],#[0,(-189),39,35,471]⟩,⟨#[(1, 0),(11, 76799294627052685289339752192),(10, 832451578289233809661303529851744328001384364414019),(10, 1006372206613941242707117476359968620452711084409256979567880873313240648769),(10, 1757562319664478134827633813684730702002018693960089796773815367255000843999453985314335671969937724)],#[0,(-290),34,34,822]⟩⟩
private noncomputable def NearAll1Band7 : Bundle 9 := ⟨⟨16,8,(-40),(-38),#[31,63,15,47],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(7, 7188447662145319651),(7, 7261072604183196516),(9, 1413548183737223151465786),(11, 580556191601068350344451856053)],#[(1, 0),(7, 7188447662145319651),(13, 48118669975372819362791328798151401708259095318678396995125248),(13, 975962574023446959011692264893160644894228799469068312529659059063220526828592021029120516111),(1, 0)],2102⟩,⟨#[(7, 6935678735006290148),(7, 6900208489894236259),(9, 1404084427566382835388203),(11, 600696284580773378334349891478)],#[(1, 0),(7, 6935678735006290148),(13, 48319181694933507032396123816419305254620336116230797076242440),(13, 980029434849909361100260756278561514196354629590824926421962956032558074971368536231138877450),(1, 0)],2175⟩⟩,#[⟨32,2,16,(-16),(-16),∅⟩,⟨16,4,8,(-40),(-38),{79}⟩],⟨#[(1, 0),(7, 7188447662145319651),(8, 67979065461832066339480725646507338615239),(13, 2496046644992686329190188311069712429661946709559871180735102495543375067220659477458668144787770),(13, 317365398368992800748016332809241238534766292319745948624840863347209438850233211287223027195084576270351425306359362069816460996)],#[0,0,(-3897),299,5700]⟩,⟨#[(1, 0),(7, 6935678735006290148),(8, 65251146841677718725903381082438814106823),(13, 2479361275850712370975345932278122450805382263612331384757539462741452686730716428653217059307827),(13, 328366795109268583033891500556641013726525084931950121827975445680395519501281141875605230511253966498408105720185166927612848032)],#[0,0,(-3905),297,5783]⟩⟩
private noncomputable def NearAll1Band8 : Bundle 9 := ⟨⟨17,16,(-32),(-32),#[33,67,16,50],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(8, 12662286635527024390),(7, 6785238342368938718),(12, 39566539041869698638687490054),(10, 96127908188009927120796672)],#[(1, 0),(8, 12662286635527024390),(13, 57008204691363215195355493047947271350893778229301905716011014),(13, 2083264718825897110144024966183081822770765074248930002680127970758186718284404510204098535436),(1, 0)],2952⟩,⟨#[(8, 12448362346051644674),(7, 6712054813525281374),(12, 39547186782869414309288460290),(10, 136061314880077476164845568)],#[(1, 0),(8, 12448362346051644674),(13, 56857603287326193452022226526509077147103643932782863693234179),(13, 2082245703620725750985855924197214798957372953608672610244894522715680623895969530045532200965),(1, 0)],2981⟩⟩,#[⟨34,2,16,(-16),(-16),∅⟩,⟨17,4,16,(-32),(-32),∅⟩],⟨#[(1, 0),(8, 12662286635527024390),(9, 2108010421784918589158562895950984516899052132),(13, 2083264718825897110144024966183081822770765074248930002680127970758186718284404510204098535436),(13, 13413081722317866387456650244308905022464141697429472940368116838964764137692826714569132328218300570561167425333503846277734412)],#[0,0,(-4002),0,6954]⟩,⟨#[(1, 0),(8, 12448362346051644674),(9, 2085536046843083436668624705556162513794373216),(13, 2082245703620725750985855924197214798957372953608672610244894522715680623895969530045532200965),(13, 18998343675769114517307300098821280719830091296528616328128791434920098291377343950548200669171449002029318783285085965471703045)],#[0,0,(-4003),0,6984]⟩⟩
private noncomputable def NearAll1Band9 : Bundle 9 := ⟨⟨19,18,(-32),(-32),#[37,75,18,56],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4],⟨#[(8, 114608789119937295872),(8, 3605545961662357665219),(11, 275322076391227334873114630),(9, 2855166951262367672838)],#[(1, 0),(8, 114608789119937295872),(13, 2525215872268853770503214257099044719281833685674933541739020288),(13, 1855087968164109025814884226340277829654746699495761760795176186378149473201343186198757302272),(1, 0)],2387⟩,⟨#[(7, 27577434817665025),(8, 3587027160003200054723),(11, 275170886840752813588930562),(9, 2845331054422964463618)],#[(1, 0),(7, 27577434817665025),(13, 56657698619363706758680199945950203425673450013225163074379778),(13, 1854069325829953728740399550187898250685658726147593311912968941974664404120152531686545145860),(1, 0)],2379⟩⟩,#[⟨38,2,18,(-16),(-16),∅⟩,⟨19,4,18,(-32),(-32),∅⟩],⟨#[(1, 0),(8, 114608789119937295872),(9, 4493323124062231685653576239642688535601738435),(13, 51923395976565370876607726075266417007254462032480419535161186283053303587458819148158068826118),(13, 37625654021110389147799732659871446729049532055410157240675202684746520475411501406731361592876022059884694153259407932366854)],#[0,0,(-4413),6,6794]⟩,⟨#[(1, 0),(7, 27577434817665025),(9, 4336912418015184780320850972674394574006118084),(13, 1854069325829953728740399550187898250685658726147593311912968941974664404120152531686545145860),(13, 37604993500049431596441137257932150611335235694594462096950836482587493227792205425375722775374688141068560336158569623977990)],#[0,0,(-4414),0,6793]⟩⟩
private noncomputable def NearAll1Band10 : Bundle 9 := ⟨⟨21,12,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(8, 2663696221043785361046),(8, 2644960128377696839059),(8, 1891321897365163510634)],#[(1, 0),(8, 2663696221043785361046),(8, 48794921431558707098883382309832512727961),(1, 0)],294⟩,⟨#[(8, 2626296359396066746256),(8, 2644815442525922877837),(8, 1965685899561281818728)],#[(1, 0),(8, 2626296359396066746256),(8, 48446621995791223476471657278062076256910),(1, 0)],287⟩⟩,#[⟨21,3,12,(-24),(-24),∅⟩],⟨#[(1, 0),(8, 2663696221043785361046),(9, 6411002166439383923516826900723835302264567593),(9, 25858787703956665943190602315599866280907769837643654175279737620739)],#[0,0,144,150]⟩,⟨#[(1, 0),(8, 2626296359396066746256),(9, 6366095015909555733518809546979306257189823261),(9, 26176165196560502051718066767559058229859161193619068183479939906806)],#[0,0,143,144]⟩⟩
private noncomputable def NearAll1Band11 : Bundle 9 := ⟨⟨23,22,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 38482807754375976011920330758),(10, 1026897763564991505339398),(9, 4406572134772455225862)],#[(1, 0),(12, 38482807754375976011920330758),(12, 3049203207438180383203737448851999559526316332963977801740),(1, 0)],3432⟩,⟨#[(12, 38463455494223051584171687938),(10, 1025714863847263893819394),(9, 4397330677830623410178)],#[(1, 0),(12, 38463455494223051584171687938),(12, 3047669963334377705350402822440566724508839681032109973508),(1, 0)],3428⟩⟩,#[⟨23,3,22,(-24),(-24),∅⟩],⟨#[(1, 0),(12, 38482807754375976011920330758),(12, 3049203207438180383203737448851999559526316332963977801740),(12, 241582769856833267818522412395330820622649472064547170667637520734644794823558544822290)],#[0,0,0,3432]⟩,⟨#[(1, 0),(12, 38463455494223051584171687938),(12, 3047669963334377705350402822440566724508839681032109973508),(12, 241461293743801384399584050245106054266591080240181428864319868257993576094131294076934)],#[0,0,0,3428]⟩⟩
private noncomputable def NearAll1Band12 : Bundle 9 := ⟨⟨25,20,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(9, 3371677196005022292486),(7, 5773966583191046224),(8, 2958441704779725955232)],#[(1, 0),(9, 3371677196005022292486),(9, 15923659169393699838414473638976631430633990),(1, 0)],525⟩,⟨#[(9, 3352888107853176034818),(7, 5773966617550784721),(8, 2958441704779725955488)],#[(1, 0),(9, 3352888107853176034818),(9, 15836376409645691491327981412910340223719427),(1, 0)],524⟩⟩,#[⟨25,3,20,(-24),(-24),∅⟩],⟨#[(1, 0),(9, 3371677196005022292486),(9, 1803474585454744627191257957881005765060688470),(10, 283602162220652617092623725287149674692037189981512317589653700191226180774)],#[0,0,80,445]⟩,⟨#[(1, 0),(9, 3352888107853176034818),(9, 1803387302694996618844171465654939473853773907),(10, 283598707974191662286082745658490823364483127764145700002679404034906402979)],#[0,0,80,444]⟩⟩
private noncomputable def NearAll1Band13 : Bundle 9 := ⟨⟨27,18,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(7, 8994484507649406334),(7, 7564108488348892906),(7, 8994480109602551166)],#[(1, 0),(7, 8994484507649406334),(7, 545062317922313889440206608702046188),(1, 0)],250⟩,⟨#[(7, 8848759634548356220),(10, 953588313231734448621136662),(7, 8848764032863319165)],#[(1, 0),(7, 8848759634548356220),(7, 534595688394718500051146114646851434),(1, 0)],933⟩⟩,#[⟨27,3,18,(-24),(-24),∅⟩],⟨#[(1, 0),(7, 8994484507649406334),(8, 77915220836764806281185351889123726064616),(8, 1437282150618819049458891131315204331582414157536381985488362)],#[0,0,124,126]⟩,⟨#[(1, 0),(7, 8848759634548356220),(10, 1331295099877729258894058874193548347043088142605202),(8, 1412075182836312124028004234323698226454926137976782521367527)],#[0,0,808,125]⟩⟩
private noncomputable def NearAll1Band14 : Bundle 9 := ⟨⟨29,28,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 202788652747695076896919552323584),(11, 388576488709764982423983208448)],#[(1, 0),(12, 202788652747695076896919552323584),(1, 0)],3590⟩,⟨#[(12, 43881611375804594964385057284),(11, 319871118908527326209650182144)],#[(1, 0),(12, 43881611375804594964385057284),(1, 0)],3597⟩⟩,#[⟨29,2,28,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 202788652747695076896919552323584),(12, 23946540744602603799073702944219654995039803135016647123333120)],#[0,0,3590]⟩,⟨#[(1, 0),(12, 43881611375804594964385057284),(12, 6489306206571194815026451553525768755924286826636208257882628)],#[0,0,3597]⟩⟩
private noncomputable def NearAll1Band15 : Bundle 9 := ⟨⟨31,30,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 187576535153039944158427900309504),(11, 356373113867819677644295780352)],#[(1, 0),(12, 187576535153039944158427900309504),(1, 0)],3278⟩,⟨#[(12, 43571219459424674433171114308),(11, 282715983909440500330366257152)],#[(1, 0),(12, 43571219459424674433171114308),(1, 0)],3285⟩⟩,#[⟨31,2,30,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 187576535153039944158427900309504),(12, 22088052641510661181911957504877606648908223737181806091071488)],#[0,0,3278]⟩,⟨#[(1, 0),(12, 43571219459424674433171114308),(12, 5735845462170401451758593158435678953646768735602301570701636)],#[0,0,3285]⟩⟩
private noncomputable def NearAll1Band16 : Bundle 9 := ⟨⟨33,20,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 94632248162214142365700),(10, 769533594629290570344350336)],#[(1, 0),(10, 94632248162214142365700),(1, 0)],640⟩,⟨#[(10, 96995739500654866024450),(10, 774374024885917975115776640)],#[(1, 0),(10, 96995739500654866024450),(1, 0)],642⟩⟩,#[⟨33,2,20,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 94632248162214142365700),(11, 60950201863918958468913116697390152022897305212958450308)],#[0,0,640]⟩,⟨#[(1, 0),(10, 96995739500654866024450),(11, 61333606494532511635291296788896294066706546173435875970)],#[0,0,642]⟩⟩
private noncomputable def NearAll1Band17 : Bundle 9 := ⟨⟨35,24,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(9, 888913617047620995076),(9, 1475372320400570530773308)],#[(1, 0),(9, 888913617047620995076),(1, 0)],316⟩,⟨#[(9, 888913581725808902144),(9, 1494298679820334104164668)],#[(1, 0),(9, 888913581725808902144),(1, 0)],316⟩⟩,#[⟨35,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(9, 888913617047620995076),(10, 456571531234905886546093541041036843421711290761536)],#[0,0,316]⟩,⟨#[(1, 0),(9, 888913581725808902144),(10, 462423252354272673747498591228755036633152308539708)],#[0,0,316]⟩⟩
private noncomputable def NearAll1Band18 : Bundle 9 := ⟨⟨37,36,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(11, 606555553906372022071551637504),(10, 1015109909659685172782226432)],#[(1, 0),(11, 606555553906372022071551637504),(1, 0)],2510⟩,⟨#[(8, 2656371891012430200976),(10, 669359488822304467131753472)],#[(1, 0),(8, 2656371891012430200976),(1, 0)],697⟩⟩,#[⟨37,2,36,(-16),(-16),∅⟩],⟨#[(1, 0),(11, 606555553906372022071551637504),(12, 17567398945893504090692221786160236037198671512009106095435776)],#[0,0,2510]⟩,⟨#[(1, 0),(8, 2656371891012430200976),(10, 1019867929151310499042375466434540378566073239020688)],#[0,0,697]⟩⟩
private noncomputable def NearAll1Band19 : Bundle 9 := ⟨⟨39,24,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(10, 113558697799054157516804),(10, 929248829863101570138936068)],#[(1, 0),(10, 113558697799054157516804),(1, 0)],772⟩,⟨#[(10, 113558697794651811840000),(10, 929248829863101570138931968)],#[(1, 0),(10, 113558697794651811840000),(1, 0)],768⟩⟩,#[⟨39,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 113558697799054157516804),(11, 73600215495280203370342542619168083669180317738867573512)],#[0,0,772]⟩,⟨#[(1, 0),(10, 113558697794651811840000),(11, 73600215495280181581632040879428814948256188182491235072)],#[0,0,768]⟩⟩
private noncomputable def pool : Array (Bundle 9) := #[NearAll1Band0,NearAll1Band1,NearAll1Band2,NearAll1Band3,NearAll1Band4,NearAll1Band5,NearAll1Band6,NearAll1Band7,NearAll1Band8,NearAll1Band9,NearAll1Band10,NearAll1Band11,NearAll1Band12,NearAll1Band13,NearAll1Band14,NearAll1Band15,NearAll1Band16,NearAll1Band17,NearAll1Band18,NearAll1Band19]
private noncomputable def bank (j : J) := pool[j.val]?.getD NearAll1Band0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item0 : (bank 0).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item1 : (bank 1).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item2 : (bank 2).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item3 : (bank 3).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item4 : (bank 4).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item5 : (bank 5).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item6 : (bank 6).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item7 : (bank 7).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item8 : (bank 8).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item9 : (bank 9).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item10 : (bank 10).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item11 : (bank 11).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item12 : (bank 12).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item13 : (bank 13).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item14 : (bank 14).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item15 : (bank 15).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item16 : (bank 16).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item17 : (bank 17).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item18 : (bank 18).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item19 : (bank 19).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem passed (j : J) : (bank j).check pins 1 := by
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

private noncomputable def test := oneRow pins free more 1 W R row col base menu
private noncomputable def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines0 : page 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines1 : page 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines2 : page 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines3 : page 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines4 : page 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines5 : page 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines6 : page 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines7 : page 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines8 : page 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
    (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
    1 * (4*((298811:ℤ)+1)) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (0,1))  :
    siteScore q ≤ 298811 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply OneEdge.Pack.Nested.cap q 1 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end OneEdge.Pack.NearAll1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1.H1 := by
  intro q a b c
  exact fun _ _ => (OneEdge.Pack.NearAll1.cap q a b c).trans (by decide : 298811 ≤ 298864)
