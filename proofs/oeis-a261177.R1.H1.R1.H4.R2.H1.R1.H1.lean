import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1

/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace NineVariance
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


end NineVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace NinePriceLedger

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
  have h := NineVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

private def distance (n : ℕ) (a b : Cell n) : ℕ :=
  ((((a.1.val : ℤ) - b.1.val)^2 + ((a.2.val : ℤ) - b.2.val)^2)).toNat

private theorem scaled_dist (n : ℕ) (a b : Cell n) :
    (coord n a.1-coord n b.1)^2 + (coord n a.2-coord n b.2)^2 =
      4 * (distance n a b : ℤ) := by
  unfold distance coord
  rw [Int.toNat_of_nonneg (by positivity)]
  ring

/-- A row price per label and a column price per cell majorize all radial assignments.
The hypotheses are finite, independent of the permutation maximizing the score. -/
theorem with_deduction (n cap : ℕ) (row : Label n → ℤ) (col : Cell n → ℤ) (credit : ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (credit_ok : ∀ p : Label n ≃ Cell n, credit ≤
      (∑ i, (row i + col (p i) - weight n i * radius n (p i))) +
        ∑ d ∈ Finset.range (n*n+1), penalty n p d)
    (total : (∑ i, row i) + (∑ c, col c) - credit < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply Finset.sup_le
  intro σ _
  let e : Cell n ≃ Label n := σ.trans finProdFinEquiv
  let f (a b : Cell n) := (Nat.gcd ((e a).val+1) ((e b).val+1)) * distance n a b
  let raw := ∑ a : Cell n, ∑ b : Cell n, f a b
  change raw / 2 ≤ cap
  have h := ordered_eq n e.symm sizes
  have rad := credit_ok e.symm
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,e.symm.sum_comp] at rad
  have hraw : (∑ i : Label n, ∑ j : Label n, (Nat.gcd (i.val+1) (j.val+1) : ℤ) *
      ((coord n (e.symm i).1 - coord n (e.symm j).1)^2 +
       (coord n (e.symm i).2 - coord n (e.symm j).2)^2)) = 4 * (raw : ℤ) := by
    rw [show (raw : ℤ) = ∑ a : Cell n, ∑ b : Cell n, (f a b : ℤ) by simp only [raw,Nat.cast_sum]]
    rw [← reindex e (fun a b => (f a b : ℤ)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [scaled_dist]
    simp only [f, Equiv.apply_symm_apply,Nat.cast_mul]
    ring
  rw [hraw] at h
  omega

/-- The parity of each doubled centered coordinate is odd when the square has even side. -/
private theorem coord_sum_parity {ι : Type*} (n : ℕ) (hn : n % 2 = 0) (s : Finset ι)
    (axis : ι → Fin n) : (∑ i ∈ s, coord n (axis i)) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add_one]
    have haxis : coord n (axis a) % 2 = 1 := by unfold coord; omega
    omega

/-- A divisor that occurs an odd number of times has two nonzero coordinate sums
on an even square. This charges it at least twice its totient. -/
def parityCharge (n d : ℕ) : ℤ :=
  if n%2=0 ∧ 1<n*n/d ∧ (n*n/d)%2=1 then 2*(d.totient:ℤ) else 0

theorem parity_le (n d : ℕ) (p : Label n ≃ Cell n) (size_eq : (group n d).card = n*n/d) :
    parityCharge n d ≤ penalty n p d := by
  unfold parityCharge penalty
  split_ifs with h many many
  · have ht : ((group n d).card : ℤ) % 2 = 1 := by rw [size_eq]; omega
    have hx := coord_sum_parity n h.1 (group n d) (fun i => (p i).1)
    have hy := coord_sum_parity n h.1 (group n d) (fun i => (p i).2)
    have px := sq_pos_of_ne_zero (show (∑ i ∈ group n d, coord n (p i).1) ≠ 0 by omega)
    have py := sq_pos_of_ne_zero (show (∑ i ∈ group n d, coord n (p i).2) ≠ 0 by omega)
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    omega
  · exact (many h.2.1).elim
  · positivity
  · rfl

theorem upper (n cap : ℕ) (row : Label n → ℤ) (col : Cell n → ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (prices : ∀ i c, weight n i * radius n c ≤ row i + col c)
    (total : (∑ i, row i) + (∑ c, col c) - (∑ d ∈ Finset.range (n*n+1), parityCharge n d)
       < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row col _ sizes _ total
  intro p
  have hpos : 0 ≤ ∑ i, (row i + col (p i) - weight n i * radius n (p i)) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (prices i (p i)))
  have charge := Finset.sum_le_sum (s:=Finset.range (n*n+1)) (fun d hd => parity_le n d p (sizes d hd))
  linarith

end NinePriceLedger

namespace NinePriceLedger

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

end NinePriceLedger

namespace NinePriceLedger
open Finset

/-- On a signed coordinate, the cheapest sum uses opposite signs. -/
private theorem opposite (u v : ℤ) : (|u| - |v|)^2 ≤ (u+v)^2 := by
  rcases le_total 0 u with h|h <;> rcases le_total 0 v with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k]
    nlinarith
  · rw [abs_of_nonneg h,abs_of_nonpos k]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos h,abs_of_nonneg k]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos h,abs_of_nonpos k]
    nlinarith

/-- The two sorted absolute coordinates describe the dihedral orbit.
The squared distance of representatives bounds the penalty from below. -/
theorem cheapest (a b p q : ℤ) :
    (min |a| |b| - min |p| |q|)^2 + (max |a| |b| - max |p| |q|)^2 ≤
      (a+p)^2 + (b+q)^2 := by
  apply le_trans _ (add_le_add (opposite a p) (opposite b q))
  rcases le_total |a| |b| with u|u <;> rcases le_total |p| |q| with v|v
  · rw [min_eq_left u,max_eq_right u,min_eq_left v,max_eq_right v]
  · rw [min_eq_left u,max_eq_right u,min_eq_right v,max_eq_left v]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,max_eq_left u,min_eq_left v,max_eq_right v]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,max_eq_left u,min_eq_right v,max_eq_left v,add_comm]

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
end NinePriceLedger

namespace NinePriceLedger
open Finset
abbrev Vec := ℤ × ℤ

def canon (a : Vec) : Vec := (min |a.1| |a.2|,max |a.1| |a.2|)
def sq (a : Vec) := a.1^2 + a.2^2
def pos (n : ℕ) (c : Cell n) : Vec := (coord n c.1,coord n c.2)

def two (a b : Vec) : ℤ := sq (a-b)
def line (a b c : ℤ) := min (min ((a+b+c)^2) ((a+b-c)^2)) (min ((a-b+c)^2) ((a-b-c)^2))
def turn (a : Vec) (f : Vec → ℤ) := min (f a) (f a.swap)
def tri (a b c : Vec) :=
  turn a (fun x => turn b (fun y => turn c (fun z =>
    line x.1 y.1 z.1 + line x.2 y.2 z.2)))

theorem two_le (a b : Vec) : two (canon a) (canon b) ≤ sq (a+b) :=
  cheapest _ _ _ _

theorem line_le (a b c : ℤ) : line |a| |b| |c| ≤ (a+b+c)^2 := by
  unfold line
  simp only [min_le_iff]
  rcases le_total 0 a with u|u <;> rcases le_total 0 b with v|v <;>
    rcases le_total 0 c with w|w <;> simp only [abs_of_nonneg,abs_of_nonpos, *] <;>
    ring_nf <;> simp

theorem turn_le (a : Vec) (f : Vec → ℤ) : turn (canon a) f ≤ f (|a.1|,|a.2|) := by
  rcases le_total |a.1| |a.2| with h|h
  · exact min_le_of_left_le (by simp [canon,min_eq_left h,max_eq_right h])
  · exact min_le_of_right_le (by simp [canon,min_eq_right h,max_eq_left h])

theorem tri_le (a b c : Vec) : tri (canon a) (canon b) (canon c) ≤ sq (a+b+c) := by
  unfold tri
  refine (turn_le _ _).trans ((turn_le _ _).trans ((turn_le _ _).trans ?_))
  exact add_le_add (line_le _ _ _) (line_le _ _ _)

structure Block (n : ℕ) where
  d : ℕ
  i : Label n
  j : Label n
  k : Option (Label n)
  a : Array ℕ
  b : Array ℕ
  c : Array ℕ
  due : ℕ
  phi : ℕ

namespace Block
variable {n : ℕ} (p : Block n)
def members : Finset (Label n) :=
  match p.k with
  | none => {p.i,p.j}
  | some k => {p.i,p.j,k}
def valid := 1 < n*n/p.d ∧ p.d.totient = p.phi ∧ group n p.d = p.members ∧ p.i ≠ p.j ∧
    ∀ k, p.k = some k → p.i ≠ k ∧ p.j ≠ k

instance instValid : Decidable p.valid := by unfold valid;infer_instance

def read (w : Array ℕ) (s : ℕ) : ℤ := (w[s]?.getD 0 : ℕ)
def grant (i : Label n) (s : ℕ) : ℤ :=
  (if p.i = i then read p.a s else 0) + (if p.j = i then read p.b s else 0) +
    if p.k = some i then read p.c s else 0
def touches (i : Label n) : Bool := p.i == i || p.j == i || p.k == some i

theorem no_touch (i : Label n) (s : ℕ) (h : p.touches i = false) : p.grant i s = 0 := by
  simp [touches] at h
  simp [grant,h]

theorem grant_total (t : Label n → ℕ) :
    (∑ i, p.grant i (t i)) = read p.a (t p.i) + read p.b (t p.j) +
      match p.k with
      | none => 0
      | some k => read p.c (t k) := by
  cases e : p.k <;> simp [grant,e,sum_add_distrib]

def short (s : Finset ℕ) (p : Block n) (w : Array ℕ) : Finset ℕ :=
  s.filter (fun i => w[i]?.getD 0 < p.due)

def eligible (m : ℕ) (p : Block n) (w : Array ℕ) (xs : List ℕ) : Prop :=
    (range m).filter (fun i => w[i]?.getD 0 < p.due) ⊆ xs.toFinset
instance eligibleDec (m : ℕ) (w : Array ℕ) (xs : List ℕ) :
    Decidable (eligible m p w xs) := by unfold eligible; infer_instance

def val (reps : Array Vec) (i : ℕ) : Vec := reps[i]?.getD (0,0)

def ok (reps : Array Vec) (p : Block n) (s t : ℕ) (u : Option ℕ) :=
  (p.due : ℤ) ≤ read p.a s + read p.b t +
    (match u with | none => 0 | some k => read p.c k) +
    (p.phi : ℤ) * (match u with
     | none => two (val reps s) (val reps t)
     | some k => tri (val reps s) (val reps t) (val reps k))
instance okDec (reps : Array Vec) (s t : ℕ) (u : Option ℕ) : Decidable (ok reps p s t u) := by
  unfold ok; infer_instance

structure Menu where
  A : List ℕ
  B : List ℕ
  C : List ℕ

def verify (m : ℕ) (reps : Array Vec) (p : Block n) (l : Menu) :=
  decide (eligible m p p.a l.A) && decide (eligible m p p.b l.B) &&
    (p.k.isSome == false || decide (eligible m p p.c l.C)) &&
    l.A.all (fun s => l.B.all (fun t =>
      if p.k.isSome then l.C.all (fun u => decide (ok reps p s t (some u)))
      else decide (ok reps p s t none)))

theorem cheap {m : ℕ} {w : Array ℕ} {s : ℕ} {l : List ℕ} (hs : s < m)
    (q : eligible m p w l) (a : read w s < p.due) : s ∈ l := by
  apply List.mem_toFinset.mp
  apply q
  exact mem_filter.mpr ⟨mem_range.mpr hs,by unfold read at a;exact_mod_cast a⟩

theorem readNN (w : Array ℕ) (s : ℕ) : 0 ≤ read w s := Int.natCast_nonneg _

theorem pay {m : ℕ} {reps : Array Vec} {l : Menu}
    (checked : verify m reps p l = true) (hv : p.valid)
    (tag : Cell n → ℕ) (geom : ∀ s, val reps (tag s) = canon (pos n s))
    (lt : ∀ s, tag s < m) (q : Label n ≃ Cell n) :
    (p.due : ℤ) ≤ (∑ i, p.grant i (tag (q i))) + penalty n q p.d := by
  obtain ⟨active,phi,grp,ij,kvalid⟩ := hv
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨ca,cb⟩,cc⟩,small⟩ := checked
  have nn : 0 ≤ penalty n q p.d := by unfold penalty;rw [if_pos active]; positivity
  rw [grant_total p (fun i => tag (q i))]
  have tail0 : 0 ≤ (match p.k with | none => (0:ℤ) | some k => read p.c (tag (q k))) := by
    cases p.k <;> first | exact le_rfl | exact readNN _ _
  have na := readNN p.a (tag (q p.i))
  have nb := readNN p.b (tag (q p.j))
  by_cases a : read p.a (tag (q p.i)) < p.due
  · by_cases b : read p.b (tag (q p.j)) < p.due
    · have p1 := List.all_eq_true.mp small _ (cheap p (lt _) ca a)
      have p2 := List.all_eq_true.mp p1 _ (cheap p (lt _) cb b)
      cases e : p.k with
      | none =>
        simp only [e,Option.isSome_none,Bool.false_eq_true,if_false,decide_eq_true_eq] at p2
        unfold ok at p2
        simp only [geom] at p2
        have q2 := two_le (pos n (q p.i)) (pos n (q p.j))
        have h := mul_le_mul_of_nonneg_left q2 (Int.natCast_nonneg p.phi)
        rw [penalty,if_pos active,phi,grp,members,e]
        simp only [sum_pair ij]
        exact p2.trans (add_le_add_right h _)
      | some k =>
        by_cases c : read p.c (tag (q k)) < p.due
        · simp only [e,Option.isSome_some,if_true] at p2
          have ec : eligible m p p.c l.C := by simpa [e] using cc
          have p3 := of_decide_eq_true (List.all_eq_true.mp p2 _ (cheap p (lt _) ec c))
          unfold ok at p3
          simp only [geom] at p3
          have q3 := tri_le (pos n (q p.i)) (pos n (q p.j)) (pos n (q k))
          have h := mul_le_mul_of_nonneg_left q3 (Int.natCast_nonneg p.phi)
          obtain ⟨ik,jk⟩ := kvalid k e
          rw [penalty,if_pos active,phi,grp,members,e]
          simp only [sum_insert (show p.i ∉ ({p.j,k} : Finset _) by simp [ij,ik]),sum_pair jk,
            add_assoc]
          simpa only [sq,Prod.fst_add,Prod.snd_add,pos,add_assoc] using
            p3.trans (add_le_add_right h _)
        · simp only; linarith
    · linarith
  · linarith
end Block
end NinePriceLedger

namespace NinePriceLedger
open Finset
variable {n k m : ℕ}
def used (P : Fin k → Block n) (i : Label n) :=
  univ.filter (fun j => (P j).touches i)

theorem local_to_global
    (cap : ℕ) (P : Fin k → Block n) (L : Fin k → Block.Menu)
    (tag : Cell n → Fin m) (V : Array Vec)
    (weights : Label n → ℤ) (row : Label n → ℤ) (col : Fin m → ℤ)
    (cost : Fin m → ℤ)
    (menu : Label n → Finset (Fin k))
    (valid : ∀ j, (P j).valid)
    (geom : ∀ c, Block.val V (tag c).val = canon (pos n c))
    (rad : ∀ c, radius n c = cost (tag c))
    (w : ∀ i, weight n i = weights i)
    (sameMenu : ∀ i, menu i = used P i)
    (checks : ∀ j, Block.verify m V (P j) (L j) = true)
    (feas : ∀ i (s : Fin m), (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + col s - weights i * cost s)
    (inj : Function.Injective (fun j => (P j).d))
    (bounded : ∀ j, (P j).d ≤ n*n)
    (target : (∑ i, row i) + (∑ c, col (tag c)) -
      ((∑ d ∈ range (n*n+1), parityCharge n d) +
        ∑ j, (((P j).due : ℤ) - parityCharge n (P j).d)) < 4*((cap:ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row (fun c => col (tag c)) _ (fun d _ => group_card _ _) _ target
  intro q
  let excess (d : ℕ) := penalty n q d - parityCharge n d
  let divs : Fin k ↪ ℕ := ⟨fun j => (P j).d,inj⟩
  have nonneg (d) : 0 ≤ excess d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have col_ok (i : Label n) :
      (∑ j, (P j).grant i (tag (q i)).val) ≤
        row i + col (tag (q i)) - weight n i * radius n (q i) := by
    rw [w,rad]
    have h := feas i (tag (q i))
    rw [sameMenu,used,sum_filter] at h
    refine le_trans (sum_le_sum (fun j _ => ?_)) h
    by_cases e : (P j).touches i = true
    · rw [if_pos e]
    rw [if_neg e,Block.no_touch _ _ _ (Bool.eq_false_iff.mpr e)]
  have grant := sum_le_sum (s:=univ) (fun i _ => col_ok i)
  rw [sum_comm] at grant
  have sub : univ.map divs ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have minor : (∑ j, excess (divs j)) ≤ ∑ d ∈ range (n*n+1), excess d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have claim (j) : ((P j).due : ℤ) - parityCharge n (P j).d ≤
      (∑ i, (P j).grant i (tag (q i)).val) + excess (divs j) := by
    have h := Block.pay (P j) (checks j) (valid j) (fun c => (tag c).val)
      geom (fun c => (tag c).isLt) q
    rw [show divs j = (P j).d from rfl]
    unfold excess
    rw [← add_sub_assoc]
    linarith only [h]
  have local_all := sum_le_sum (s:=univ) (fun j _ => claim j)
  rw [sum_add_distrib] at local_all
  have bound := local_all.trans (add_le_add grant minor)
  unfold excess at bound
  simp only [sum_sub_distrib] at bound ⊢
  linarith only [bound]
end NinePriceLedger

namespace NinePriceLedger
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

theorem at_placement
    (q : Label n ≃ Cell n) (cap : ℕ) (ok : Label n → Fin m → Bool) (P : Fin k → Block n) (L : Fin k → Block.Menu)
    (tag : Cell n → Fin m) (V : Array Vec)
    (good : ∀ i, ok i (tag (q i)) = true)
    (weights : Label n → ℤ) (row : Label n → ℤ) (col : Fin m → ℤ)
    (cost : Fin m → ℤ)
    (menu : Label n → Finset (Fin k))
    (valid : ∀ j, (P j).valid)
    (geom : ∀ c, Block.val V (tag c).val = canon (pos n c))
    (rad : ∀ c, radius n c = cost (tag c))
    (w : ∀ i, weight n i = weights i)
    (sameMenu : ∀ i, menu i = used P i)
    (checks : ∀ j, Block.verify m V (P j) (L j) = true)
    (feas : ∀ i (s : Fin m), ok i s = true → (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + col s - weights i * cost s)
    (inj : Function.Injective (fun j => (P j).d))
    (bounded : ∀ j, (P j).d ≤ n*n)
    (target : (∑ i, row i) + (∑ c, col (tag c)) -
      ((∑ d ∈ range (n*n+1), parityCharge n d) +
        ∑ j, (((P j).due : ℤ) - parityCharge n (P j).d)) < 4*((cap:ℤ)+1)) :
    siteScore q ≤ cap := by
  apply place_deduction q cap row (fun c => col (tag c)) _ _ target
  let excess (d : ℕ) := penalty n q d - parityCharge n d
  let divs : Fin k ↪ ℕ := ⟨fun j => (P j).d,inj⟩
  have nonneg (d) : 0 ≤ excess d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have col_ok (i : Label n) :
      (∑ j, (P j).grant i (tag (q i)).val) ≤
        row i + col (tag (q i)) - weight n i * radius n (q i) := by
    rw [w,rad]
    have h := feas i (tag (q i)) (good i)
    rw [sameMenu,used,sum_filter] at h
    refine le_trans (sum_le_sum (fun j _ => ?_)) h
    by_cases e : (P j).touches i = true
    · rw [if_pos e]
    rw [if_neg e,Block.no_touch _ _ _ (Bool.eq_false_iff.mpr e)]
  have grant := sum_le_sum (s:=univ) (fun i _ => col_ok i)
  rw [sum_comm] at grant
  have sub : univ.map divs ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have minor : (∑ j, excess (divs j)) ≤ ∑ d ∈ range (n*n+1), excess d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have claim (j) : ((P j).due : ℤ) - parityCharge n (P j).d ≤
      (∑ i, (P j).grant i (tag (q i)).val) + excess (divs j) := by
    have h := Block.pay (P j) (checks j) (valid j) (fun c => (tag c).val)
      geom (fun c => (tag c).isLt) q
    rw [show divs j = (P j).d from rfl]
    unfold excess
    rw [← add_sub_assoc]
    linarith only [h]
  have local_all := sum_le_sum (s:=univ) (fun j _ => claim j)
  rw [sum_add_distrib] at local_all
  have bound := local_all.trans (add_le_add grant minor)
  unfold excess at bound
  simp only [sum_sub_distrib] at bound ⊢
  linarith only [bound]
end NinePriceLedger

/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace NinePriceLedger.Off60


open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2480, 3608, 1208, 6512, 1248, 3608, 4792, 4920, 1088, 7464, 1248, 8264, 4664, 3816, 1128, 11624, 3104, 4232, 5048, 7624, 928, 14024, 1008, 7056, 5176, 3608, 6104, 15568, 1248, 4232, 5832, 14824, 0, 12024, 0, 6240, 8584, 2408, 0, 15824, 1128, 7328, 2864, 6784, 0, 12024, 3504, 10824, 3184, 2048, 0, 23624, 0, 2192, 8424, 7056, 3608, 13704, 0, 5968, 2944, 14824, 0, 25104, 0, 2624, 9064, 6784, 3608, 15776, 0, 19920, 5048]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4324, 5096, 7676, 10504, 11508, 12656, 14856, 21276, 31408]
private def rad : Array ℤ := #[0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100, 128]
private def reps : Array Vec := #[
  (0, 0),
  (0, 2),
  (2, 2),
  (0, 4),
  (2, 4),
  (4, 4),
  (0, 6),
  (2, 6),
  (4, 6),
  (0, 8),
  (2, 8),
  (6, 6),
  (4, 8),
  (6, 8),
  (8, 8)]
private def tags : Array Orbit := #[14, 13, 12, 10, 9, 10, 12, 13, 14, 13, 11, 8, 7, 6, 7, 8, 11, 13, 12, 8, 5, 4, 3, 4, 5, 8, 12, 10, 7, 4, 2, 1, 2, 4, 7, 10, 9, 6, 3, 1, 0, 1, 3, 6, 9, 10, 7, 4, 2, 1, 2, 4, 7, 10, 12, 8, 5, 4, 3, 4, 5, 8, 12, 13, 11, 8, 7, 6, 7, 8, 11, 13, 14, 13, 12, 10, 9, 10, 12, 13, 14]
private def data : Array (Block 9) := #[
  ⟨28, 27, 55, none, #[7624, 6824, 6024, 4424, 3816, 2280, 1832, 1480, 688, 144, 24, 48, 0, 800, 3064], #[10824, 9864, 8904, 6984, 6216, 4200, 3592, 3080, 1808, 784, 504, 368, 0, 0, 1144], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 320, 544, 1480, 2664, 3120, 3720, 4824, 8504, 14800], #[2048, 1664, 1280, 512, 320, 32, 0, 64, 520, 1224, 1520, 1960, 2744, 5624, 10800], #[], 144, 28⟩,
  ⟨30, 29, 59, none, #[14024, 12936, 11848, 9672, 8776, 6376, 5640, 5000, 3344, 1936, 1528, 1264, 640, 0, 248], #[23624, 22152, 20680, 17736, 16456, 12904, 11784, 10760, 7952, 5392, 4600, 3952, 2560, 0, 997560], #[], 0, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 256, 464, 1352, 2488, 2928, 3512, 4584, 8184, 14368], #[2192, 1792, 1392, 592, 384, 48, 0, 48, 456, 1112, 1392, 1816, 2568, 5368, 10432], #[], 168, 30⟩,
  ⟨32, 31, 63, none, #[7056, 6288, 5520, 3984, 3408, 1968, 1552, 1232, 536, 88, 0, 56, 72, 1032, 3520], #[7056, 6288, 5520, 3984, 3408, 1968, 1552, 1232, 536, 88, 0, 56, 72, 1032, 3520], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5176, 4520, 3864, 2552, 2088, 984, 680, 472, 112, 0, 24, 192, 432, 1952, 5224], #[0, 432, 640, 832, 8696, 960, 1072, 1048, 1040, 1152, 1128, 960, 1048, 880, 800], #[], 1152, 20⟩,
  ⟨34, 33, 67, none, #[3608, 3064, 2520, 1432, 1080, 312, 120, 24, 0, 224, 360, 640, 1104, 3184, 7240], #[5968, 5264, 4560, 3152, 2640, 1392, 1040, 784, 280, 24, 0, 120, 264, 1544, 4480], #[], 88, 16⟩,
  ⟨35, 34, 69, none, #[6104, 5392, 4680, 3256, 2736, 1464, 1104, 840, 312, 32, 0, 112, 240, 1480, 4360], #[14824, 13704, 12584, 10344, 9416, 6920, 6152, 5480, 3728, 2224, 1784, 1488, 800, 0, 24], #[], 208, 24⟩,
  ⟨36, 35, 71, none, #[15568, 14424, 13280, 10992, 10040, 7472, 6680, 5984, 4160, 2584, 2120, 1800, 1064, 144, 0], #[0, 336, 576, 576, 816, 960, 720, 960, 9848, 768, 1008, 1248, 1152, 3080, 1344], #[], 1344, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 64, 224, 968, 1960, 2352, 2888, 3864, 7224, 13072], #[2624, 2176, 1728, 832, 576, 96, 0, 0, 264, 776, 1008, 1384, 2040, 4600, 9328], #[], 64, 36⟩,
  ⟨38, 37, 75, none, #[4232, 3640, 3048, 1864, 1464, 552, 312, 168, 0, 80, 168, 400, 768, 2608, 6328], #[6784, 6032, 5280, 3776, 3216, 1824, 1424, 1120, 472, 72, 0, 72, 120, 1160, 3760], #[], 144, 18⟩,
  ⟨39, 38, 77, none, #[5832, 5136, 4440, 3048, 2544, 1320, 976, 728, 248, 16, 0, 128, 288, 1608, 4600], #[0, 14592, 768, 1096, 1112, 1176, 7168, 1400, 1304, 3400, 1496, 1368, 1400, 1272, 1488], #[], 1496, 24⟩,
  ⟨40, 39, 79, none, #[14824, 13704, 12584, 10344, 9416, 6920, 6152, 5480, 3728, 2224, 1784, 1488, 800, 0, 24], #[19920, 18640, 17360, 14800, 13712, 10736, 9808, 8976, 6744, 4760, 4160, 3704, 2696, 1096, 0], #[], 24, 16⟩,
  ⟨21, 20, 41, some 62, #[4664, 4040, 3416, 2168, 1736, 728, 456, 280, 16, 0, 56, 256, 560, 2240, 5736], #[12024, 11016, 10008, 7992, 7176, 5016, 4360, 3800, 2384, 1216, 888, 704, 240, 0, 808], #[8424, 7584, 6744, 5064, 4416, 2760, 2272, 1880, 968, 304, 144, 128, 0, 600, 2584], 48, 12⟩,
  ⟨22, 21, 43, some 65, #[3816, 3256, 2696, 1576, 1208, 392, 184, 72, 0, 176, 296, 560, 992, 2992, 6936], #[6240, 5520, 4800, 3360, 2832, 1536, 1168, 896, 344, 40, 0, 104, 216, 1416, 4240], #[13704, 12232, 10984, 8712, 0, 5480, 4680, 4112, 2608, 1232, 896, 848, 232, 0, 664], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 160, 344, 1160, 2224, 2640, 3200, 4224, 7704, 13720], #[2408, 1984, 1560, 712, 480, 72, 0, 24, 360, 944, 1200, 1600, 2304, 4984, 9880], #[2944, 2464, 1984, 1024, 736, 160, 32, 0, 168, 584, 784, 1128, 1720, 4120, 8624], 96, 22⟩,
  ⟨24, 23, 47, some 71, #[11624, 10632, 9640, 7656, 6856, 4744, 4104, 3560, 2192, 1072, 760, 592, 160, 0, 920], #[15824, 14672, 13520, 11216, 10256, 7664, 6864, 6160, 4312, 2712, 2240, 1912, 1160, 200, 0], #[25104, 23368, 21728, 18928, 17480, 14000, 13192, 12000, 520, 7256, 6296, 5480, 4328, 200, 0], 776, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 48, 0, 120, 488, 672, 1000, 1560, 3880, 8272], #[7328, 6544, 5760, 4192, 3600, 2112, 1680, 1344, 600, 104, 0, 40, 24, 904, 3280], #[9064, 8192, 7320, 5576, 4896, 3144, 2624, 2200, 1192, 432, 240, 192, 0, 440, 2200], 48, 20⟩,
  ⟨26, 25, 51, some 77, #[4232, 3640, 3048, 1864, 1464, 552, 312, 168, 0, 80, 168, 400, 768, 2608, 6328], #[6784, 6032, 5280, 3776, 3216, 1824, 1424, 1120, 472, 72, 0, 72, 120, 1160, 3760], #[15776, 80, 12800, 10264, 9336, 6824, 80, 5192, 3584, 32, 1512, 1360, 672, 80, 0], 128, 12⟩,
  ⟨27, 26, 53, some 80, #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 88, 0, 32, 208, 464, 2024, 5352], #[12024, 11016, 10008, 7992, 7176, 5016, 4360, 3800, 2384, 1216, 888, 704, 240, 0, 808], #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 88, 0, 32, 208, 464, 2024, 5352], 32, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10], []⟩,
  ⟨[9, 10, 11], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], []⟩,
  ⟨[4, 5], [6, 7], []⟩,
  ⟨[8, 9], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[8, 9], [13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[10, 11, 12, 13], [13, 14], [8, 13, 14]⟩,
  ⟨[7], [10, 11, 12], [12]⟩,
  ⟨[8, 9], [9, 10, 11, 12], [1, 6, 9, 13, 14]⟩,
  ⟨[9], [13], [9]⟩]
private def allocation : Array (Array J) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[13],
  #[14],
  #[15],
  #[16],
  #[17],
  #[18],
  #[19],
  #[0],
  #[1],
  #[2],
  #[3],
  #[4],
  #[5],
  #[6],
  #[7],
  #[8],
  #[9],
  #[10],
  #[11],
  #[12],
  #[],
  #[13],
  #[],
  #[14],
  #[],
  #[15],
  #[],
  #[16],
  #[],
  #[17],
  #[],
  #[18],
  #[],
  #[19],
  #[],
  #[0],
  #[],
  #[1],
  #[],
  #[2],
  #[],
  #[3],
  #[13],
  #[4],
  #[],
  #[5, 14],
  #[],
  #[6],
  #[15],
  #[7],
  #[],
  #[8, 16],
  #[],
  #[9],
  #[17],
  #[10],
  #[],
  #[11, 18],
  #[],
  #[12],
  #[19]]
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell 9) := tags[9*c.1.val+c.2.val]!
private def row (i : Label 9) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label 9) := allocation[i.val]!.toList.toFinset

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (9*9+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : Label 9, (partialWeight coeff (i.val+1) 82 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 9) : weight 9 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos 9 c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius 9 c = cost (tag c) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify 15 reps (P j) (L j)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local0 : test 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local1 : test 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local2 : test 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local3 : test 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local4 : test 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local5 : test 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local6 : test 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local7 : test 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local8 : test 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local9 : test 9 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local10 : test 10 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local11 : test 11 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local12 : test 12 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local13 : test 13 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local14 : test 14 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local15 : test 15 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local16 : test 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local17 : test 17 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local18 : test 18 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local19 : test 19 = true := by decide +kernel
private theorem checked (j : J) : test j = true := by
  fin_cases j
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7
  · exact local8
  · exact local9
  · exact local10
  · exact local11
  · exact local12
  · exact local13
  · exact local14
  · exact local15
  · exact local16
  · exact local17
  · exact local18
  · exact local19

private def allowed (i : Label 9) (s : Orbit) : Bool :=
  decide (i.val ≠ 59 ∨ s.val < 14)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 59) < 128) :
    siteScore q ≤ 298622 := by
  have okc : ∀ c : Cell 9, radius 9 c < 128 → (tag c).val < 14 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 59
    · have e : i = 59 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298622 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end NinePriceLedger.Off60

/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace NinePriceLedger.Off72


open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2464, 3648, 1208, 6552, 1248, 3648, 4792, 4920, 1088, 7552, 1248, 8352, 4688, 3856, 1128, 11552, 3104, 4272, 5056, 7712, 928, 13920, 1008, 7096, 5192, 3648, 6144, 15424, 1248, 4272, 5872, 14720, 0, 11920, 0, 6280, 8672, 2392, 0, 15680, 1128, 7392, 2864, 6824, 0, 11920, 3544, 10912, 3184, 2032, 0, 25920, 0, 2176, 8512, 7096, 3648, 13600, 0, 6008, 2944, 14720, 0, 22976, 0, 2624, 9152, 6824, 3648, 15592, 0, 19776, 5056]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4340, 5096, 7636, 10504, 11468, 12616, 14768, 21380, 31552]
private def rad : Array ℤ := #[0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100, 128]
private def reps : Array Vec := #[
  (0, 0),
  (0, 2),
  (2, 2),
  (0, 4),
  (2, 4),
  (4, 4),
  (0, 6),
  (2, 6),
  (4, 6),
  (0, 8),
  (2, 8),
  (6, 6),
  (4, 8),
  (6, 8),
  (8, 8)]
private def tags : Array Orbit := #[14, 13, 12, 10, 9, 10, 12, 13, 14, 13, 11, 8, 7, 6, 7, 8, 11, 13, 12, 8, 5, 4, 3, 4, 5, 8, 12, 10, 7, 4, 2, 1, 2, 4, 7, 10, 9, 6, 3, 1, 0, 1, 3, 6, 9, 10, 7, 4, 2, 1, 2, 4, 7, 10, 12, 8, 5, 4, 3, 4, 5, 8, 12, 13, 11, 8, 7, 6, 7, 8, 11, 13, 14, 13, 12, 10, 9, 10, 12, 13, 14]
private def data : Array (Block 9) := #[
  ⟨28, 27, 55, none, #[7712, 6912, 6112, 4512, 3904, 2368, 1936, 1568, 736, 232, 72, 96, 0, 992, 3296], #[10912, 9952, 8992, 7072, 6304, 4288, 3696, 3168, 1856, 872, 552, 416, 0, 192, 1376], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 336, 544, 1440, 2664, 3080, 3680, 4736, 8608, 14944], #[2032, 1648, 1264, 496, 304, 16, 0, 48, 464, 1208, 1464, 1904, 2640, 5712, 10928], #[], 128, 28⟩,
  ⟨30, 29, 59, none, #[13920, 12832, 11744, 9568, 8672, 6272, 5552, 4896, 3200, 1832, 1384, 1120, 448, 0, 288], #[25920, 24448, 22976, 20032, 18752, 15200, 14096, 13056, 10208, 7688, 6856, 6208, 4768, 2400, 0], #[], 32, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 272, 464, 1312, 2488, 2888, 3472, 4496, 8288, 14512], #[2176, 1776, 1376, 576, 368, 32, 0, 32, 400, 1096, 1336, 1760, 2464, 5456, 10560], #[], 152, 30⟩,
  ⟨32, 31, 63, none, #[7096, 6328, 5560, 4024, 3448, 2008, 1608, 1272, 536, 128, 0, 56, 24, 1176, 3704], #[7096, 6328, 5560, 4024, 3448, 2008, 1608, 1272, 536, 128, 0, 56, 24, 1176, 3704], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5192, 4536, 3880, 2568, 2104, 1000, 712, 488, 88, 16, 0, 168, 360, 2072, 5384], #[0, 400, 640, 792, 8592, 960, 1032, 1048, 1040, 1112, 1128, 960, 1048, 880, 800], #[], 1128, 20⟩,
  ⟨34, 33, 67, none, #[3648, 3104, 2560, 1472, 1120, 352, 176, 64, 0, 264, 360, 640, 1056, 3328, 7424], #[6008, 5304, 4600, 3192, 2680, 1432, 1096, 824, 280, 64, 0, 120, 216, 1688, 4664], #[], 128, 16⟩,
  ⟨35, 34, 69, none, #[6144, 5432, 4720, 3296, 2776, 1504, 1160, 880, 312, 72, 0, 112, 192, 1624, 4544], #[14720, 13600, 12480, 10240, 9312, 6816, 6064, 5376, 3584, 2120, 1640, 1344, 608, 0, 64], #[], 208, 24⟩,
  ⟨36, 35, 71, none, #[15424, 14280, 13136, 10848, 9896, 7328, 6552, 5840, 3976, 2440, 1936, 1616, 832, 104, 0], #[0, 336, 576, 576, 816, 960, 720, 960, 7944, 768, 1008, 1208, 1152, 1256, 1304], #[], 1304, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 80, 224, 928, 1960, 2312, 2848, 3776, 7328, 13216], #[2624, 2176, 1728, 832, 576, 96, 16, 0, 224, 776, 968, 1344, 1952, 4704, 9472], #[], 96, 36⟩,
  ⟨38, 37, 75, none, #[4272, 3680, 3088, 1904, 1504, 592, 368, 208, 0, 120, 168, 400, 720, 2752, 6512], #[6824, 6072, 5320, 3816, 3256, 1864, 1480, 1160, 472, 112, 0, 72, 72, 1304, 3944], #[], 144, 18⟩,
  ⟨39, 38, 77, none, #[5872, 5176, 4480, 3088, 2584, 1360, 1032, 768, 248, 56, 0, 128, 240, 1752, 4784], #[0, 14488, 768, 1056, 1112, 1176, 7080, 1400, 1304, 1440, 1496, 1368, 1400, 1272, 1176], #[], 1496, 24⟩,
  ⟨40, 39, 79, none, #[14720, 13600, 12480, 10240, 9312, 6816, 6064, 5376, 3584, 2120, 1640, 1344, 608, 0, 64], #[19776, 18496, 17216, 14656, 13568, 10592, 9680, 8832, 6560, 4616, 3976, 3520, 2464, 1056, 0], #[], 64, 16⟩,
  ⟨21, 20, 41, some 62, #[4688, 4064, 3440, 2192, 1760, 752, 496, 304, 0, 24, 40, 240, 496, 2368, 5904], #[11920, 10912, 9904, 7888, 7072, 4912, 4272, 3696, 2240, 1112, 744, 560, 48, 0, 848], #[8512, 7672, 6832, 5152, 4504, 2848, 2376, 1968, 1016, 392, 192, 176, 0, 792, 2816], 72, 12⟩,
  ⟨22, 21, 43, some 65, #[3856, 3296, 2736, 1616, 1248, 432, 240, 112, 0, 216, 296, 560, 944, 3136, 7120], #[6280, 5560, 4840, 3400, 2872, 1576, 1224, 936, 344, 80, 0, 104, 168, 1560, 4424], #[13600, 12160, 10880, 8648, 0, 5376, 4632, 4008, 2464, 1168, 752, 704, 40, 0, 704], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 176, 344, 1120, 2224, 2600, 3160, 4136, 7808, 13864], #[2392, 1968, 1544, 696, 464, 56, 0, 8, 304, 928, 1144, 1544, 2200, 5072, 10008], #[2944, 2464, 1984, 1024, 736, 160, 48, 0, 128, 584, 744, 1088, 1632, 4224, 8768], 80, 22⟩,
  ⟨24, 23, 47, some 71, #[11552, 10560, 9568, 7584, 6784, 4672, 4048, 3488, 2080, 1000, 648, 480, 0, 32, 992], #[15680, 14528, 13376, 11072, 10112, 7520, 6736, 6016, 4128, 2568, 2056, 1728, 928, 160, 0], #[22976, 21240, 19600, 16800, 15352, 11872, 11080, 9872, 256, 5128, 4128, 3352, 2112, 0, 998056], 416, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 64, 0, 80, 488, 632, 960, 1472, 3984, 8416], #[7392, 6608, 5824, 4256, 3664, 2176, 1760, 1408, 624, 168, 24, 64, 0, 1072, 3488], #[9152, 8280, 7408, 5664, 4984, 3232, 2728, 2288, 1240, 520, 288, 240, 0, 632, 2432], 88, 20⟩,
  ⟨26, 25, 51, some 77, #[4272, 3680, 3088, 1904, 1504, 592, 368, 208, 0, 120, 168, 400, 720, 2752, 6512], #[6824, 6072, 5320, 3816, 3256, 1864, 1480, 1160, 472, 112, 0, 72, 72, 1304, 3944], #[15592, 0, 12616, 10120, 9152, 6640, 0, 5008, 3360, 1808, 1288, 1136, 400, 0, 272], 48, 12⟩,
  ⟨27, 26, 53, some 80, #[5056, 4408, 3760, 2464, 2008, 928, 648, 432, 56, 8, 0, 176, 384, 2136, 5504], #[11920, 10912, 9904, 7888, 7072, 4912, 4272, 3696, 2240, 1112, 744, 560, 48, 0, 848], #[5056, 4408, 3760, 2464, 2008, 928, 648, 432, 56, 8, 0, 176, 384, 2136, 5504], 8, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10, 11], []⟩,
  ⟨[9, 10, 11, 12], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], []⟩,
  ⟨[4, 5, 6], [6, 7], []⟩,
  ⟨[8, 9], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[8, 9, 10], [12, 13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[12, 13], [13, 14], [8, 13]⟩,
  ⟨[6, 7, 8], [10, 11, 12], [12]⟩,
  ⟨[8], [10], [1, 6, 13]⟩,
  ⟨[10], [13], [10]⟩]
private def allocation : Array (Array J) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[13],
  #[14],
  #[15],
  #[16],
  #[17],
  #[18],
  #[19],
  #[0],
  #[1],
  #[2],
  #[3],
  #[4],
  #[5],
  #[6],
  #[7],
  #[8],
  #[9],
  #[10],
  #[11],
  #[12],
  #[],
  #[13],
  #[],
  #[14],
  #[],
  #[15],
  #[],
  #[16],
  #[],
  #[17],
  #[],
  #[18],
  #[],
  #[19],
  #[],
  #[0],
  #[],
  #[1],
  #[],
  #[2],
  #[],
  #[3],
  #[13],
  #[4],
  #[],
  #[5, 14],
  #[],
  #[6],
  #[15],
  #[7],
  #[],
  #[8, 16],
  #[],
  #[9],
  #[17],
  #[10],
  #[],
  #[11, 18],
  #[],
  #[12],
  #[19]]
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell 9) := tags[9*c.1.val+c.2.val]!
private def row (i : Label 9) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label 9) := allocation[i.val]!.toList.toFinset

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (9*9+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : Label 9, (partialWeight coeff (i.val+1) 82 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 9) : weight 9 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos 9 c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius 9 c = cost (tag c) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify 15 reps (P j) (L j)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local0 : test 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local1 : test 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local2 : test 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local3 : test 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local4 : test 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local5 : test 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local6 : test 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local7 : test 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local8 : test 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local9 : test 9 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local10 : test 10 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local11 : test 11 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local12 : test 12 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local13 : test 13 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local14 : test 14 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local15 : test 15 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local16 : test 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local17 : test 17 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local18 : test 18 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local19 : test 19 = true := by decide +kernel
private theorem checked (j : J) : test j = true := by
  fin_cases j
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7
  · exact local8
  · exact local9
  · exact local10
  · exact local11
  · exact local12
  · exact local13
  · exact local14
  · exact local15
  · exact local16
  · exact local17
  · exact local18
  · exact local19

private def allowed (i : Label 9) (s : Orbit) : Bool :=
  decide (i.val ≠ 71 ∨ s.val < 14)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 71) < 128) :
    siteScore q ≤ 298768 := by
  have okc : ∀ c : Cell 9, radius 9 c < 128 → (tag c).val < 14 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 71
    · have e : i = 71 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298768 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end NinePriceLedger.Off72

/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace NinePriceLedger.Inner80


open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2480, 3648, 1208, 6528, 1248, 3648, 4792, 4920, 1088, 7552, 1248, 8352, 4688, 3856, 1128, 11712, 3104, 4272, 5048, 7712, 928, 14112, 1008, 7072, 5176, 3648, 6120, 15776, 1248, 4272, 5848, 15008, 0, 12112, 0, 6256, 8672, 2408, 0, 16032, 1128, 7392, 2864, 6800, 0, 12112, 3544, 10912, 3184, 2048, 0, 26272, 0, 2192, 8512, 7072, 3648, 13792, 0, 5984, 2944, 15008, 0, 25432, 0, 2624, 9152, 6800, 3648, 15904, 0, 17312, 5048]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4324, 5096, 7636, 10504, 11492, 12616, 14768, 21188, 31200]
private def rad : Array ℤ := #[0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100, 128]
private def reps : Array Vec := #[
  (0, 0),
  (0, 2),
  (2, 2),
  (0, 4),
  (2, 4),
  (4, 4),
  (0, 6),
  (2, 6),
  (4, 6),
  (0, 8),
  (2, 8),
  (6, 6),
  (4, 8),
  (6, 8),
  (8, 8)]
private def tags : Array Orbit := #[14, 13, 12, 10, 9, 10, 12, 13, 14, 13, 11, 8, 7, 6, 7, 8, 11, 13, 12, 8, 5, 4, 3, 4, 5, 8, 12, 10, 7, 4, 2, 1, 2, 4, 7, 10, 9, 6, 3, 1, 0, 1, 3, 6, 9, 10, 7, 4, 2, 1, 2, 4, 7, 10, 12, 8, 5, 4, 3, 4, 5, 8, 12, 13, 11, 8, 7, 6, 7, 8, 11, 13, 14, 13, 12, 10, 9, 10, 12, 13, 14]
private def data : Array (Block 9) := #[
  ⟨28, 27, 55, none, #[7712, 6912, 6112, 4512, 3904, 2368, 1920, 1568, 736, 232, 96, 96, 0, 800, 2944], #[10912, 9952, 8992, 7072, 6304, 4288, 3680, 3168, 1856, 872, 576, 416, 0, 0, 1024], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 320, 544, 1440, 2664, 3104, 3680, 4736, 8416, 14592], #[2048, 1664, 1280, 512, 320, 32, 0, 64, 480, 1224, 1504, 1920, 2656, 5536, 10592], #[], 144, 28⟩,
  ⟨30, 29, 59, none, #[14112, 13024, 11936, 9760, 8864, 6464, 5728, 5088, 3392, 2024, 1600, 1312, 640, 0, 128], #[26272, 24800, 23328, 20384, 19104, 15552, 14432, 13408, 10560, 8040, 7232, 6560, 5120, 2560, 0], #[], 32, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 256, 464, 1312, 2488, 2912, 3472, 4496, 8096, 14160], #[2192, 1792, 1392, 592, 384, 48, 0, 48, 416, 1112, 1376, 1776, 2480, 5280, 10224], #[], 168, 30⟩,
  ⟨32, 31, 63, none, #[7072, 6304, 5536, 4000, 3424, 1984, 1568, 1248, 512, 104, 0, 32, 0, 960, 3328], #[7072, 6304, 5536, 4000, 3424, 1984, 1568, 1248, 512, 104, 0, 32, 0, 960, 3328], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5176, 4520, 3864, 2552, 2088, 984, 680, 472, 72, 0, 8, 152, 344, 1864, 5016], #[0, 400, 640, 792, 8784, 960, 1032, 5208, 1040, 1112, 1104, 960, 1024, 880, 800], #[], 1112, 20⟩,
  ⟨34, 33, 67, none, #[3648, 3104, 2560, 1472, 1120, 352, 160, 64, 0, 264, 384, 640, 1056, 3136, 7072], #[5984, 5280, 4576, 3168, 2656, 1408, 1056, 800, 256, 40, 0, 96, 192, 1472, 4288], #[], 128, 16⟩,
  ⟨35, 34, 69, none, #[6120, 5408, 4696, 3272, 2752, 1480, 1120, 856, 288, 48, 0, 88, 168, 1408, 4168], #[15008, 13888, 12768, 10528, 9600, 7104, 6336, 5664, 3872, 2408, 1952, 1632, 896, 96, 0], #[], 280, 24⟩,
  ⟨36, 35, 71, none, #[15776, 14632, 13488, 11200, 10248, 7680, 6888, 6192, 4328, 2792, 2312, 1968, 1184, 264, 0], #[0, 336, 600, 576, 840, 1080, 720, 984, 10112, 768, 1032, 1368, 1272, 1416, 1464], #[], 1464, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 64, 224, 928, 1960, 2336, 2848, 3776, 7136, 12864], #[2624, 2176, 1728, 832, 576, 96, 0, 0, 224, 776, 992, 1344, 1952, 4512, 9120], #[], 64, 36⟩,
  ⟨38, 37, 75, none, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 120, 192, 400, 720, 2560, 6160], #[6800, 6048, 5296, 3792, 3232, 1840, 1440, 1136, 448, 88, 0, 48, 48, 1088, 3568], #[], 120, 18⟩,
  ⟨39, 38, 77, none, #[5848, 5152, 4456, 3064, 2560, 1336, 992, 744, 224, 32, 0, 104, 216, 1536, 4408], #[0, 14680, 768, 1056, 1088, 1176, 7256, 1376, 1280, 3488, 1472, 1368, 1376, 1272, 1408], #[], 1472, 24⟩,
  ⟨40, 39, 79, none, #[15008, 13888, 12768, 10528, 9600, 7104, 6336, 5664, 3872, 2408, 1952, 1632, 896, 96, 0], #[17312, 16032, 14752, 12192, 11104, 8128, 7200, 6368, 4096, 2152, 1536, 1056, 0, 998400, 997184], #[], 160, 16⟩,
  ⟨21, 20, 41, some 62, #[4688, 4064, 3440, 2192, 1760, 752, 480, 304, 0, 24, 64, 240, 496, 2176, 5552], #[12112, 11104, 10096, 8080, 7264, 5104, 4448, 3888, 2432, 1304, 960, 752, 240, 0, 688], #[8512, 7672, 6832, 5152, 4504, 2848, 2360, 1968, 1016, 392, 216, 176, 0, 600, 2464], 72, 12⟩,
  ⟨22, 21, 43, some 65, #[3856, 3296, 2736, 1616, 1248, 432, 224, 112, 0, 216, 320, 560, 944, 2944, 6768], #[6256, 5536, 4816, 3376, 2848, 1552, 1184, 912, 320, 56, 0, 80, 144, 1344, 4048], #[13792, 12352, 11072, 8840, 0, 5568, 4808, 40, 2656, 1360, 992, 896, 256, 0, 544], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 160, 344, 1120, 2224, 2624, 3160, 4136, 7616, 13512], #[2408, 1984, 1560, 712, 480, 72, 0, 24, 320, 944, 1184, 1560, 2216, 4896, 9672], #[2944, 2464, 1984, 1024, 736, 160, 32, 0, 128, 584, 768, 1088, 1632, 4032, 8416], 96, 22⟩,
  ⟨24, 23, 47, some 71, #[11712, 10720, 9728, 7744, 6944, 4832, 4192, 3648, 2240, 1160, 832, 640, 160, 0, 800], #[16032, 14880, 13728, 11424, 10464, 7872, 7072, 6368, 4480, 2920, 2432, 2080, 1280, 320, 0], #[25432, 23696, 22032, 19256, 17784, 14208, 13520, 12304, 544, 7584, 6584, 5648, 4448, 2104, 0], 800, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 48, 0, 80, 488, 656, 960, 1472, 3792, 8064], #[7392, 6608, 5824, 4256, 3664, 2176, 1744, 1408, 624, 168, 48, 64, 0, 880, 3136], #[9152, 8280, 7408, 5664, 4984, 3232, 2712, 2288, 1240, 520, 312, 240, 0, 440, 2080], 96, 20⟩,
  ⟨26, 25, 51, some 77, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 120, 192, 400, 720, 2560, 6160], #[6800, 6048, 5296, 3792, 3232, 1840, 1440, 1136, 448, 88, 0, 48, 48, 1088, 3568], #[15904, 120, 12928, 10432, 9488, 6952, 120, 5344, 3696, 72, 1648, 1448, 736, 120, 0], 168, 12⟩,
  ⟨27, 26, 53, some 80, #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 48, 0, 16, 168, 376, 1936, 5144], #[12112, 11104, 10096, 8080, 7264, 5104, 4448, 3888, 2432, 1304, 960, 752, 240, 0, 688], #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 48, 0, 16, 168, 376, 1936, 5144], 16, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10, 11], []⟩,
  ⟨[9, 10, 11, 12], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], []⟩,
  ⟨[4, 5], [6, 7], []⟩,
  ⟨[8], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], []⟩,
  ⟨[13, 14], [12], []⟩,
  ⟨[8, 9, 10], [13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[11, 12, 13], [13, 14], [8, 14]⟩,
  ⟨[6, 7, 8], [10, 11, 12], [12]⟩,
  ⟨[8, 9], [9, 10, 11, 12], [1, 6, 9, 13, 14]⟩,
  ⟨[9], [13], [9]⟩]
private def allocation : Array (Array J) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[13],
  #[14],
  #[15],
  #[16],
  #[17],
  #[18],
  #[19],
  #[0],
  #[1],
  #[2],
  #[3],
  #[4],
  #[5],
  #[6],
  #[7],
  #[8],
  #[9],
  #[10],
  #[11],
  #[12],
  #[],
  #[13],
  #[],
  #[14],
  #[],
  #[15],
  #[],
  #[16],
  #[],
  #[17],
  #[],
  #[18],
  #[],
  #[19],
  #[],
  #[0],
  #[],
  #[1],
  #[],
  #[2],
  #[],
  #[3],
  #[13],
  #[4],
  #[],
  #[5, 14],
  #[],
  #[6],
  #[15],
  #[7],
  #[],
  #[8, 16],
  #[],
  #[9],
  #[17],
  #[10],
  #[],
  #[11, 18],
  #[],
  #[12],
  #[19]]
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell 9) := tags[9*c.1.val+c.2.val]!
private def row (i : Label 9) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label 9) := allocation[i.val]!.toList.toFinset

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (9*9+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : Label 9, (partialWeight coeff (i.val+1) 82 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 9) : weight 9 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos 9 c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius 9 c = cost (tag c) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify 15 reps (P j) (L j)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local0 : test 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local1 : test 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local2 : test 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local3 : test 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local4 : test 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local5 : test 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local6 : test 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local7 : test 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local8 : test 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local9 : test 9 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local10 : test 10 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local11 : test 11 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local12 : test 12 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local13 : test 13 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local14 : test 14 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local15 : test 15 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local16 : test 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local17 : test 17 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local18 : test 18 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem local19 : test 19 = true := by decide +kernel
private theorem checked (j : J) : test j = true := by
  fin_cases j
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7
  · exact local8
  · exact local9
  · exact local10
  · exact local11
  · exact local12
  · exact local13
  · exact local14
  · exact local15
  · exact local16
  · exact local17
  · exact local18
  · exact local19

private def allowed (i : Label 9) (s : Orbit) : Bool :=
  decide (i.val ≠ 79 ∨ s.val < 13)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 79) < 100) :
    siteScore q ≤ 298534 := by
  have okc : ∀ c : Cell 9, radius 9 c < 100 → (tag c).val < 13 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 79
    · have e : i = 79 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298534 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end NinePriceLedger.Inner80

namespace NinePriceLedger
def corner (s : Cell 9) : Prop :=
  (s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 0 ∨ s.2 = 8)
def rim (s : Cell 9) : Prop := corner s ∨
  ((s.1 = 0 ∨ s.1 = 8) ∧ (s.2 = 1 ∨ s.2 = 7)) ∨
  ((s.2 = 0 ∨ s.2 = 8) ∧ (s.1 = 1 ∨ s.1 = 7))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem location9 (q : Label 9 ≃ Cell 9) (score : 298864 ≤ siteScore q) :
    corner (q 59) ∧ corner (q 71) ∧ rim (q 79) := by
  have a : ∀ s : Cell 9, 128 ≤ radius 9 s → corner s := by unfold corner; decide +kernel
  have b : ∀ s : Cell 9, 100 ≤ radius 9 s → rim s := by unfold rim corner; decide +kernel
  refine ⟨a _ (le_of_not_gt ?_),a _ (le_of_not_gt ?_),b _ (le_of_not_gt ?_)⟩
  · intro t; have := Off60.cap q t; omega
  · intro t; have := Off72.cap q t; omega
  · intro t; have := Inner80.cap q t; omega
end NinePriceLedger

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1.H1 := by
  exact NinePriceLedger.location9
