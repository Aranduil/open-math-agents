import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
/- Delacorte upper bound on the eight by eight grid, label 24 at seat 57.
Credit @Magicalliuning, AI-assisted. The framing follows @damred, the
divisor formula follows @thehalvo. Pavlovsky reported the numerical value
in 2015. The supply of integer tables is untrusted. All group memberships,
potential transitions and row inequalities are checked below. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace TileVariance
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

end TileVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace TileEight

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
  have h := TileVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end TileEight

namespace TileEight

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

end TileEight

namespace TileEight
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
end TileEight

namespace TileEight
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
end TileEight

namespace TileEight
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
end TileEight

namespace TileEight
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
end TileEight

/- A maximization ledger indexed by the partial sum of one coordinate.
Only values of the potential on feasible prefix sums are used. -/
namespace TileEight.Pack
open Finset

abbrev Matrix := Array (ℕ × ℕ)
def get (t : Matrix) (i s : ℕ) := let f := t[i]?.getD (0,0); (f.2 >>> (s*f.1)) % (2^f.1)

structure Axis where
  rows : Matrix
  pot : Matrix
  margin : ℤ

def step (n : ℕ) (p : Axis) (j : ℕ) : Bool :=
  (List.range (j*(n-1)+1)).all fun z =>
    (List.range n).all fun y =>
      decide (get p.pot j z + get p.rows j y ≤ get p.pot (j+1) (z+y))

def last (n k : ℕ) (p : Axis) (rate bias : ℤ) : Bool :=
  (List.range (k*(n-1)+1)).all fun z =>
    decide ((get p.pot k z : ℤ) ≤ p.margin + rate * (bias + 2*(z:ℤ))^2)

def verified (n k : ℕ) (p : Axis) (rate bias : ℤ) :=
  (List.range k).all (step n p) && last n k p rate bias

theorem axis_bound (n k : ℕ) (p : Axis) (rate bias : ℤ) (c : ℕ → Fin n)
    (v : verified n k p rate bias = true) :
    (∑ j ∈ range k, (get p.rows j (c j).val : ℤ)) ≤
      p.margin + rate * (bias + 2 * ∑ j ∈ range k, ((c j).val : ℤ))^2 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  let Z (t : ℕ) := ∑ j ∈ range t, (c j).val
  have small (t) : Z t < t*(n-1)+1 := by
    have h : Z t ≤ ∑ _j ∈ range t, (n-1) :=
      sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (c j).isLt)
    simp only [sum_const,card_range,smul_eq_mul] at h
    omega
  have partSum (t) (ht : t ≤ k) :
      (∑ j ∈ range t, get p.rows j (c j).val) ≤ get p.pot t (Z t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have q := List.all_eq_true.mp a t (List.mem_range.mpr ht)
      have r := List.all_eq_true.mp q (Z t) (List.mem_range.mpr (small t))
      have u := of_decide_eq_true (List.all_eq_true.mp r _ (List.mem_range.mpr (c t).isLt))
      rw [sum_range_succ,show Z (t+1) = Z t + (c t).val by unfold Z; rw [sum_range_succ]]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans u
  have z := of_decide_eq_true (List.all_eq_true.mp b (Z k) (List.mem_range.mpr (small k)))
  have r := (Int.ofNat_le.mpr (partSum k le_rfl)).trans z
  simpa only [Z,Nat.cast_sum] using r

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
  slot : ℕ × ℕ
  X : Axis
  Y : Axis
namespace Band
variable [NeZero n] (b : Band n)
def count := b.free.size
def tile (j : ℕ) := b.free[j]?.getD 0
def index (i : Label n) := (b.slot.2 >>> (b.slot.1*i.val)) % (2^b.slot.1)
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

def verify : Bool := verified n b.count b.X b.rate b.bX && verified n b.count b.Y b.rate b.bY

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

theorem axis_eq {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) (ok : obey pins q) (axis : Cell n → Fin n) :
    (∑ i ∈ group n b.d, coord n (axis (q i))) =
      b.bias pins axis + 2 * ∑ j ∈ range b.count, ((axis (q (b.tile j))).val : ℤ) := by
  have t (i) (hi : i ∈ b.frozen) : q i = (seat pins i).getD (0,0) := by
    have ht := a.2.2.2.2.2.2.1 i hi
    cases hs : seat pins i with
    | none => simp [hs] at ht
    | some s => exact ok i s hs
  rw [a.2.2.1,sum_union a.2.2.2.1,b.sum_tiles a]
  rw [sum_congr rfl (fun i hi => congrArg (fun s => coord n (axis s)) (t i hi))]
  simp only [coord,bias,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum]
  ring

theorem paid {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) (ok : obey pins q) (v : b.verify = true) :
    (∑ i, b.grant i (q i)) ≤
      b.X.margin + b.Y.margin + scale*penalty n q b.d := by
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp v
  have h := axis_bound _ _ _ _ _ (fun j => (q (b.tile j)).1) c
  have f := axis_bound _ _ _ _ _ (fun j => (q (b.tile j)).2) d
  have hX := b.axis_eq a q ok x
  have hY := b.axis_eq a q ok y
  unfold x at hX; unfold y at hY
  rw [b.total a,penalty,if_pos a.2.1,
      hX,hY,←mul_assoc,←a.1,mul_add]
  rw [a.2.2.2.2.2.2.2.1] at h
  rw [a.2.2.2.2.2.2.2.2] at f
  unfold x at h; unfold y at f
  linarith only [h,f]

end Band
end TileEight.Pack

namespace TileEight.Pack
open Finset
variable {n m : ℕ} [NeZero n]

/-- Joining the coordinate accounts with one integral assignment cover.
The menu is only a subset. Omitting a nonnegative grant is safe. -/
theorem account (q : Label n ≃ Cell n) (scale : ℤ) (positive : 0 < scale)
    (pins : Array (Option (Cell n))) (ob : obey pins q)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m))
    (diverse : Function.Injective fun j => (b j).d)
    (bounded : ∀ j, (b j).d ≤ n*n)
    (valid : ∀ j, (b j).accurate pins scale)
    (verify : ∀ j, (b j).verify = true)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i))
    (cap : ℕ)
    (total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d)) -
        scale * (∑ d ∈ range (n*n+1), parityCharge n d) < scale * (4*((cap:ℤ)+1))) :
    siteScore q ≤ cap := by
  let mapD : Fin m ↪ ℕ := ⟨fun j => (b j).d,diverse⟩
  let diff (d) := penalty n q d - parityCharge n d
  have nn (d) : 0 ≤ diff d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have sub : univ.map mapD ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have small : (∑ j, diff (mapD j)) ≤ ∑ d ∈ range (n*n+1), diff d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nn d)
  have allowed (i) : scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have all := sum_le_sum (s:=univ) (fun i _ => allowed i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp q col,sum_comm] at all
  have paid (j) : (∑ i, (b j).grant i (q i)) ≤
      ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d) +
      scale * diff (mapD j) := by
    have u := Band.paid _ (valid j) q ob (verify j)
    rw [show mapD j = (b j).d from rfl]
    unfold diff; linarith only [u]
  have bill := sum_le_sum (s:=univ) (fun j _ => paid j)
  rw [sum_add_distrib,← mul_sum] at bill
  have full := mul_le_mul_of_nonneg_left small positive.le
  unfold diff at full bill
  simp only [sum_sub_distrib] at full bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n*n+1), penalty n q d <
      4*((cap:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ positive.le
    linarith only [all,bill,full,total]
  apply place_deduction q cap (fun _ => 0) (fun _ => 0) (-4*((cap:ℤ)+1)+1)
  · simp only [zero_add,zero_sub,sum_neg_distrib];omega
  · simp only [sum_const_zero];omega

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
end TileEight.Pack

namespace TileEight.Eight
open Finset

abbrev Layout := Equiv.Perm (Fin 64)
def physical (q : Layout) : Label 8 ≃ Cell 8 := q.trans (finProdFinEquiv (m:=8) (n:=8)).symm
def X (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
def Y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
def mults (d : ℕ) := univ.filter (fun i : Fin 64 => d ∣ i.val+1)
def weight8 (i : Fin 64) : ℤ :=
  ∑ d ∈ Icc 1 32, if i ∈ mults d then (d.totient : ℤ)*((mults d).card:ℤ) else 0
def objective (q : Layout) :=
  (∑ i, weight8 i * ((X (q i))^2+(Y (q i))^2)) -
    ∑ d ∈ Icc 1 32, (d.totient:ℤ) * ((∑ i ∈ mults d, X (q i))^2 + (∑ i ∈ mults d, Y (q i))^2)

theorem placed {q : Layout} {i k : Fin 64} (h : q i = k) :
    physical q i = (finProdFinEquiv (m:=8) (n:=8)).symm k := by change (finProdFinEquiv (m:=8) (n:=8)).symm (q i) = _;rw [h]

theorem indexed (q : Layout) (i : Fin 64) :
    8*(physical q i).1.val+(physical q i).2.val = (q i).val := by
  have h : ∀ k : Fin 64, 8*(((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).1.val) +
      ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).2.val = k.val := by decide +kernel
  exact h _

theorem axisX (q : Layout) (i : Fin 64) : X (q i) = coord 8 (physical q i).1 := by
  have p : ∀ k : Fin 64, X k = coord 8 ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).1 := by decide +kernel
  exact p _
theorem axisY (q : Layout) (i : Fin 64) : Y (q i) = coord 8 (physical q i).2 := by
  have p : ∀ k : Fin 64, Y k = coord 8 ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).2 := by decide +kernel
  exact p _

theorem reduce_range (f : ℕ → ℤ) (u : ℕ → ℤ)
    (h : ∀ d ∈ range (8*8+1), f d = if 1 < 8*8/d then u d else 0) :
    (∑ d ∈ range (8*8+1), f d) = ∑ d ∈ Icc 1 32, u d := by
  rw [sum_congr rfl h, ← sum_filter]
  have a : (range (8*8+1)).filter (fun d => 1 < 8*8/d) = Icc 1 32 := by decide +kernel
  rw [a]

theorem mass8 (i : Fin 64) : weight8 i = weight 8 i := by
  symm
  apply reduce_range
  intro d _
  have e : (mults d).card = 8*8/d := group_card 8 d
  rw [e]
  simp only [mults,mem_filter,mem_univ,true_and,mass]
  split <;> split <;> rfl

theorem form (q : Layout) :
    objective q = (∑ i, weight 8 i * radius 8 (physical q i)) -
      ∑ d ∈ range (8*8+1), penalty 8 (physical q) d := by
  unfold objective
  simp only [mass8,axisX,axisY,radius]
  congr 1
  symm
  apply reduce_range
  intro d _
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem cap (q : Layout) (h : siteScore (physical q) ≤ 137617) : objective q ≤ 550468 := by
  let p := physical q
  let A (i j : Label 8) : ℤ := (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (p i) (p j)
  let f (i j : Label 8) : ℤ := if i < j then A i j else 0
  have spl (i j : Label 8) : A i j = f i j + f j i := by
    rcases lt_trichotomy i j with u|u|u
    · simp [f,u,not_lt.mpr u.le]
    · subst j; simp [f,A,dst]
    · simp only [f,if_neg (not_lt.mpr u.le),if_pos u,zero_add]
      unfold A dst;rw [Nat.gcd_comm];ring
  have ordered : (∑ i, ∑ j, A i j) = 2 * (∑ i, ∑ j, f i j) := by
    have t : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
    simp only [spl,sum_add_distrib,t,two_mul]
  have ar := ordered_eq 8 p (fun d _ => group_card _ _)
  have geom (i j : Label 8) :
      (coord 8 (p i).1 - coord 8 (p j).1)^2 + (coord 8 (p i).2 - coord 8 (p j).2)^2 =
      4 * dst (p i) (p j) := by unfold coord dst; ring
  simp only [geom,mul_left_comm _ (4:ℤ),←mul_sum] at ar
  have t : 4 * (∑ i, ∑ j, A i j) = 2 * objective q := by rw [form]; exact ar
  rw [as_nat] at h
  change (∑ i, ∑ j, A i j).toNat / 2 ≤ 137617 at h
  omega

end TileEight.Eight

namespace TileEight.Pack.Common
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private def ix (s : S) := 8*s.1.val+s.2.val
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
end TileEight.Pack.Common

namespace TileEight.Pack.D11e83a0c9003
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 25
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,1280,1680,3392,1920,6576,2352,7328,4480,7905,(-5808),48720,(-6464),9050,12142,9773,(-6464),17460,(-4496),18364,13600,7476,(-8032),76368,5295,7692,9968,17825,(-4704),108976,(-3680),15804,6272,3296,8528,105840,0,4976,5936,22156,0,25225,0,14518,19551,3328,0,113680,2352,15538,5744,14944,0,20774,7508,22352,7328,5088,0,138768,0,5344,20530,16337]
private noncomputable def cols : Array ℤ := #[0,45262,30902,24672,24672,30848,45310,0,45325,24673,14432,9920,9920,14432,24672,45728,30848,14432,6144,2560,2560,6144,14432,0,24672,9920,2560,512,512,2560,9920,24672,24672,9920,2560,512,512,2560,9920,24672,30848,14432,6144,2560,2560,6144,14432,30903,44844,24802,14432,9920,9920,14432,24707,45247,0,0,30902,24672,24672,30848,45310,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,none,none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (i : I) (s : S) : Bool := (i != 41 || !([1,6,8,48,55,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[],#[1],#[2],#[3],#[4],#[],#[6],#[7],#[8],#[1,9],#[10],#[0,2,11],#[12],#[3,13],#[14],#[4,15],#[16],#[],#[18],#[6,19],#[2,20],#[7,21],#[22],#[],#[23],#[1,9,24],#[4],#[10],#[],#[],#[],#[12],#[6],#[1,3,13],#[],#[0,7,14],#[],#[4,15],#[2,8],#[16],#[],#[],#[],#[3,18],#[10],#[6,19],#[],#[0,2,11,20],#[4],#[1,7,21],#[12],#[22],#[],#[],#[],#[23],#[2,14],#[1,9,24]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-24),(-26),#[5,17,41,53],{59,29,47,35,23,11},(3, 3586915276633066760648017706227122596019593932930412464420),⟨#[(9, 5199430006383747584),(9, 1118799741266935939530),(12, 45215344284112353116101749074),(9, 1774927162140900000017)],#[(1, 0),(9, 5199430006383747584),(10, 169206674652978401202764575081894204620434890),(12, 17793412669761258585439715436658090757792336105111763289801032317036223953034012),(12, 371058156189208788748704599678332735522214120440316951917198272191065925041023534814189882551269913521197)],3420⟩,⟨#[(9, 2889083397509038080),(11, 165087173960011299680598135),(11, 177182316317982141983439047),(10, 1149727516285715699892224)],#[(1, 0),(9, 2889083397509038080),(11, 24950838948054442920908860993864221901835326765175),(12, 16388864524058892918825749246366681403215125400163993819677020137002458935058750),(12, 453244481937081197327073070910429840222519501251389087702129503496747892089415134406829319058722607980862)],2296⟩⟩,
  ⟨8,16,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(11, 281363753431391132003016704),(10, 743318024123203888717427),(12, 61409079586021729163746987045),(13, 10382632508911064934934488289376),(9, 2753943607528275458344)],#[(1, 0),(1, 0),(11, 42518488278617455097638416784523733718136007892992),(12, 18024544411095197951355577212194876674478245074339150771797682772238833302205043),(13, 212860306945483543540879932173282250137318820988657385502625131238871608321267023437853964913553943523128681402008),(14, 31511504581121670426876651008122707531855646118875897825732790349571737145714731936304942676329324444940218129301234082677715443231821717864850975563512),(14, 10288306318009273879922725228781967036203721293639003044486577584494312702315215721710142512089908519398368393756256163233796724336292348656245198276204479042115890759415578258120736)],10152⟩,⟨#[(1, 0),(11, 25945440164767029618348),(10, 957213991400861443228458),(12, 61254299344837292784119774302),(13, 10818440606323343640133304987921),(10, 718501366218268472760928)],#[(1, 0),(1, 0),(11, 3920764064556662587677356564418420073626429100),(12, 5864026729705051930828927466089587135720772264088549344299962015757306959849942),(13, 149424735827266856012659967991980826098149271803852575077611083548299066268561135022347964060381410312177072903732),(14, 26677912237031713075137190486888112308495890051326428595297869163162352693071846989176050816704478414515511055551196531365491868456856845968945011844933),(14, 9070549178798824826836383213056991638146481845390632673978712743144505096046833429715352855138974267624100915382287058794654286550071985362618975128441356984977929331957900167965093)],10661⟩⟩,
  ⟨9,24,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(10, 680888461725941708800),(9, 17190335388923688),(10, 900489983057530931701760),(11, 169639243739867639429854176),(12, 47459562724624569122972580065),(11, 236911717777431281460577600)],#[(1, 0),(10, 680888461725941708800),(11, 6581934966325743951823747505849441902325903656),(11, 2631844586721212391235937495196802179568870082192141456176381675681067304),(12, 263814515467923118523979589607316217690056342245019089590780473913864696417482349501112895826343228695816),(13, 403550304192822768771956631251786181706520026486691027895594494530764454091129268415307236970793804570261659266863883844194753423721573576169),(13, 1360135878770099738244260665002532786163175330898761065681921509049276565368383295293718242530605065621695822318373666507371592458374593438453419062417323133576714056489)],6617⟩,⟨#[(10, 722434168288472320000),(8, 11665408),(10, 203393839563527997377238),(11, 149980034053265143913215442),(12, 51522488837981801727505308761),(11, 161775401028672104566687443)],#[(1, 0),(10, 722434168288472320000),(10, 852899956884174829682992986419333694081024),(11, 594895565526960040097371044429068607352298375196539221477169064997176022),(12, 163002620569118548263179334428495882307233985042992715128114709906934741918180185931485068554509682321576),(13, 356096888539099913235712476088454301876239351511185857459946866584567308091056514723321519984932167090734470909091517810957571162917573653761),(13, 1128151775854375326439045509992859694049283967168099097508315637360469415695300495476727168336541346678666578084416249991210210436393401535812466485777148718635058518996)],6790⟩⟩,
  ⟨10,16,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 609774934343730005016068),(10, 874118181414637721962725),(7, 67538481122902706),(10, 659368049268443626120750)],#[(1, 0),(10, 609774934343730005016068),(11, 28695925269315480318516172757414935480562624176873),(11, 4747277040677699481986452036064024867229584848509940606011218779142927131),(12, 270655411100269935175921504641902040634187011421587995143798324043451238108838816858901330974637101958473)],1934⟩,⟨#[(10, 535398300553342809013701),(10, 875282694058785879771768),(7, 66694328531255305),(10, 659015300324030205349477)],#[(1, 0),(10, 535398300553342809013701),(11, 27280117815172659169400512898462197269932443679805),(11, 4529856814747430622693150700975153497084557953832507789946337864718746694),(11, 975661289687050228938704622506863181793164058185172545561297068504123960782818621683045286489771)],1925⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17987310573965795767746560),(9, 3539451031115475910527),(9, 4620710844295151616),(6, 158368942669860),(7, 71899298721185791)],#[(1, 0),(12, 17987310573965795767746560),(13, 2350919641690175849542354630939144500710147929717749834111),(13, 5820595136136507381833008149870436145639009960476745181578784965613219720886179586431),(13, 15764021222724485456723211363825317798695685326485812330639224716583616739128670140547763438945197839407878529443),(13, 50846758902339166005123682768930423299892636133282461416011252582108886759422730214943001003399873619574192994830078571476824436468004962850)],4698⟩,⟨#[(12, 17987310573965795767746560),(9, 3225243889972065516381),(9, 4620710844295151616),(6, 241264265530806),(7, 52763389153259101)],#[(1, 0),(12, 17987310573965795767746560),(13, 2142474803205842170167023813809064502519470273644716335453),(13, 5304510713052245819347261707525426117455164608043897470890963722347213650246876242269),(13, 15162720920618599740506036414183277544070490916913332678155579657917920826366229495153210480593273232509962707347),(13, 46194423154768721060277829019815710550445658698145938266348672511934072804027819087793177372626858453407411638122642582019896232113675567600)],4648⟩⟩,
  ⟨12,16,(-3),(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1209080495998337651248988160),(9, 4093949808045388429243),(9, 1777818470902741008576),(6, 142970871482400)],#[(1, 0),(13, 1209080495998337651248988160),(13, 2718907169153425443162599406589843550353575080624130843067),(13, 9646047190659553613250214991135386204107862293186387332536955611075803391021715513979),(13, 25085056680519211101774170716725504963695326349536316175372273406943482599523040811694911344491075181036450570907)],5051⟩,⟨#[(13, 1209080495998337651248988160),(9, 4406916383413318695901),(8, 13889312357055774912),(7, 38282943034270276)],#[(1, 0),(13, 1209080495998337651248988160),(13, 2927352007637759122537930223719923548544252736697164341725),(13, 10162131613738513987423912407319507559433905427886970820999210353119150861502623752861),(13, 27715745502219336003689756781022816838946906997587341955211970608478298814507935823695952625502173474467611681505)],4929⟩⟩,
  ⟨14,24,(-28),(-28),#[13,27,41,55],∅,(3, 3586915230595765184724575782811043111901767879193907054884),⟨#[(10, 491661070465736584546720),(11, 128212275677068638501737522),(8, 1098596834930180367),(10, 397121614505313600801330)],#[(1, 0),(10, 491661070465736584546720),(11, 28879294034552538103988825989217181244392899618258),(11, 4415903911224905088692997818469577756436484661939900066642024280295251425),(12, 226131083536375346215588302997451566140604432002463322081683615501034921630608680974700254990458522720275)],2067⟩,⟨#[(10, 555545665942533653893590),(11, 241751041470320558891500996),(12, 68086706012769123774328532224),(9, 3677822977408498025235)],#[(1, 0),(10, 555545665942533653893590),(12, 774303798416748148914457329383003908172365241427593114),(13, 84835373745774344654424893855590552583740293935644290067690687695183874206266224350362),(13, 224999556830151528365776691703758272451036054806320767473176561568124996806689978535783321301278133784762631288237)],5864⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(9, 2311569455060747394),(9, 2363493588043697358210)],#[(1, 0),(9, 2311569455060747394),(10, 357335153343560884242496832866205896668746244)],386⟩,⟨#[(9, 880246658514371543040),(9, 3564873824641050822435)],#[(1, 0),(9, 880246658514371543040),(10, 671245937402568267591063859224214087180651811)],386⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 9457531693160679546693),(11, 9457495646762880407365),(11, 9457495645225282115397)],#[(1, 0),(11, 9457531693160679546693),(12, 11699932494047763133237106879111586117588902121098),(13, 237222497625743444256789201096525621099730421210520766945775156695720445991564751)],1861⟩,⟨#[(11, 258222274027019380776501248),(11, 264871390246251437981171712),(11, 264871390246251437981171712)],#[(1, 0),(11, 258222274027019380776501248),(12, 1294844118485060515149874394628637485002894591388024832),(13, 79112469058035769337950865827510183624838183668367128167646015832761530906366106927104)],1752⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1209080495998337651248988160),(10, 1070956907076705484800),(9, 6931066266442727424)],#[(1, 0),(13, 1209080495998337651248988160),(13, 2993605552854864636502665251965064389493840718637301760),(13, 7411808356714002759893091868012130811823852852961988331233676664267463841906163712)],5440⟩,⟨#[(13, 1209080495998337651248988160),(10, 1070957012629821751296),(9, 6931066266442727424)],#[(1, 0),(13, 1209080495998337651248988160),(13, 2993605552854864636502665251965064389493840718637301760),(13, 7411808356714002759893091868012130811823852852961988331233676664267463841906163712)],5440⟩⟩,
  ⟨18,24,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(11, 174127826240381456411611626),(11, 174127826240381456411611626)],#[(1, 0),(11, 174127826240381456411611626),(12, 862186613892369383460899433658135304843748870118786004)],466⟩,⟨#[(11, 6278705754555480083809),(11, 2657630648147390303585)],#[(1, 0),(11, 6278705754555480083809),(12, 7768443514478676642886176161544993855209684347586)],201⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16173331404583112260583424),(10, 738590726295483187200),(1, 0)],#[(1, 0),(12, 16173331404583112260583424),(12, 312852002749223981355472250403362694628101577900032),(12, 6051437821466941144472557778329594077765544885992937997698930599673315328000)],3992⟩,⟨#[(12, 16173331404583112260583424),(9, 6353477410905833472),(1, 0)],#[(1, 0),(12, 16173331404583112260583424),(12, 312845578566202746617370256184317787889553640914944),(12, 6051313559695352335025202469494376993386409766246344547574403365830588235776)],3704⟩⟩,
  ⟨20,32,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(11, 154931482580335652939236864),(11, 154950298259290836681885184)],#[(1, 0),(11, 154931482580335652939236864),(12, 767159867371327838791342688167555270747884681557969920)],993⟩,⟨#[(11, 154780293065907529454192128),(11, 154799182531839008035046912)],#[(1, 0),(11, 154780293065907529454192128),(12, 766411487166855892269836062059871729799002969162648576)],992⟩⟩,
  ⟨21,48,(-21),(-21),#[20,41,62],∅,(2, 319014718988370138090356774135350165503),⟨#[(10, 1096102182181698894529440),(11, 140275542035872811466161056),(11, 125792129387365953537049631)],#[(1, 0),(10, 1096102182181698894529440),(11, 42399966920501535253527031914024232600394761371456),(12, 19457879603968365000723084338785063938089337036937156786609322386226725200456543)],1935⟩,⟨#[(10, 1096105640946212730814368),(11, 181676525604484071271433120),(11, 181571537113510057965357984)],#[(1, 0),(10, 1096105640946212730814368),(12, 797078359113057668933195632645621044542692496096495424),(12, 24112182516995899832269708420818014115033567010892963739262514773976206820186848)],2082⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2257451346443714560),(9, 2954366985054621632320)],#[(1, 0),(9, 2257451346443714560),(10, 446621245444749098596898247162470580334592320)],320⟩,⟨#[(9, 2887955294275583488),(9, 2954384999453131096384)],#[(1, 0),(9, 2887955294275583488),(10, 446668884976118031219723158853484806043827520)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1354175209643694269679014624),(10, 151669273889228143952704)],#[(1, 0),(13, 1354175209643694269679014624),(13, 788086285015029102686268926114756713925390714280311526944)],4960⟩,⟨#[(13, 1354175209643694269679014624),(11, 96843115187815576045184)],#[(1, 0),(13, 1354175209643694269679014624),(13, 3352863127753272960662038812903285359723255624810633568)],5792⟩⟩,
  ⟨24,32,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369639045470104125440),(10, 755947572368438612787840)],#[(1, 0),(10, 369639045470104125440),(11, 14625727621173347285119603941840649037184210174592)],640⟩,⟨#[(10, 369640172470581657600),(10, 739403148760821562395250)],#[(1, 0),(10, 369640172470581657600),(11, 14305867961977513417238715373402462485799551996530)],626⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 2832645185927741440),(9, 2916826104460776390460)],#[(1, 0),(9, 2832645185927741440),(10, 441084117590697056297082151153071939840897340)],316⟩,⟨#[(9, 3463149133759575552),(9, 2918069097957930629436)],#[(1, 0),(9, 3463149133759575552),(10, 441131757122065988919907062883492662289554748)],316⟩⟩,
  ⟨27,72,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(11, 21271426046596649853690),(11, 93453292270402477670671716)],#[(1, 0),(11, 21271426046596649853690),(12, 231304035207032248434717457044812162321677654685026398)],1380⟩,⟨#[(11, 75616046654841262441037824),(11, 211492900793425475887373187)],#[(1, 0),(11, 75616046654841262441037824),(12, 710700076193228600508936305266418914408129752315081603)],1399⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 189001105170606398662904833),(10, 493009305205742336213184)],#[(1, 0),(11, 189001105170606398662904833),(12, 623868600704677354190100990140926664543160209026061505)],1442⟩,⟨#[(11, 161938189473880608164542014),(10, 221361140350600953359)],#[(1, 0),(11, 161938189473880608164542014),(12, 400824072658887766007034211647154193867450728960284749)],1598⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 15266932358955891308497632),(11, 188651470123054573972686048)],#[(1, 0),(12, 15266932358955891308497632),(13, 7653570524199546765627231586287801058032993230953921908672)],4032⟩,⟨#[(12, 15266932358955891308498240),(11, 96773107832342756695016672)],#[(1, 0),(12, 15266932358955891308498240),(13, 3926086353656168246428290022538367857017550821351249416736)],4032⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 13453137738098532083173696),(11, 217677500321698867243255200)],#[(1, 0),(12, 13453137738098532083173696),(13, 8830383413512220002951033915525209557077986657577366720224)],3808⟩,⟨#[(12, 13453137738098532083173952),(11, 178991874094030733652657568)],#[(1, 0),(12, 13453137738098532083173952),(13, 7260916394336060534755789428282838682509420139172750430176)],3808⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 289683377385900281941721145),(11, 289683377380077268361019449)],#[(1, 0),(11, 289683377385900281941721145),(12, 1434076738469076248011572466406101424518002890892349554)],1973⟩,⟨#[(12, 1209514025284677808707653),(12, 1209514025262069100861509)],#[(1, 0),(12, 1209514025284677808707653),(13, 191608719203655260182710335515181497564790827250700426)],2117⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-24),(-26),#[5,17,41,53],{59,29,47,35,23,11},(3, 3586915276633066760648017706227122596019593932930412464420),⟨#[(9, 5199430006383747584),(9, 1118799741266935939530),(12, 45215344284112353116101749074),(9, 1774927162140900000017)],#[(1, 0),(9, 5199430006383747584),(10, 169206674652978401202764575081894204620434890),(12, 17793412669761258585439715436658090757792336105111763289801032317036223953034012),(12, 371058156189208788748704599678332735522214120440316951917198272191065925041023534814189882551269913521197)],3420⟩,⟨#[(9, 2889083397509038080),(11, 165087173960011299680598135),(11, 177182316317982141983439047),(10, 1149727516285715699892224)],#[(1, 0),(9, 2889083397509038080),(11, 24950838948054442920908860993864221901835326765175),(12, 16388864524058892918825749246366681403215125400163993819677020137002458935058750),(12, 453244481937081197327073070910429840222519501251389087702129503496747892089415134406829319058722607980862)],2296⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (m41 : ([1,6,8,48,55,62] : List ℕ).contains (ix (q 41)) = false) :
    siteScore q ≤ 137611 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 4 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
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
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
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
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 4 * parityCharge 8 (bank j).d)) -
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e41 : i = 41
    · subst i; unfold more; rw [m41]; decide +kernel
    simp [more,e41]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D11e83a0c9003

namespace TileEight.Pack.D3bc3ae47e777
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 25
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,40960,53760,108544,61440,211786,75264,233802,138900,254447,(-185196),1559040,(-208236),288032,388539,306098,(-208236),523376,(-145260),589338,433482,239607,(-258412),2443776,168266,242167,326189,583094,(-154988),3487232,(-119148),513484,200010,103390,272202,3386880,0,166366,195402,712419,0,716242,0,464541,629113,105802,0,3637760,75264,502907,195402,473072,0,667082,240631,727173,233802,159744,0,4440576,0,171008,662475,510359]
private noncomputable def cols : Array ℤ := #[0,1453920,989061,790198,790198,987830,1450499,0,1452243,791025,462518,317440,317440,462518,790198,1466165,987830,462518,196608,81920,81920,196608,462518,997916,790198,317440,81920,16384,16384,81920,317440,790198,790198,317440,81920,16384,16384,81920,317440,790198,987830,462518,196608,81920,81920,196608,462518,0,1440898,796648,462518,317440,317440,462518,791592,1454821,0,0,990902,790198,790198,989671,1453143,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,none,none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (i : I) (s : S) : Bool := (i != 41 || !([1,6,8,48,55,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[],#[1],#[2],#[3],#[4],#[],#[6],#[7],#[8],#[1,9],#[10],#[0,2,11],#[12],#[3,13],#[14],#[4,15],#[16],#[],#[18],#[6,19],#[2,20],#[7,21],#[22],#[],#[23],#[1,9,24],#[4],#[10],#[],#[],#[],#[12],#[6],#[1,3,13],#[],#[0,7,14],#[],#[4,15],#[2,8],#[16],#[],#[],#[],#[3,18],#[10],#[6,19],#[],#[0,2,11,20],#[4],#[1,7,21],#[12],#[22],#[],#[],#[],#[23],#[2,14],#[1,9,24]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,256,(-18),(-26),#[5,17,41,53],{59,29,47,35,23,11},(3, 3586915276633066760648017706227122596019593932930412464420),⟨#[(14, 99044875287297636569463128064),(14, 3191881535625526323011662823566167),(17, 52583315887187940141661807762767620150542),(13, 17748965426600159215224495279104)],#[(1, 0),(14, 99044875287297636569463128064),(15, 16572639268390528015688435546294970154705404185380216160962524982103),(17, 26183231781627866041366715832854230113168914754199350376324053786543189272712445819266965941847943016517749915749),(17, 18800296372794521637533688876551159389641096103267629794789375046427530300480530690764118740448969216125900854534244956887470665001478188496235220069)],101477⟩,⟨#[(14, 99044875213510660274624921600),(16, 214246641708891735815266711016703004501),(17, 84755502777357977274767356509541349023820),(16, 193867502591052251430239087789162364928)],#[(1, 0),(14, 99044875213510660274624921600),(16, 1112440400138496741379669366757633044667413748925861699981930410368372565),(18, 103915196240062295965131491178977095142057867505978100227374504561269154001179436371044864032093914123537560989986025377),(18, 10795632055596739009446059197722139065421776018369118583806651946527257606534286031553548541410447701256002916428173990762064156553125495326774744745058332577)],169811⟩⟩,
  ⟨8,512,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(16, 323277335233045319618263608125598269440),(14, 4592344585515178566940732866651290),(17, 62986613741950445345140206160161215307315),(17, 86735446917166653154667784744923168898504),(15, 996951421265490533319412489684896768)],#[(1, 0),(1, 0),(16, 1678551892166051855647457120565409426953828449217552792948099517840424960),(17, 22531502305206930722590359003943520767279980210274147633400492768979879181083618467226635928423961668871342400666),(18, 8983317955949709196304388116098767817712247224727571494373283032411800452925867059675577812673453256383779223885085935229353446688004716780112526420519518925),(19, 46237126687235492374447879299785960785391723340716269510344337895392153334155933190548027381730531955660896415294102818606492870808534341104973925382294896703036655516015358037133650473177232322170543374485),(19, 544446083896742082012870968859528861645955426504225643423501787214252355731642832154096873241298123198823608930831072929023847878889056017465568625645255987338070524230033639290887500739470183759040021864877878571404374985459992654304849731767445)],321481⟩,⟨#[(1, 0),(16, 1049761145852872611647540966971699),(15, 996951421381555437134146379356397568),(17, 66012624361306891749670025352837569807356),(17, 85385605589283310080137819353046045685209),(15, 714571097315916245919328516757570767)],#[(1, 0),(1, 0),(16, 5450671501000748031276732139759099646003517756205894651140990294323),(17, 7214807533996189440985803270009765695034707097672225009436727141894940068190715059142108918955400971263307888947),(18, 6489196942490402940634152112115608070258091865408703802458955757171155645217748093294741236377887331715691619951507446500950813239460826295906898500544019759),(19, 38635886240802456352113533710669482173829006095860358162731009311806384948946142842760491014065077893321033231599981079513477973669480839803664291518952497882157268407402363078611004839528541687451528508168),(19, 450071870746267111654305665028777613218076695184349205679529311370730199669259662528468724942149329685535586948036289709126495560838518484686206823321350166820031893044033668402220968183905922038873525389668304702943124808953949639133465637877719)],325591⟩⟩,
  ⟨9,768,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(15, 22409874486239358990099376963584),(15, 199862864943742432740680614057136329),(15, 657050786322777406971652379363704832),(15, 1252274184811762995325235222004955286),(17, 47817365575574041013988550096031753643645),(16, 206698107283267933181216133331793517440)],#[(1, 0),(15, 22409874486239358990099376963584),(16, 132841130954722747910588284407596643599410851904346281848449716981813449),(16, 2957106783428308666337172468050011593616223565287275485380747518003595241214122807943930453007208105857225),(17, 10144616476140141374654729575048394012396280849319546453193551911251638095578812952112652933720774588283298783498655628207458541703161072343247931743),(18, 552222582774982516252220998638005345847033653284247245675797433619858924665686165589722956468401133814473551522204396210253502833389864697239878359557203356012478216897632852921254326429763104732),(18, 62066494651427317311172540532930487758271559852696135654193753302294203293100833950900252454043532885116643692466285260049308771193031717321222551744731550506167756608110381533276434993068807715115040420265810305340846360852966312796)],202184⟩,⟨#[(15, 30424542881377791681412831641600),(15, 562367250757356142768127750356317735),(15, 9683169405468494757024447354496),(16, 146554948028039682645696697995396820161),(17, 50519024636142624276979415654485840453854),(16, 179718579306454600455454891792122892771)],#[(1, 0),(15, 30424542881377791681412831641600),(16, 373761553775418232320696528412393881189311312935256097128763321435502119),(17, 4069816822462860028651508058938934148635518620672082544978352475560938628593344184302416771962494017961831861415),(17, 8211858796196466144437226751328585022031860557836560898247922056760808520449163930098977806547023283952340876515355024891457043941452368584226453864),(18, 526197968878246492822406444725542221940978818709541189521752057428868012048062587001414150608726943575376288936848185172842561591263834231344257239088714843151052064861387458950978722723951974982),(18, 57883103731364632400002136326250403107582813691530149043481655624189362995476046161707557720164430977298413360700657627260584117830086207286536655533220799602994444969654721165255127653830130493028044771203693379982209005628238031913)],219461⟩⟩,
  ⟨10,512,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(15, 680979164484278748856375004478226835),(15, 679273045424048462932699465916750435),(12, 39629567316306173277937599695),(14, 3635357289767298046531466292114432)],#[(1, 0),(15, 680979164484278748856375004478226835),(16, 904033650324763960839379442977042398306826062970482637281976138997455862),(16, 4980710999369705411427550670116530853240290324681559159282806809700972533237814920803729679869442273009861),(16, 34199024305397857121702610941102134260590747806580239842288510489379132886186009801752478085904528805454264152891053367352904128241635660997)],48893⟩,⟨#[(14, 3973424016620214548315923497300217),(15, 863924777589761967227724678053874077),(12, 55616402355122471602484797854),(15, 465335777581214859143480662584609182)],#[(1, 0),(14, 3973424016620214548315923497300217),(16, 912177767059703298643101907744219650343240856090693005646631031325424278),(16, 5138758028759118752476781524186626055147529479030551868973712228116931333000626576781779325834178063727668),(16, 35019651400256942628830496734368995232887226476980503548032712834617625455786950267023091549835273224121297787511535216354663826130245895634)],55556⟩⟩,
  ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 621407223648472401133596592829104128),(14, 3632357570285857847369249722559685),(14, 158465997025417433575367639040),(1, 0),(12, 63240510507199311281457487045)],#[(1, 0),(17, 621407223648472401133596592829104128),(18, 82947020576068196383347620495861234917932647292607373495567959038700584285514949),(18, 7056352122702763888042102352466455382847632876501106236063337729866153371747291497825745593788463868892572199632514245),(18, 600288050535221223025182717943641680734098151432170054539693164833233694175293976326640815495535448623575615791355008715109143631671918019063508967782886597),(18, 65631972239864333244263845002114926198780863170548055317097662447325446658109502477761439391973028455616057041729236037674968558786844167435650388505323622985804953075983251789892136067252894090)],148288⟩,⟨#[(17, 621407144420309886869223814913064960),(14, 3452657130328429926641707222542990),(14, 158465997025417433575367639040),(12, 42960390487089432650007447725),(12, 52277040868577093329370823310)],#[(1, 0),(17, 621407144420309886869223814913064960),(18, 78843622760284696493776261394800576859177286264469874300335431437641512379230862),(18, 6707273642427857285562079755721820484402409805695930684519117955568696678240569880502105191737890903138684626629831310),(18, 686915390039659851469527417917950104273649759052022201726449300951688893898731056117959133670826345606183752061776241013790908834632711212122426960752423739),(18, 70475128362846687818283436983856406212222522284283361759016209303746889532679712338779598963725266315748033811897967782138210360698782811786271729367314712330983975099751735641193451577736445385)],147327⟩⟩,
  ⟨12,512,3,(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-4608)⟩,⟨#[],#[(1, 0)],(-12800)⟩⟩,
  ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 41763757666513343219588897233549393920),(14, 4930511013082374184759045261457605),(1, 0),(12, 42960390486801131925773408429)],#[(1, 0),(18, 41763757666513343219588897233549393920),(18, 112590078117645589329833398587357457277955326742390705468092617502995506631817413),(18, 9578104568421450257376477180437291192234002466968121313186605764957176542743587470951891135344170176252865745945114821),(18, 931138675671392186253940138215975478522284085825218233416783878471088756569535790823772299479368486207713224179710729221715627711725800295261512317607625074)],152616⟩,⟨#[(18, 41763757666513343219588897233549393920),(14, 4750810573124946264031502778219150),(14, 237698994652628391629464535040),(12, 62782756375772350526598941869)],#[(1, 0),(18, 41763757666513343219588897233549393920),(18, 108486680302077769836351523277229823502321637999574869132865311709049326796814990),(18, 9229026088201588111626247647152070965677566570960587884722431502729931738671017261950564085583845187697493385868753550),(18, 955073799106261335687941183468389949285533374328675051010043675204965102767591612430106936297037567313562388501402907729378091350928065766479438227131615035)],165361⟩⟩,
  ⟨14,768,(-28),(-28),#[13,27,41,55],∅,(3, 3586915230595765184724575782811043111901767879193907054884),⟨#[(15, 595632470581427644692166039129209179),(15, 978373220263065602121074331575417555),(14, 899786393852588988662608156977076),(14, 2816274153005078490089647920660307)],#[(1, 0),(15, 595632470581427644692166039129209179),(16, 1046089202773034325001709272183103321984950021948458984281809612088849454),(16, 5829026453155529268568725620340930880267799571700834859688985488977799034211600542368373045742937899326434),(17, 9858168181962611486879334716219586614907566983920865547126921645597933925657562082112150256236268558555140878051816633784375515401922589575790664501)],65176⟩,⟨#[(15, 645571363001759583574747977328442922),(16, 221823699126718572655693896511530313441),(17, 76311643855335952582509863855290086172192),(15, 567481703410826368254079759546496677)],#[(1, 0),(15, 645571363001759583574747977328442922),(17, 25899975531359963951908039752833557401891705757789880887201619528138312049931),(18, 106789700601295315500149522311735164486149957417874515608716313277751004932883599803831038502513660091235115381023476523),(18, 9817329195168181717996922422193126806777096470127697243360240280240012769807610276854801533761707580582711204944046684982510260193914273500407055271233503696)],187445⟩⟩,
  ⟨15,1024,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(14, 79233471294722159954657364565),(14, 2858330420369262926595141142850960)],#[(1, 0),(14, 79233471294722159954657364565),(15, 14841464216706678632692060426235767497431005351121443041573803833317)],11664⟩,⟨#[(14, 658346980487990506881555334430720),(14, 3696615541510865709441509668742515)],#[(1, 0),(14, 658346980487990506881555334430720),(15, 22611773861403287155589437361142985735777236251927944747532628370803)],11664⟩⟩,
  ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(16, 324535017137012308354021555632741),(16, 324535018345956574994203711634021),(16, 324530252760375654125997019888229)],#[(1, 0),(16, 324535017137012308354021555632741),(17, 13803842855283732977107184276295776865149723227340964947612152441730250),(18, 9619752431981623856484201547586364322660796467275398082556341396644671227553869263009785214077273210983363833647)],64102⟩,⟨#[(16, 288706170668229961653065544664732401664),(16, 300934029892386505907113922678050783232),(16, 300934029813157134448582944902350897152)],#[(1, 0),(16, 288706170668229961653065544664732401664),(17, 50160715349520977353269571658656357094306408822517878199370296903443813498880),(18, 105595307175391269835022412994006257036080346058594267051089610495161314609715496796844699076736137426858202631434665984)],57957⟩⟩,
  ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 41763757666513343219588897233549393920),(15, 37622145927918644626638698643456),(1, 0)],#[(1, 0),(18, 41763757666513343219588897233549393920),(18, 3552870130982445107998347800506783425788969890490955777110976273953859305472),(18, 302244764383352771281673698397314275230686396345570096881408470402170037286639938821073904154135265230451425935360)],163180⟩,⟨#[(18, 41763757666513343219588897233549393920),(15, 37622145927918644626638698643456),(14, 237698994652628391629464535040)],#[(1, 0),(18, 41763757666513343219588897233549393920),(18, 3552870130982445107998347800506783425788969890490955777110976273953859305472),(18, 302244764383562748953249255613977716334387292001264769764698522445207982335789694352908099835518154509893152276480)],175468⟩⟩,
  ⟨18,768,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(16, 191410291733946988854131048920941350517),(16, 191410291733946988854131048921049681525)],#[(1, 0),(16, 191410291733946988854131048920941350517),(17, 32566711446252329601897820228426282712547696401865117942912562750953759218922)],19317⟩,⟨#[(16, 668062060138334934043860302613680),(16, 562845454841405795563434570468528)],#[(1, 0),(16, 668062060138334934043860302613680),(17, 28416183236455620209954329404875431491111869972839876714882766448204128)],14768⟩⟩,
  ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 559099027516523082825795080836349952),(14, 231315476977433317554829230080),(1, 0)],#[(1, 0),(17, 559099027516523082825795080836349952),(17, 371585347350129578324322087534616518304090582802042404365739573711208448),(17, 246960823260627269829912707931525859660175526467357398890143914153056154800997666123809860568094659979247616)],119916⟩,⟨#[(17, 559099027516523082825795080836349952),(14, 231315477591508133946051100672),(1, 0)],#[(1, 0),(17, 559099027516523082825795080836349952),(17, 371585347350129578324322087534616518304090582802042404365739573711208448),(17, 246960823260627269829912707931525859660175526467357398890143914153056154800997666123809860568094659979247616)],119916⟩⟩,
  ⟨20,1024,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(16, 193777411671814823170125879631990013952),(16, 193778465881745237971401899327793184768)],#[(1, 0),(16, 193777411671814823170125879631990013952),(17, 32969574819042182083575217042554762782682096893843159791092943899289001754624)],36296⟩,⟨#[(16, 170142481544587385752877513725142155264),(16, 170143130581694702606331080037183307776)],#[(1, 0),(16, 170142481544587385752877513725142155264),(17, 28948215559279888336165583653269630975441662829874754906833955633758912741376)],31744⟩⟩,
  ⟨21,1536,(-21),(-21),#[20,41,62],∅,(2, 319014718988370138090356774135350165503),⟨#[(15, 1246168535270667480829877620645591040),(16, 159508865788144443153131995040497042068),(16, 159509475217896966134752518538361078420)],#[(1, 0),(15, 1246168535270667480829877620645591040),(16, 1656439582022939223355219146136046446289694201915701238559030609343478420),(17, 27055407974921252109337632787348359788885236228768696809747035597952263275250791028647622111924701498823750548776)],62612⟩,⟨#[(15, 1246170260923418932971347947567642624),(16, 186487750919426908324382936598150150144),(16, 186489136154173239548656221859106027520)],#[(1, 0),(15, 1246170260923418932971347947567642624),(17, 29434078052923695501382841018443596722804067018856148186122151792256606597120),(17, 30106190179822163196802469849772177430521824922137141711261683024914197184008637692608389717787020250336288401408)],65100⟩⟩,
  ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 72077367029158606344286109696),(14, 3245284577832039196328072505501696)],#[(1, 0),(14, 72077367029158606344286109696),(15, 16850668018531930501379062108780001321885596846827576250125181265920)],10240⟩,⟨#[(14, 99041248509843295456919109632),(14, 3245300574338484337101312194783232)],#[(1, 0),(14, 99041248509843295456919109632),(15, 16850738020770483533642976426433881716643404935446920248010410731520)],10240⟩⟩,
  ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 46748388003834839628972473192376065718),(15, 166172514386860412464675265995368448)],#[(1, 0),(18, 46748388003834839628972473192376065718),(18, 29646864836426376348096702265188606249602497806532431139466326138060770234779318)],159414⟩,⟨#[(18, 46748388003834839628972473192376065718),(16, 3381337497483406617852099144635062)],#[(1, 0),(18, 46748388003834839628972473192376065718),(18, 3976916338216661492320137799456266809345038938554759016695417499416328876396)],186732⟩⟩,
  ⟨24,1024,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-4096)⟩⟩,
  ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677279731335634492831435849728),(15, 830780173871581786624791466624438272)],#[(1, 0),(15, 12677279731335634492831435849728),(16, 552152345475358751699804141860643427652672280161832304729789805545672704)],20480⟩,⟨#[(15, 12677279731335634492831435849728),(15, 830780173871581786624791466624438272)],#[(1, 0),(15, 12677279731335634492831435849728),(16, 552152345475358751699804141860643427652672280161832304729789805545672704)],20480⟩⟩,
  ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 91885616731127265435689419776),(14, 3569803132699391742726132595470336)],#[(1, 0),(14, 91885616731127265435689419776),(15, 18535767532402372607458320516838375301986078037312024644466929316864)],12288⟩,⟨#[(14, 118849498211811954548305641472),(14, 3894357489904892176366926691315712)],#[(1, 0),(14, 118849498211811954548305641472),(15, 20220885624924580240371564507534611503399688246739815438161339920384)],12288⟩⟩,
  ⟨27,2304,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(16, 730189029162193228637013732510537),(16, 91339749228163233186559712483489124352)],#[(1, 0),(16, 730189029162193228637013732510537),(17, 7770242019466624514656450074028657048430945641799477691458820969043167075145)],36864⟩,⟨#[(16, 80290441636324094993592266849192509440),(16, 232269829341769554145863270034631455318)],#[(1, 0),(16, 80290441636324094993592266849192509440),(17, 26589515397848786050848753450594915396558700269598997923002454773887708983894)],44733⟩⟩,
  ⟨28,1536,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(16, 190264723766979855435861988510797626587),(15, 439094608875376677359205232800700416)],#[(1, 0),(16, 190264723766979855435861988510797626587),(16, 1279729843110938405126757650333654508896515233124761435479318742691452123)],42787⟩,⟨#[(16, 156649280988729958740087490780610735164),(14, 118842244214152577002174477923)],#[(1, 0),(16, 156649280988729958740087490780610735164),(16, 813369569569526716696412087012748410640163094915471869696876248978940575)],44092⟩⟩,
  ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(18, 33788369409384572887044099837450084022),(16, 223312574939072636184922453642359908352)],#[(1, 0),(18, 33788369409384572887044099837450084022),(18, 311253197592242008794291535441033757332645680004002828515774354640022104981505718)],132790⟩,⟨#[(18, 33788369409384572887043959099961748844),(16, 118687793239595859470032952608574973952)],#[(1, 0),(18, 33788369409384572887043959099961748844),(18, 165426978926119323091196763831694509168548900863515013035051109663814433480791404)],132790⟩⟩,
  ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(17, 465637565224279219244646975708932790),(16, 239263473149006395912416914616814187520)],#[(1, 0),(17, 465637565224279219244646975708932790),(18, 333485024298966669055280923806394192538291925281702329751877405301891043497205430)],122550⟩,⟨#[(17, 465637565224279219244646975708941676),(16, 193124723264065917605294924235364414464)],#[(1, 0),(17, 465637565224279219244646975708941676),(18, 269176747422184228104522645188511045940828169756643213706035066679815463943930220)],122550⟩⟩,
  ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(16, 296692290502919019913483857817592332288),(16, 296692290502919281525208311166453350400)],#[(1, 0),(16, 296692290502919019913483857817592332288),(17, 50479202399820144380794447638338496089994052747635351961299011927411279134720)],57140⟩,⟨#[(17, 41539001776052462115954723170748875),(17, 41539001776052437217804183252961739)],#[(1, 0),(17, 41539001776052462115954723170748875),(18, 226158149738021075581659008480966923615108802723046829013958472854916436886)],68043⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,256,(-18),(-26),#[5,17,41,53],{59,29,47,35,23,11},(3, 3586915276633066760648017706227122596019593932930412464420),⟨#[(14, 99044875287297636569463128064),(14, 3191881535625526323011662823566167),(17, 52583315887187940141661807762767620150542),(13, 17748965426600159215224495279104)],#[(1, 0),(14, 99044875287297636569463128064),(15, 16572639268390528015688435546294970154705404185380216160962524982103),(17, 26183231781627866041366715832854230113168914754199350376324053786543189272712445819266965941847943016517749915749),(17, 18800296372794521637533688876551159389641096103267629794789375046427530300480530690764118740448969216125900854534244956887470665001478188496235220069)],101477⟩,⟨#[(14, 99044875213510660274624921600),(16, 214246641708891735815266711016703004501),(17, 84755502777357977274767356509541349023820),(16, 193867502591052251430239087789162364928)],#[(1, 0),(14, 99044875213510660274624921600),(16, 1112440400138496741379669366757633044667413748925861699981930410368372565),(18, 103915196240062295965131491178977095142057867505978100227374504561269154001179436371044864032093914123537560989986025377),(18, 10795632055596739009446059197722139065421776018369118583806651946527257606534286031553548541410447701256002916428173990762064156553125495326774744745058332577)],169811⟩⟩)
private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (m41 : ([1,6,8,48,55,62] : List ℕ).contains (ix (q 41)) = false) :
    siteScore q ≤ 137614 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 128 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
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
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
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
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 128 * parityCharge 8 (bank j).d)) -
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e41 : i = 41
    · subst i; unfold more; rw [m41]; decide +kernel
    simp [more,e41]
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D3bc3ae47e777

namespace TileEight.Eight
open Finset
theorem region (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (h : 550468 < objective q) :
    q 41 ∈ ({1,6,8,48,55,62} : Finset (Fin 64)) := by
  by_contra bad
  have excl : ([1,6,8,48,55,62] : List ℕ).contains (q 41).val = false := by
    have g : ∀ i : Fin 64, i ∉ ({1,6,8,48,55,62} : Finset (Fin 64)) →
        ([1,6,8,48,55,62] : List ℕ).contains i.val = false := by decide +kernel
    exact g _ bad
  rw [← indexed] at excl
  apply h.not_ge
  apply cap
  rcases f with f|f
  · exact (Pack.D11e83a0c9003.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
  · exact (Pack.D3bc3ae47e777.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  exact TileEight.Eight.region
