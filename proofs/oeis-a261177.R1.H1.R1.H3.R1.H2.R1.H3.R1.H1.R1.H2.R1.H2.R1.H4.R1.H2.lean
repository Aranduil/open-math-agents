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

namespace TileEight.Pack.D5497f439f91c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[90700,93260,94060,97484,94540,104319,81618,105064,99652,106637,78994,97440,77682,102836,114623,109819,77682,124988,81618,127332,114472,105544,74546,152736,101023,105961,110749,123495,81375,217952,83423,122645,103583,97028,106349,211680,90700,100561,102783,134568,90700,161024,90700,119336,129490,95601,90700,227360,81617,122069,102271,120205,90700,132594,105352,132593,105183,101051,90700,277536,90700,101563,130642,121879]
private noncomputable def cols : Array ℤ := #[0,0,(-28959),(-41311),(-41311),(-29023),(-256),0,(-310),(-41302),(-61663),(-70860),(-70860),(-61663),(-41311),283,(-28918),(-61663),(-78412),(-85580),(-85580),(-78412),(-61663),0,(-41311),(-70860),(-85580),(-89676),(-89676),(-85580),(-70860),(-41311),(-41311),(-70860),(-85580),(-89676),(-89676),(-85580),(-70860),(-41311),(-28959),(-61663),(-78412),(-85580),(-85580),(-78412),(-61663),(-28808),(-227),(-40881),(-61663),(-70860),(-70860),(-61663),(-40735),366,0,0,(-28703),(-41247),(-41311),(-28818),0,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-24),(-24),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(8, 18155963861188608),(11, 59271030767555566893287240),(11, 4726981549889283163584)],#[(1, 0),(8, 18155963861188608),(12, 146706276705662663748683812119400666580649565142681416),(12, 2837712092944064338784367497337855033670896772741204655583968334026012710178056)],1992⟩,⟨#[(9, 3467784933051826176),(11, 217471143482350187067736927),(9, 3547543977672958836736)],#[(1, 0),(9, 3467784933051826176),(11, 32879146367367272876642362120432811364736294779743),(12, 13196622261320164485043984436237981129506858426244453015390337036815806387843935)],1695⟩⟩,
  ⟨7,48,(-63),(-61),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2083535756511812046118821888),(12, 76771025361807246708238938112),(12, 46608215750149643274741313536),(12, 42216323961813476399146100870),(10, 1048902621595527837246328),(13, 2083838024864708000281903104),(13, 16496326674386113002449533983238),(11, 247497294097978870589499982)],#[(1, 0),(13, 2083535756511812046118821888),(14, 398587216776337539005005166204692274362765922272022939815329792),(14, 202997318619187767799733439471775940106311833407324755657617483064138229446132741912668094464),(14, 86343407087486092100136397586248847384172512636353251324863644911831610268723735602714472047619319003316285829060314843270),(14, 30202134640455419639010644224194784257723475323969154370849585422171986695113993126753439419379400830826576431592141181809771284049747736267575617309694),(15, 42093410006467724319653492776438232983937214090204440056789252684141805578129584447509657616052200819565531576909272115928435926277546271683685051617362111252445479365080265982209682871483239422),(15, 2911617496674549686352728371920606020322922183604764229186566666534453443406848894626356967714022102651613921508364949049628294300696880200160839297890725126879915921483395377969044270123668513326355467762632223462475727185412),(15, 130111366372257381776951250227416438875553943073828346608041748049587812401989310871581782156971129396755419499566806747486152894908430367563531468997952670081599467178539965168379169851685151592424835282402953439361324618549544682948421688159072111636260946)],31485⟩,⟨#[(13, 2083838024864708000281903104),(12, 48291451437265864343045087232),(10, 971627025227502157880997),(12, 75086621563505942801085411113),(9, 4389658589503527560667),(13, 2083838024864708000281903104),(14, 2600743938895075194856843088240654),(12, 61273647738237632028690353247)],#[(1, 0),(13, 2083838024864708000281903104),(14, 250739898950347944433484540229486929065083938992208888859426816),(14, 105659254273658094758365248521678827658879363004138696272416764360267783714198772982219063973),(14, 72634455411384439459171583598535992892019954683798695320908015222536837877486965399404814858028881835626481541260013146574),(14, 24537288927313693534204570284763634416092276019638538804561370907828773685330395957211201816105849886156725927977308388002460972263625113935597732746153),(15, 34198008145402842385034275199230530578899578746522504985973358267117926633397947763861264358237966918003953317534600598737456794582214257402778047179353152154433690282847266724622860662136869801),(15, 2870408227382152596094426043229642106296923547243657327274486228496159842176399247701439052196671330963007426598572460419464407655154540358745972838649437361239925079992548670089244412304747623394068527899788622669516452836279),(16, 10063163355070475940464635334827948198261849267294858938957406315341490162946734117620000705923731880856792138879218968768972393053427333897183445863773195517264444815999950575733122825152038628634995552546240607170519087905223085245131808350274593769534077033396429132152854)],32788⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 67514444185353207),(12, 73578681817222392838552104960),(10, 834312441861205498989250),(13, 15013043600277071538952137471467),(8, 9259400833873772672),(11, 222702207823050505655815617)],#[(1, 0),(7, 67514444185353207),(12, 1467752750006353138579105504391578172876951805330235511),(13, 70248197353940073858353956916844306189259890913506447207742256289266078749147924103993),(14, 107845775534647924241514474732624598468007606445265374402920409422551918362134599862923424415720504416898346537570358122788),(14, 34586889323643639276491679746056566175017371954967874462474251906422092699312383821553658430201020156225788229824644969296193857865140162271166174452132),(14, 12453359060656818762384060907157847248549103115845457944148597911629739207199528031629176352477031029577129566557067521364829688584254786567672701083056544379033744314779378273623909)],12292⟩,⟨#[(8, 9259401385777068160),(12, 2983092960208558011305436),(11, 258235590988719984201434848),(13, 16119946972339545831094064519291),(8, 9259400833873739904),(11, 265942419265763753966175967)],#[(1, 0),(8, 9259401385777068160),(12, 47959881929980636111051096802536778881449332346048092),(13, 27869728526751896791842812202574232703731470212027831096924511405928810332258031867196),(14, 84190907958601971158167943664449055871656012245760100519838896911947649897707652127844921049727583699622300239118277143991),(14, 27090362553370155695731475124820444757247526226440911846860093281513711877536263118422747613754340818995501151486565137647217185896149458421290426560055),(14, 10367369263656977509594124870386627822914120007702614182509147228436571595744990383368314026461456078602725840921798777677341440866074166215912642306564906398796627109169306324546838)],13833⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 83715302893237355900928),(11, 81324946895683141342741339),(11, 143944918359049801649787345),(11, 293905103391427512532350552),(13, 11080998754188186777295985799227),(11, 205899930463803751236370432)],#[(1, 0),(11, 83715302893237355900928),(12, 201442461726581601046239517546296060837581722148967259),(12, 10787775722047811885943029544009600333391047479277676669574701823015999774500140),(13, 129059279724051559378997944951581218684426622230441764785500200788665188119637371948506568421063893346899925552004),(14, 25284231591493481026682571330048675720072347577250039703846424858857498812763189614492577094928610251246336480186368450420730249697523012099733080202175),(14, 9392772031337604819252010893034730871633220977872209541984587817514953601138141169471945730497560846570704645586557922795092878908029434809556328631683017167968167943134276559264703)],10256⟩,⟨#[(11, 83715302910838131879936),(8, 13165910671792406528),(11, 122649154721623948636562560),(12, 40244127929919451529276819935),(13, 11828723011873100965294412665695),(9, 1866760059943680934272)],#[(1, 0),(11, 83715302910838131879936),(11, 4170826339986143396043078654790376782503426093056),(12, 7190105741216593270596156470076959150077625368669224067660445034696364251866240),(13, 115492441824658133538948332378663918695074914898587302698692600506869608380847095620391216883708548393480392126047),(14, 25095616521225612780353976859059923544671768737176684942909996117372700266660554544007698913728276118754668552001542410667741470419876793357631568421310),(14, 8157770023040575819447821457350224359222142998324582646438376718134573972763930892573967649806708675206154702294774032808126133848830931132949551330019736104981991457101067632452414)],10234⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(11, 153435780275472336735681527),(11, 205857742463199620387699387),(8, 15227606205628153856),(11, 127274529698848598279324631)],#[(1, 0),(11, 153435780275472336735681527),(12, 889531701737633340698463272043357777255257000207656626),(12, 18733718067894298191679762552043322564133595189356581882200262050798755743213234),(12, 480258158058317541073850476525832608278451957906742839011678779131880670214983963765930812833396790696585)],3572⟩,⟨#[(10, 814270413239566826425009),(11, 231570440369900156741067539),(10, 644013249679755656036709),(11, 136930517443850990107759585)],#[(1, 0),(10, 814270413239566826425009),(12, 831181512594960207283454375790813683192063249107277252),(12, 20022519930789839402622961409559684301028423652213691854143982806769822598473513),(12, 514148379813616755653247888236478743976708358029233225030078637439900656035602425318188037882242483272458)],3760⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2315989565774828796093775872),(10, 1048208408600366692556663),(9, 1187522660544035356800),(6, 183182127532649),(9, 3465519939081732288375)],#[(1, 0),(13, 2315989565774828796093775872),(14, 89137036340665916938675945369241721782511514179406820164584311),(14, 32322975034419718581661542289609195284651583072409418761826801374604597340462559846609798135),(14, 10657148376374371532151136372093783746704218886266230126920348591673498884915037568741869950655303006509975633738126820384),(14, 4576209747777026874388257648718781169681248509084685143331230292855077997959891699630959384813071512083621145817060020937719797435386518094150709101975)],9525⟩,⟨#[(13, 2315687297421932841930694656),(10, 636960308850883364941339),(8, 9259541571370516608),(9, 3966065134734753137070),(9, 3548692417619693858688)],#[(1, 0),(13, 2315687297421932841930694656),(14, 54183994383673457141519045112720404132712653233415676670116379),(14, 21245913880271871369229788981288882789957015522691975843326735072840744446339009914597409435),(14, 11070736461168172559548524636941504079302129206446081098219437566745776905390409714457270271034384561051391849649620747337),(14, 4736052834491508311845734231856366314192406212881272833454069721153354838909332885029111731349351500625167745234821408961864869256347873336709169907145)],9318⟩⟩,
  ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 155642227308754144747125964800),(11, 157539511594451173749312530),(9, 6931048639896944640),(9, 3541788394984388166016)],#[(1, 0),(14, 155642227308754144747125964800),(14, 104707552954380552183989277839856334129196669160658733512000530),(14, 33183148087765184616601354403292510946478570628966042468352149185681651485783538694585582610),(14, 14389770641327307378695427961350826019699908314653997969067105420514928537676617636965016039566023278771946228527036106130)],10240⟩,⟨#[(14, 155622883314976627970566471680),(10, 928734765979601142977298),(9, 6931048639896944640),(7, 36312471019987008)],#[(1, 0),(14, 155622883314976627970566471680),(14, 78994968744659712717556736052191529111907830776975430304908050),(14, 25034504886047305694790089398100489426659074866499800073678156835160791202349622856303756050),(14, 8579353160236580129347782066206267918494060274168754190995703753281970872723092195830110172180858030124473935412214088530)],9663⟩⟩,
  ⟨14,48,(-28),(-26),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 633960699811389007252245000576),(13, 58042610765356648719978624),(13, 58042610765356610065272960)],#[(1, 0),(13, 633960699811389007252245000576),(14, 25713755179633275638501868275945331842162081717426172130763264),(14, 8149014296895966149498182734935952523187550633547888935909758227314675881831053830621508224)],4480⟩,⟨#[(12, 7662530744952004273098509132),(12, 907137356863912388594112),(12, 907137356863912388594112)],#[(1, 0),(12, 7662530744952004273098509132),(13, 2427913001831823076456058433020365168714712606483865507084),(13, 6011221433738345221206073047099222302904283144120761677396059666405376048103492263628)],3084⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(11, 18907931825198532788800),(11, 77390151144639783692272704)],#[(1, 0),(11, 18907931825198532788800),(12, 191632117531504429724453972547068011463414619074725504)],1088⟩,⟨#[(11, 18907931824648411191424),(11, 142250455141273667897001024)],#[(1, 0),(11, 18907931824648411191424),(12, 352179269431740320270600174826533390589555571001472192)],1088⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1209938404019055420174300),(12, 1209938404019055420174300),(12, 1209938404019055420174300)],#[(1, 0),(12, 1209938404019055420174300),(13, 191642155157696565177003927725146010805103189698371512),(14, 497427350042645960768129528682158760642730537104472929714970165604830540345506695589780)],4060⟩,⟨#[(12, 68623981624374418016905986048),(12, 68643330871943450838227222528),(12, 68643330871943450838227222528)],#[(1, 0),(12, 68623981624374418016905986048),(13, 43497259276703794867905654461472220667155448103511334584320),(14, 338772683123475259012903432414753777490261041386338047729861311288096293510057534009552928768)],3548⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 155622883314976627970566471680),(11, 140411388826981488095232),(10, 738591043264069632000)],#[(1, 0),(14, 155622883314976627970566471680),(14, 49319428355534390072609063378536801222505380586047703564288),(14, 15629950741304537768562860169923917409681817285042651868108508136018382129495992912527360)],10843⟩,⟨#[(14, 155642227308754144747125964800),(11, 140411388844582264074240),(10, 738591043264069632000)],#[(1, 0),(14, 155642227308754144747125964800),(14, 49325558711865110141718589877393623700846199586664893612032),(14, 15631893528775100323961623794649632878995522295947310981452595891284277399459296467189760)],10844⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813500629070540),(12, 44571282023183813498313249484)],#[(1, 0),(12, 44571282023183813500629070540),(13, 28249544141023243291234146222613026936676990217164719318424)],668⟩,⟨#[(12, 25516797717327835765999667456),(12, 25517586352530474996750354688)],#[(1, 0),(12, 25516797717327835765999667456),(13, 16172579745831707347727412670109706628982205036101526098432)],1271⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2083535756511812046118821888),(10, 865536378825081600000),(8, 9223372588758106240)],#[(1, 0),(13, 2083535756511812046118821888),(13, 5158653188790504537831392314438296650398659865082699776),(13, 1955678270038425468189142151006197398649795666194431287751071638175246271780590821504)],7627⟩,⟨#[(13, 2083838024864708000281903104),(11, 85044115069859432497152),(1, 0)],#[(1, 0),(13, 2083838024864708000281903104),(13, 5159438293695456991890197068843816151432808640460734464),(13, 12774150487975698802486502368235703057985707766991964853412063153213250133158641664)],7902⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 41650408776139716007026494464),(12, 41652330779298243952628468736)],#[(1, 0),(12, 41650408776139716007026494464),(13, 26398463876853984062296532296108954940193940623244742629376)],2089⟩,⟨#[(12, 39618917550706437680772680704),(12, 39621335402345666939122093056)],#[(1, 0),(12, 39618917550706437680772680704),(13, 25111089042606339084891622550627668591544619741006855673856)],1984⟩⟩,
  ⟨21,96,(-21),(-19),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 4810879499422637821104322777600),(13, 4811209865224413401699999289856)],#[(1, 0),(13, 4810879499422637821104322777600),(14, 390308648295170673861387750589972504389319605017680566288393216)],1847⟩,⟨#[(12, 38828582665086269721915951360),(12, 38830202832338516007384516864)],#[(1, 0),(12, 38828582665086269721915951360),(13, 24608704468716263360408539198566368927720346135469687312896)],1911⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 43682251070048608621669),(10, 755947932428587951167168)],#[(1, 0),(10, 43682251070048608621669),(11, 15467088476264764174308909710148803226279369452325)],741⟩,⟨#[(10, 369368001782135184384),(10, 831590031552301356155584)],#[(1, 0),(10, 369368001782135184384),(11, 16087941919561874476779507853523247968409582811840)],704⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 174212839165996587342392698350),(12, 38040581567432155082814578688)],#[(1, 0),(14, 174212839165996587342392698350),(14, 197519774721413917147253309659219815054888730279728097277715950)],11676⟩,⟨#[(14, 174193495172219070565830049792),(12, 12610985634379763257106432)],#[(1, 0),(14, 174193495172219070565830049792),(14, 55204857800786969983477995279093416074718835209907004456960)],11675⟩⟩,
  ⟨24,64,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47272106681539843457088),(11, 193475354807675163057063232)],#[(1, 0),(11, 47272106681539843457088),(12, 479080295247121144313011446218862825971513692744844672)],1344⟩,⟨#[(11, 47272106680990087643200),(11, 193475354808801062963905856)],#[(1, 0),(11, 47272106680990087643200),(12, 479080295247121059242419715984246960127857436756280704)],1344⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 21133935874427781184),(10, 777145619269883544666834)],#[(1, 0),(10, 21133935874427781184),(11, 15033606787095709542614571370512819638427072107282)],722⟩,⟨#[(10, 443103206491747123200),(10, 852777342100055488023250)],#[(1, 0),(10, 443103206491747123200),(11, 16499903433263581495859961408175161677288474579666)],722⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721910211997828757013172),(12, 47785693881616402995768372314)],#[(1, 0),(12, 2721910211997828757013172),(13, 15143335601927267744699980266134495318744679881550280118030)],3162⟩,⟨#[(12, 3678754700604882913023229952),(12, 59394215169806564860071775040)],#[(1, 0),(12, 3678754700604882913023229952),(13, 19986612797180626244647275276991123190344840303193455856448)],3070⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 9869993931815513922464452182034),(13, 10211781397030474756795380269212)],#[(1, 0),(13, 9869993931815513922464452182034),(14, 814566548771667279502491569046111013196995201065792088213586094)],4142⟩,⟨#[(12, 44249630574745828032405045632),(12, 52007990973646835111400309521)],#[(1, 0),(12, 44249630574745828032405045632),(13, 30500671869324815080651672371590824072195850246206368392337)],3072⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1967800040340958769725691374),(12, 44920746755975672663285244964)],#[(1, 0),(13, 1967800040340958769725691374),(14, 233261027315464849023802692704397440832911231809950647683684882)],7936⟩,⟨#[(13, 1967800040340958769725692636),(12, 20510116606317080367618140434)],#[(1, 0),(13, 1967800040340958769725692636),(14, 106506052564847622823419986449087828817628490405618053908800494)],7936⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1735660307941435214215893678),(12, 52349898444110377782797477988)],#[(1, 0),(13, 1735660307941435214215893678),(14, 271825186344802169910508241159927429621976798223208284406717202)],7488⟩,⟨#[(13, 1735660307941435214215894236),(12, 41556608726590968511020739218)],#[(1, 0),(13, 1735660307941435214215894236),(14, 215779801312437342252451867407870182123912921503486066456272750)],7488⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 73596366453133100133945573376),(12, 73596366393425498599889174528)],#[(1, 0),(12, 73596366453133100133945573376),(13, 46642334528769354916965075493982687182887087787437164593152)],3804⟩,⟨#[(12, 2418905811045890035228593),(12, 2418905811001016216919985)],#[(1, 0),(12, 2418905811045890035228593),(13, 383217437225219921027094421537909649472656558128914274)],4017⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-24),(-24),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(8, 18155963861188608),(11, 59271030767555566893287240),(11, 4726981549889283163584)],#[(1, 0),(8, 18155963861188608),(12, 146706276705662663748683812119400666580649565142681416),(12, 2837712092944064338784367497337855033670896772741204655583968334026012710178056)],1992⟩,⟨#[(9, 3467784933051826176),(11, 217471143482350187067736927),(9, 3547543977672958836736)],#[(1, 0),(9, 3467784933051826176),(11, 32879146367367272876642362120432811364736294779743),(12, 13196622261320164485043984436237981129506858426244453015390337036815806387843935)],1695⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (0,1))  :
    siteScore q ≤ 137611 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D5497f439f91c

namespace TileEight.Pack.Dbb9b8ec098db
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[91459,94019,94819,98243,95299,104419,82339,105795,100368,107523,79715,97440,78403,103267,115432,110024,78403,122239,82339,128392,114624,106339,75267,152736,101827,106819,111789,123747,82115,217952,84163,122113,104067,97731,106659,211680,91459,100899,103523,136609,91459,161024,91459,120008,130617,96323,91459,227360,82339,122792,103651,120963,91459,131153,106083,133982,105795,101827,91459,277536,91459,102339,129404,123440]
private noncomputable def cols : Array ℤ := #[0,(-904),(-29672),(-42051),(-42051),(-29699),0,0,(-1253),(-42051),(-62403),(-71619),(-71619),(-62403),(-42051),(-229),(-29699),(-62403),(-79171),(-86339),(-86339),(-79171),(-62403),0,(-42051),(-71619),(-86339),(-90435),(-90435),(-86339),(-71619),(-42051),(-42051),(-71619),(-86339),(-90435),(-90435),(-86339),(-71619),(-42051),(-29699),(-62403),(-79171),(-86339),(-86339),(-79171),(-62403),(-29437),(-1152),(-41475),(-62403),(-71619),(-71619),(-62403),(-41475),(-128),0,0,(-29539),(-42051),(-42051),(-29565),0,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-24),(-14),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 517230325691945844736),(12, 8781638120118890412694595974),(11, 14180944647465601599424)],#[(1, 0),(10, 517230325691945844736),(12, 169943982855970252732667211324406686728120319591606662),(13, 6892075085995641485594338385628091413782039140065158275110266478233071364224578015558)],3206⟩,⟨#[(10, 369512257914059161600),(12, 72182333452544867168199639745),(12, 55718184240401301736725938176)],#[(1, 0),(10, 369512257914059161600),(13, 22873995157589383807251550064697042218883075272975272911553),(13, 100348655353960579335455439796825456162658577913631707040365737679077080874161975337665)],3987⟩⟩,
  ⟨7,48,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2089278855216835175217364992),(13, 10934821244014866593534890278912),(12, 41016777663062367682229731328),(11, 266547151983193011068018403),(10, 1058843110817052754838400),(13, 2089278855216835175217364992),(13, 15458806271285242477349169821795),(11, 227237894336761985177156586)],#[(1, 0),(13, 2089278855216835175217364992),(14, 443584344891995712992454253665210963330772754735120114394333184),(14, 208058425689063516805167589154119166328711914689779595352466952970302242999513051937638449152),(14, 83720661172817959299725752008706329500371697371455096670064793737300861432785901206315467972506552027834003127261013264099),(14, 29396528207305358656776112874792771383042778498911462034798928052923020999217570168325224809626455438753538268568912816600414575500540779412083235670627),(15, 40970590067542267445178828480546135423683472768437452161132836305543545744700594520461459400544789090733848493167668074405162519321320859235430843730320582857044284843759954545868370105225808483),(15, 2790339439404135294532205122831248273654261045564131347675315532398357513074526937839567611788390711016622865047831520054790154382948600270944433876181041742951369158099940213586146376796220389041636441744265623425332210246342),(15, 124209284962983150559841439588029824991659161646001734541508749868338195543152625378028867677732669244237250174293464705682822082267826463214331746168569704023065096259163856295308961570448116019623611735165734878270884105724005193042001959530417687677642416)],30717⟩,⟨#[(13, 2089278855216835175217364992),(12, 3627663623324516953623232),(11, 212118939603080800999873923),(12, 70579813638324048957129244224),(10, 1058843110817052754838400),(13, 2089278855216835175217364992),(13, 18554034220283756388959459523909),(12, 40031866991279237388073785749)],#[(1, 0),(13, 2089278855216835175217364992),(14, 42373310318392618040539260721328623018564880991093240367808),(14, 44671802412593453294777563502023494265678982347891713616801050417290465149814769218774683715),(14, 50956366099579981891299634522034587521970673737820952630633817786288375398879539510406999054685921411651302757538900008579),(14, 19013108628394123291875038378095536652361706530898426376710010885888218354572206401163581113187421806467702323873934040228719028573279249826648263025155),(15, 26498657085176555130449833267875206741225461750245742461276141734075877434255782167537077954960919354628316579568445690565644871661743218341019275530439057999115000194343383624669990813113098755),(15, 2429216105866658061470188032375285740730761509233419765660157468597114513104271680567026516595542087459346079046397090649748262388481631364404429483593033426844287751955011149441445148247968154311879103509777037340838048579400),(15, 113710171490186088292369692868228863086870988879635094821442291486543491439101336912456446615409024580724426366768005540745425040977934303714678041214688261841192977873433269223421431584237550572568721875748463820385980876972000682271722548650632225118669021)],32429⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(8, 9259542123265425536),(12, 71721318300404474310236549120),(11, 237821159229834057137335845),(13, 14096906011175090715435062507069),(8, 9259541571362128000),(10, 826040222298701280505531)],#[(1, 0),(8, 9259542123265425536),(12, 1435194236683927661002261501616956219525344902252834944),(13, 82087781177637839115379904711818065659359872528142365276462861281839159193260759189157),(14, 111981662539531064166593600599276556691923341048441766088001072397320067883084481627379378396680696104074393104887799307490),(14, 35897604234697700844414924842265383268256776937086076563372157746299443471723704402645903550487776627623567430696084514301410558509413814844542960491874),(14, 12084580774122562170331685527219232181963366577107437549447158793517696816097947474883893225866093892027009556613464155128513547464447697216010411529344163793997612126897256493621277)],11928⟩,⟨#[(8, 9259401385777070208),(12, 4082148928442028779114432),(11, 237043964475810653693609504),(13, 13965668356233108661973618619912),(8, 9259400833873772672),(11, 163719393678915630828477499)],#[(1, 0),(8, 9259401385777070208),(13, 785380191488886825143135176685107705322089142154888220736),(13, 25745106446567957313300185678872581454049223381608409812966192770826148221858047858272),(14, 74002646792605736515257259460383056786641751379193792315432264586849180252708905613198548545853797713928105558292507012200),(14, 23861573707780883897972990435605471383349457443857030245130686766949085358405160544516738858091640564636412065516325236674361417828923597917563060366568),(14, 8659251273420137908051933173921172393598393869678008395345125265307620863813600146393458840843665747098865582275087812266068737968681550888663626351075377819452183580274296820920611)],12579⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 85043649032948182941696),(11, 30308951326500774204582),(11, 179155764624104117732100472),(12, 41075055929520752008842852053),(13, 11704973727351270707636282716565),(11, 308095953945178557574705998)],#[(1, 0),(11, 85043649032948182941696),(12, 105262966431837654577088091911938538231507421652134),(12, 8579981916083406284608899283151711525763781221878024866157153074911417987622430),(13, 124324122556008964039979182645227997409012559058467374180143927230643870156738095891763904803564129529663721467123),(14, 25687040175521602108027957305013186216095332221781101962115515512699326652592876708746417186572391971457753805499210156802678873269207652364284869090952),(14, 10205301127874164064271929429474376138898758279905761562152864112496146894689125289451742722408141127611260224285357863133545389155098552891046868657542317494276119973364560467173846)],11704⟩,⟨#[(11, 85043649261646601519104),(11, 146144431381064270131002268),(10, 469604053362805705778992),(12, 33739015582897723957559711760),(13, 12180088535449376666392834601706),(12, 43648609451926592628357401104)],#[(1, 0),(11, 85043649261646601519104),(12, 361991257923459088601100594670420908482296070057083804),(12, 9875722248962070871764849171403553469274039007277351352390194572778252916803276),(13, 116807868768965667480742377801466308181173166724929738049258856469390279531288395580522041910293569976303209909980),(14, 25661465250200741700735180992044493172070420100719116571021102127360868841318744060464975429194895867775276588723534310378938187650041487081089111531974),(14, 10418057831571980086998479195153329209752776745156047325035589860466337317117445736804108579710576704833257773571651241966706917509341168530170540035997900746367079439960764092623830)],12405⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(11, 178207985489502061205914779),(11, 183020079040969161747071323),(8, 7629627602272256),(11, 139505823861194781198451744)],#[(1, 0),(11, 178207985489502061205914779),(12, 894368446560308598642934196235450825074700135645951478),(12, 17300714842029335526016625771652391830300519996757449134948065430148877509944822),(12, 463881320740936116554980144127634505795990735793715236733873759789748813384458989676890185932117610424854)],3446⟩,⟨#[(10, 680684856925204408500800),(11, 183029159450739448897418427),(8, 9231001986126610560),(11, 139498375988275021389225120)],#[(1, 0),(10, 680684856925204408500800),(11, 40827802177028644818979072155950822264942756355835),(11, 6611650577372719463282614628804019341047401501553463513633817647514378107),(12, 397371739563634385881807068641790343707336203875256793405542261659852649863332879275643008495447386995739)],3100⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2321430396126955971029237760),(10, 1058844119623369285829504),(9, 6931066266442727424),(10, 680021422685513028993600),(9, 3548692417619693863296)],#[(1, 0),(13, 2321430396126955971029237760),(14, 90041104510182528410534256261652759953345455476426305265730432),(14, 28535165059566283810680840014466528673697928835155845668001797863990027203755608587836064640),(14, 14853571644239501219604494160153543851948296799095582727256832382808870664281072273494393695115891704771013915442175542720),(14, 5934881157087716768973280942076566167609579334772446317142766833531879884513432004195707699911691347243114379002436225637762740521066320257284140173120)],10096⟩,⟨#[(13, 2321430396126955971029237760),(9, 2957243681349744886080),(9, 6931066266442727424),(5, 957639132027),(9, 3548692417619693863296)],#[(1, 0),(13, 2321430396126955971029237760),(14, 32187803831612383731216533674029376515021835955890261727379776),(14, 10200722226972865002355140970940113113910019205881335762990339272767439830386715384699945280),(14, 3505101204011373376399575623608536530228293314770117737706232756920655515333225968584763869310488307140236378847057461595),(14, 2338407315780840515525352324430421704452675420423721040288756907039149106555540165832839991807786395237012913196656986294180330838716501850404234379995)],8971⟩⟩,
  ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 155990419196749446725196840960),(11, 154818099685909790709384128),(9, 6931048639896944640),(1, 0)],#[(1, 0),(14, 155990419196749446725196840960),(14, 102899747654589188124004570485972526201359186180685580987270080),(14, 32610231719421110404838354053427373338682845143247497897860734684300656182749406821063066560),(14, 10334594953176453981337967284095335081472339686779267807721261678871653480912693618391798786788602485545328194164993557440)],9856⟩,⟨#[(14, 155990419196749446725196840960),(10, 756168933773876576977472),(9, 6931048639896944640),(10, 604463486831567108702720)],#[(1, 0),(14, 155990419196749446725196840960),(14, 64330880535542425004459422094223603909143439833661551961702976),(14, 20387269831025497865954554691076429632157572057064491294519762290152264600503478018972320320),(14, 11625798701042409860387060237586678136743593416551409602087907680750490404526315242417072224746906161009096660550926992448)],9984⟩⟩,
  ⟨14,48,(-28),(-16),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 633960699811389112841937556032),(13, 58042610765462201837818176),(13, 58042610765462176068014400)],#[(1, 0),(13, 633960699811389112841937556032),(14, 25713755179633275906110811655294657322135379797699168755000192),(14, 8149014296895966234306842160254559782416914144521849655386750748003797544832714993813173440)],4672⟩,⟨#[(12, 53241699551310761279590498304),(12, 53241699846458666458943324160),(12, 53241699551310761279590498304)],#[(1, 0),(12, 53241699551310761279590498304),(13, 33743109827749492903676701541370537578006789680684900810752),(14, 262792561532151415915868521533529529642161178820222228170188104254470436455375052163186163712)],2944⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(10, 216096216517168590331),(10, 604758345942870361179131)],#[(1, 0),(10, 216096216517168590331),(11, 11699812412680760633595188837826685362812967433718)],1019⟩,⟨#[(10, 295641044935566033024),(10, 1052639527445015240110075)],#[(1, 0),(10, 295641044935566033024),(11, 20359639819987385027229190056707028868457919405179)],1019⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1210106771664101521231616),(12, 1210106771664101521231616),(12, 1210106771664101521231616)],#[(1, 0),(12, 1210106771664101521231616),(13, 191655492988290273241545139909060569326835010610667008),(14, 497444662479822590829042071564956014857636836837469965207064042825614252563180835319040)],3840⟩,⟨#[(12, 78006395510803131314687967232),(12, 78006395510803131314687967232),(12, 78006395510803131314687967232)],#[(1, 0),(12, 78006395510803131314687967232),(13, 49437756065497824571868939008995417310921674162873347080192),(14, 385022118239319238232547631631754696230012784876609891029397504318149226669348331967213469696)],4032⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 155990419196749446725196840960),(11, 141740203569863703920640),(1, 0)],#[(1, 0),(14, 155990419196749446725196840960),(14, 49435911860828688631859742850284410659895134392086515679232),(14, 15666865835802333054457721248008157107365073270919267410017641465410370250849166745927680)],10240⟩,⟨#[(14, 155990419196749446725196840960),(11, 141740203569863703920640),(10, 738590338889433088000)],#[(1, 0),(14, 155990419196749446725196840960),(14, 49435911860828688631859742850284410659895134392086515679232),(14, 15666865837655289195040563970452566433969339365412100550457222457481206841004530681774080)],10880⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 61403638894238061057665925120),(12, 61403638894346200236457721856)],#[(1, 0),(12, 61403638894238061057665925120),(13, 38917015286986202176856832624756014298449126038969245499392)],822⟩,⟨#[(13, 232169473334588241324404975),(13, 157481813588793528048021603)],#[(1, 0),(13, 232169473334588241324404975),(14, 4708391305995609235187421142989430958777788734552503984466)],1983⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2089278855216835175217364992),(11, 85044122141918222352384),(8, 9259401385785458816)],#[(1, 0),(13, 2089278855216835175217364992),(13, 5172909137175171800558467241710965737712939176023818240),(14, 4087749313063976586473863770455156752940356183984251893058565701950957433329499731952402560)],8048⟩,⟨#[(13, 2089278855216835175217364992),(11, 85044122141918222352384),(8, 9259401385777070208)],#[(1, 0),(13, 2089278855216835175217364992),(13, 5172909137175171800558467241710965737712939176023818240),(14, 4087749313063976586473863770455156752940356183984251893058565701950957433329499731952402560)],8048⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 39618917550706437680772680704),(12, 39621335402345666939122093056)],#[(1, 0),(12, 39618917550706437680772680704),(13, 25111089042606339084891622550627668591544619741006855673856)],1984⟩,⟨#[(12, 39618917550706437680772680704),(12, 39621335402345666939122093056)],#[(1, 0),(12, 39618917550706437680772680704),(13, 25111089042606339084891622550627668591544619741006855673856)],1984⟩⟩,
  ⟨21,96,(-21),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 5830987734314398330132829311488),(13, 5831351338677131029463439512064)],#[(1, 0),(13, 5830987734314398330132829311488),(14, 473070083206661593708240049377367731281783459664825903541658624)],2259⟩,⟨#[(12, 44569468191732576138318743800),(12, 44569468191732543694804945144)],#[(1, 0),(12, 44569468191732576138318743800),(13, 28249256763033292479778227556590157219619466389421768315376)],2200⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 302231816177752579047680),(10, 755947932428587951325824)],#[(1, 0),(10, 302231816177752579047680),(11, 20468164391918709576024651020866617771807736202112)],896⟩,⟨#[(10, 369295873819353088000),(10, 755947932428587950736000)],#[(1, 0),(10, 369295873819353088000),(11, 14625725961145965599733190552756827967092426670720)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 174561031053991889320463574528),(12, 38388837226835514808500486144)],#[(1, 0),(14, 174561031053991889320463574528),(14, 199327800714033187129725959967062468591946478131755958059148800)],11712⟩,⟨#[(14, 174561031053991889320460419072),(12, 12696008988726286627635200)],#[(1, 0),(14, 174561031053991889320460419072),(14, 55321341306081268542728674750841025512108589015945816571904)],11712⟩⟩,
  ⟨24,64,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩,⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 151116160642642841501888),(10, 680242566807678056399488)],#[(1, 0),(10, 151116160642642841501888),(11, 16082945855568975020257804417335197464334432600896)],768⟩,⟨#[(10, 443010792520086257728),(10, 680390140760267732222592)],#[(1, 0),(10, 443010792520086257728),(11, 13164223626746551007821953010732184393689524470464)],640⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2722070493425906061624244),(12, 44574002991883791546643094708)],#[(1, 0),(12, 2722070493425906061624244),(13, 14125634344378025969877305650091762430399967142512130592872)],3252⟩,⟨#[(12, 4123746714893147077423136768),(12, 51790633726042008838953372064)],#[(1, 0),(12, 4123746714893147077423136768),(13, 17718242390794826254084568319757301550356686509708695832992)],2677⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 11001600800844964640203311415296),(13, 11318552084575876504770508226688)],#[(1, 0),(13, 11001600800844964640203311415296),(14, 905362410488827471380692634534353300762066528513013932087050368)],4571⟩,⟨#[(12, 1814381961664098884390592),(12, 1813388837576746732502720)],#[(1, 0),(12, 1814381961664098884390592),(13, 287421583419221674721765360896028783334971370006125952)],3776⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1973240870612011255763834368),(12, 44572491096577380724130710528)],#[(1, 0),(13, 1973240870612011255763834368),(14, 231453222015673073891394147685720937084465616984248380226017792)],7936⟩,⟨#[(13, 1973240870612011255763828736),(12, 19813690310869775226148227328)],#[(1, 0),(13, 1973240870612011255763828736),(14, 102890331618850530694871101041362093600504008517038172018837760)],7936⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1741101138212487700254036672),(12, 52001642784712085843642943552)],#[(1, 0),(13, 1741101138212487700254036672),(14, 270017381045010394778099696141250925873531182100469324266347264)],7488⟩,⟨#[(13, 1741101138212487687369129984),(12, 40860182652504592254065445504)],#[(1, 0),(13, 1741101138212487687369129984),(14, 212164080366440250098814643651797495872560756558176726332476032)],7488⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 71718899823640735352600002560),(12, 71719050859507257208851136512)],#[(1, 0),(12, 71718899823640735352600002560),(13, 45452877022509900191927772882851110478890995230968482103296)],3707⟩,⟨#[(13, 154793168160910166932878272),(13, 154794348896255747939922880)],#[(1, 0),(13, 154793168160910166932878272),(14, 3139076584383172232543937153209131911481764508664509032320)],5056⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-24),(-14),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 517230325691945844736),(12, 8781638120118890412694595974),(11, 14180944647465601599424)],#[(1, 0),(10, 517230325691945844736),(12, 169943982855970252732667211324406686728120319591606662),(13, 6892075085995641485594338385628091413782039140065158275110266478233071364224578015558)],3206⟩,⟨#[(10, 369512257914059161600),(12, 72182333452544867168199639745),(12, 55718184240401301736725938176)],#[(1, 0),(10, 369512257914059161600),(13, 22873995157589383807251550064697042218883075272975272911553),(13, 100348655353960579335455439796825456162658577913631707040365737679077080874161975337665)],3987⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (0,6))  :
    siteScore q ≤ 137609 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137609:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dbb9b8ec098db

namespace TileEight.Pack.Dbb490cb4a26f
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-61568),(-59008),(-58208),(-54784),(-57728),(-48864),(-70944),(-47104),(-53120),(-45618),(-73568),97440,(-74880),(-48487),(-37550),(-43015),(-74880),(-29885),(-70944),(-24768),(-37831),(-46546),(-78016),152736,(-51200),(-46386),(-41920),(-28497),(-65408),217952,(-64192),(-30748),(-48960),(-55552),(-45904),211680,(-61568),(-52384),(-49504),(-18062),(-61568),161024,(-61568),(-32878),(-22421),(-56960),(-61568),227360,(-70944),(-30343),(-50272),(-32256),(-61568),(-21023),(-46560),(-17810),(-47104),(-51200),(-61568),277536,(-61568),(-50688),(-22624),(-29802)]
private noncomputable def cols : Array ℤ := #[0,152619,123456,111104,111104,123456,152306,0,151851,111168,90624,81408,81408,90624,111104,152491,123456,90624,73856,66688,66688,73856,90624,0,111104,81408,66688,62592,62592,66688,81408,111104,111104,81408,66688,62592,62592,66688,81408,111104,123456,90624,73856,66688,66688,73856,90624,124025,153131,111438,90624,81408,81408,90624,111374,0,0,0,123584,111104,111104,123584,152434,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-12),(-12),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 1107814507301999017984),(11, 160213681373523037353148836),(10, 755947716326174245322752)],#[(1, 0),(10, 1107814507301999017984),(11, 24228655275793255122965076693834296076574782333348),(12, 12307610414745700136260453863873158663015074591043659216012574405634396272869796)],1380⟩,⟨#[(10, 443443490272034750464),(12, 71950162570056697490084986880),(12, 71950431810770842009602359296)],#[(1, 0),(10, 443443490272034750464),(13, 22800474293244593911790496409253436606251425259315509329920),(14, 236756971388576665357512490507667074926752004251662008163755634844905867600816243670479011840)],3783⟩⟩,
  ⟨7,48,(-51),(-49),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2127969204387517308091760640),(12, 1884684859220799048534422),(10, 537891717437076967450311),(12, 48833182462443851382003714524),(10, 831635716771364423271104),(13, 2127969204387517308091760640),(13, 16587945456496142171414114695723),(12, 43475728622286864448569420359)],#[(1, 0),(13, 2127969204387517308091760640),(14, 43157857861007133340080294735847481587769724494505935473046),(14, 14496613883658848085537975172349100217441364702039617541155910085692000261795995528868613213),(14, 30055084225956073110333632356666756602977118642032785742681911832597196325297714108683140899969540296806397337258058208825),(14, 11775429797984726613019617562021105480313749809056627862878985878176175420894979115383473784822345185681548305921695469487729121802834025593857069963513),(15, 16411095589067274518044524491789271793842829246588738303839674931848830752431664192915986379200040926038986755427413406434979792621813740389961140179240785421956711550749409334828569556034558201),(15, 1876506524647163394981757622416273426029365120393692002655667503944391256077683518647268470933944169356293270540210795794983176945120391884546705790541298690037866377155446152296192721324911182725434039409964423606637457191716),(15, 92594664654821203248349802860928256487753551733020815722412309551712548846744278495131755637500602625710235796256020357770937412117798789476902454092292193141557905745602251929517504774270517041594184040089436506994844609913385196984626151581268092374072683)],29769⟩,⟨#[(13, 2127969204387517308091760640),(12, 2451507221557338839424313),(12, 5206048833580358514891015),(12, 53943283986278601306833513686),(9, 4592969092596322493425),(13, 2127969204387517308091760640),(13, 15248446858965351300678124951950),(11, 137639184194854142419957390)],#[(1, 0),(13, 2127969204387517308091760640),(14, 43157902761077915013880569344632599705339716933096810892601),(14, 13677354470669131242866118210317838835725520472114085034721911156062959687479824844068416),(14, 28128366159856420985799655156775409716570297613681990031266493960033384195557447958741989372942818313682732315010148967190),(15, 360848375089628987827990687532529853943549039587186497482826989649920274077718782659416550334440056172848256642621621454102870561750796397531173167047527861822727),(15, 14637749121400617175698000425488332711444628155907393593433156907134760681535811858942075856430744805478336267674342807784621757941051121908959505626933957493265097908066992439417523565614048519),(15, 1706789402429101527687783690003200133737128866128557491900519215666584481485056588516036371218173448425826346198194499195455540880749397262748084789954615239802460363035681824135536360289298795737854565864436047267362608168597),(15, 75907526202246993618162044255939497143090807764037291503588659934256361191570418371291087645626107607874567314167715058070140355682578434243213570792889519560353431969877690818903670502140503130266858832238374903451429346970526238707553950175406967024108835)],31731⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(13, 10531203521464292830039577436160),(11, 203131609665679457329481024),(11, 174085350322079029723923008),(9, 2365799431052911051008),(10, 1074339255736702495243150)],#[(1, 0),(1, 0),(13, 26073997002172680540684763683947948008967160285710026776576),(13, 84956603411841528389197730523677091992499483457842606962345161722346098700109125231936),(13, 253635983682038918671857108445883104904089816887791573413257531308423857202106994735489869728288302885692028200832),(13, 651792238234619336772904110250971256197521538662626893267727467831491435150827048913690290671299424779966068074711782106382746068606458767488),(13, 1823398400223568538822604352858146030497340462678313148003764672594562034265282515215583752275739784219919557341502614600273725878760513593378326933783902904068815023118)],7915⟩,⟨#[(1, 0),(12, 5304726364334949904010780),(11, 233289684275325779511973440),(9, 3548692391179874992128),(8, 52135788631210425),(11, 155880634432377479079498816)],#[(1, 0),(1, 0),(12, 102608330685359380646135814824920186846256671346204),(13, 23423206284002178181263343922257510705425233351985762756884422369634555142928994112604),(13, 72424257065355702353503256079510991304895164699256397452393561996056028405088605676132570829785769820833387877468),(13, 179313775273401836222393694135876591823282769493886877509854667911822757374464837488383855110173030063600178940329871486213758226351654090005),(13, 681473459683039271721264720040410604762807815724361541857027579237382874177790956215867528051174863293885699046549129158209547644548548984492504545667677659392002144597)],6869⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 108667484897763522379776),(11, 18951751604326303372850),(11, 248407083893554622176749803),(11, 293525085403471941817876231),(12, 69749077545688385964089630485),(10, 1126203622346427594594233)],#[(1, 0),(11, 108667484897763522379776),(12, 134496703748857837950167359003759613646997616010802),(13, 24941748324038305446965531471465908332916318732256673004030253353636452764165598848797),(13, 134735601968313973757238099439697019345095518133624040955783964740952883889454439717861169906874146817650953326116),(14, 22985751149443723235741531687690126953080057046192733679716449566042933681082204750133987681605099153119763271991020720985461112880579556070194872737081),(14, 8249985494572664974513050774406741480423856142467497953761186238587566195221520899732707070791772135903151623124547064656791420662841385315138984742291210934567034666829232953139442)],11445⟩,⟨#[(11, 94493467920126139957248),(11, 95663656981991435012613184),(11, 54097931422600171824256),(12, 32330607565231244257914026311),(13, 12254626358570258170261701104988),(12, 1245497670332462667930769479)],#[(1, 0),(11, 94493467920126139957248),(12, 237008200787455003079179261724112568585163557976671296),(12, 4584405650541269502854601225328492882574706756511868562227051576267940787128512),(13, 86593115987006274345171585627266305254052275207270781042846375029737392182960207889256066165744561576100575113735),(14, 23187116226967505978589173990179113389927622439137500053158819399937154931361298624143855820754871628521545943928294583487085714954879510156693376395107),(14, 7413146421137503943756647259875904641687379561266975264301692457694516416865643624140707604376196566906851105654535464978602972142185466232226145505991896322330643147725272383139754)],12041⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 1134164553647366100419520),(10, 1066091391096503251588544),(13, 14473285710972690813670807746261),(10, 915705318841903006621575)],#[(1, 0),(10, 1134164553647366100419520),(11, 42561171915821797961201185783657966338663928038784),(13, 116999374503926121283533346945262193335716434352146322115407580689803633431658465246293),(14, 85572510883960185327917621351652599957736384885719984701225677703500472828201758479587020897826582736984856779143675060188)],8611⟩,⟨#[(10, 891035385665243054787314),(11, 183805029686623657867173056),(13, 14931340768971239296903997413262),(11, 117143066785081599332058432)],#[(1, 0),(10, 891035385665243054787314),(12, 737244499926205971400493457473835138047582692596721586),(13, 121431628989954276588392784044023176782994233811883596990347623489934598770252434120512),(14, 88518069450351725153595967592759096014369478398235303403161919146514745352903332946056550489755104536234681216950418285696)],9344⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2360120745297638103903633408),(10, 831948158499112878801600),(9, 4620710844295151616),(9, 3080618034886994297166),(8, 13835058883137159360)],#[(1, 0),(13, 2360120745297638103903633408),(14, 70757455636269479019607701457631972084465207134993291079058112),(14, 22423932776986682434560018024415130230855342520139741040190031898904277992381150453480555200),(14, 10475662740643887356162087922802159092396812281065455386625759179275247711597179448954923773071028074982955572358352700430),(14, 3933668242491137488325884604057527682774494789884430282858097961023601805708106748262752942117809632995932975311736037931561381028293100054493862790350)],9470⟩,⟨#[(13, 2360120745297638103903633408),(9, 4602210479100540478962),(10, 590872552861401088000),(1, 0),(7, 36310289309761600)],#[(1, 0),(13, 2360120745297638103903633408),(14, 50066865463030850887768377059974998146453634875912692174717426),(14, 15866823044297173685511241263835583227596513422421944341404718751331264787769063074806137330),(14, 5028396938954603581949144644079829239728791956347210405757432212892313682425529287176757322255884423949252889079849976306),(14, 1798162000212800950350843660543652076218869489504114944558770626074876501309204604487123275704187830968660476904964925131463226133874771904255029445170)],9058⟩⟩,
  ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 158466450400271594124811960320),(10, 1134474761589699380184000),(9, 6931039826624053248),(7, 36250898368831552)],#[(1, 0),(14, 158466450400271594124811960320),(14, 96472387820358393106259731812534712429884191233561420394136512),(14, 30573320081484740322115429237000440967667453870279459830478615851283367742739414967286498240),(14, 10334673761998955565559100651585172199578740520136797845672578002480166593517894645102249548106837320853620767989461681152)],9984⟩,⟨#[(14, 158466450400271594124811960320),(10, 891035385665243054852850),(9, 6931039826624053248),(9, 3541788394984398913920)],#[(1, 0),(14, 158466450400271594124811960320),(14, 75781797647119764974420407414877738491872618974480821489795826),(14, 24016210318439177345526724370739257625104416745920867746394656702339178508513734411998233330),(14, 11484652099942072520337199063288399608179700873215111631280372097903505728611276403999758703788451531813539558364433646706)],10098⟩⟩,
  ⟨14,48,(-16),(-14),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 60671687098385009501793591978),(12, 47458600274147247652730568704),(12, 47458599339007717601522221056)],#[(1, 0),(12, 60671687098385009501793591978),(13, 34264509305884086010775442471038224186348027722460396602026),(13, 122068789222615789268734883484081884648001206033024696903697387092147731913304305386154)],3328⟩,⟨#[(12, 65490503341910748150283108352),(12, 65490503924136107976740831232),(12, 65490503038510233662836703232)],#[(1, 0),(12, 65490503341910748150283108352),(13, 41504902074013327078164480147327792734527124918139895676928),(14, 323239673776249318694053629465630468304438588473831910775896693215332366359890432212157333504)],3385⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(10, 295596944437916743950),(10, 680389996645079522556750)],#[(1, 0),(10, 295596944437916743950),(11, 13162797152723292119892047179389523578145041212508)],846⟩,⟨#[(10, 369240932545037860864),(10, 1000642767587246441250575)],#[(1, 0),(10, 369240932545037860864),(11, 19355079307851114707673368065723009227469497596687)],847⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77400108991859287534981404),(13, 77400108991859287534981404),(13, 77400108991859287534981404)],#[(1, 0),(13, 77400108991859287534981404),(14, 1569568044335061261723532462068032230566148063325172965944),(14, 497415968375097146206883728349612236639440895408145027864141515208606235788742262633300)],4380⟩,⟨#[(12, 69898852319700255396810719232),(12, 69881422063858780488007155712),(12, 69881422063858780488007155712)],#[(1, 0),(12, 69898852319700255396810719232),(13, 44294230299212646726522237813016280767530284963992684199936),(14, 344947763158309169497564283107423598405101471375748180252202614090184886311553117473248116736)],3613⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 158466450400271594124811960320),(12, 9673768316759992380162048),(10, 886309251916883558400)],#[(1, 0),(14, 158466450400271594124811960320),(14, 50220645364569691228419052879730006813132004119529161490432),(14, 15915557812840803312502047058684338751590149258200422262306446722907379924710799766978560)],11264⟩,⟨#[(14, 158466450400271594124811960320),(12, 9673768316759992380162048),(10, 886309251916883558400)],#[(1, 0),(14, 158466450400271594124811960320),(14, 50220645364569691228419052879730006813132004119529161490432),(14, 15915557812840803312502047058684338751590149258200422262306446722907379924710799766978560)],11264⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813498833470720),(12, 44571282023183813503131059456)],#[(1, 0),(12, 44571282023183813498833470720),(13, 28249544141023243291258913905955406584815101855781570480640)],1232⟩,⟨#[(13, 232163606553813055666975047),(13, 232142096754006784483062087)],#[(1, 0),(13, 232163606553813055666975047),(14, 4708401035760194722592497159949943318695303436789824594574)],2071⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2127969204387517308091760640),(11, 94493469046575802613760),(1, 0)],#[(1, 0),(13, 2127969204387517308091760640),(14, 43158187502357624036465733709753436775486140829441133117440),(14, 13677375573031527706936446477218600489523409972777084435607803927782848609622907892531200)],8176⟩,⟨#[(13, 2127969204387517308091760640),(11, 94493469046575802613760),(1, 0)],#[(1, 0),(13, 2127969204387517308091760640),(14, 43158187502357624036465733709753436775486140829441133117440),(14, 13677375573031527706936446477218600489523409972777084435607803927782848609622907892531200)],8176⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 45674696156045638786653096960),(12, 45675635906975729846050622464)],#[(1, 0),(12, 45674696156045638786653096960),(13, 28948692119935033160393877315729026945137357228058842503168)],2297⟩,⟨#[(12, 39618917550706437680772680704),(12, 39621335402345666939122093056)],#[(1, 0),(12, 39618917550706437680772680704),(13, 25111089042606339084891622550627668591544619741006855673856)],1984⟩⟩,
  ⟨21,96,(-9),(-7),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 45672277779827124936483276857),(12, 44569468191732572907714615296)],#[(1, 0),(12, 45672277779827124936483276857),(13, 28598708404021734172397151718162161581641113187154121347129)],2009⟩,⟨#[(13, 11409551771660361537121965983936),(13, 11409551771660361537144385292480)],#[(1, 0),(13, 11409551771660361537121965983936),(14, 925638685941397890734764998356081011668284937596211919781597568)],2144⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 58007067575504404480),(10, 755947932428587951012480)],#[(1, 0),(10, 58007067575504404480),(11, 14622715360544163965609083230799748213484239585920)],640⟩,⟨#[(10, 369295873819353022464),(10, 756021719404882788942464)],#[(1, 0),(10, 369295873819353022464),(11, 14625725961145965640298009760060168814986929111680)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 177037062257514036720078694016),(12, 13300619508523786151398848)],#[(1, 0),(14, 177037062257514036720078694016),(14, 56106074809822271139287984780286622194301237593545635804224)],11968⟩,⟨#[(14, 177037062257514036720078694016),(12, 13300619508523786151398848)],#[(1, 0),(14, 177037062257514036720078694016),(14, 56106074809822271139287984780286622194301237593545635804224)],11968⟩⟩,
  ⟨24,64,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269797459181373227008),(11, 193475354809928062382376192)],#[(1, 0),(11, 47269797459181373227008),(12, 479080293818827848943320992222187130378992908219450624)],1280⟩,⟨#[(11, 47269797459181373227008),(11, 193475354809928062382376192)],#[(1, 0),(11, 47269797459181373227008),(12, 479080293818827848943320992222187130378992908219450624)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 131866242339375022080),(10, 907137518914305541145344)],#[(1, 0),(10, 131866242339375022080),(11, 17547860552773357085555721341350609403744459424512)],768⟩,⟨#[(10, 443155048583223640064),(10, 907211305890600379089664)],#[(1, 0),(10, 443155048583223640064),(11, 17550871153375158760244647870611534408405414445824)],768⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721412070589221373740544),(12, 36448037425905799119078804828)],#[(1, 0),(12, 2721412070589221373740544),(13, 11550727463880652734250119172314388018109220469063432770396)],3420⟩,⟨#[(12, 11282335269088346300301443072),(12, 44709435387365898349154141888)],#[(1, 0),(12, 11282335269088346300301443072),(13, 17742765312961246486185599826496476821068677648533459830464)],2311⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 7427640678866669763264867222),(12, 14857093860262169945794243862)],#[(1, 0),(12, 7427640678866669763264867222),(13, 7062314243391653618742411771658372346799593518031744374956)],3734⟩,⟨#[(12, 1814274713780601332174208),(12, 1813388837561143601925504)],#[(1, 0),(12, 1814274713780601332174208),(13, 287413087403843398900773741939964878649654576797457152)],3456⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 4233307052664157222993920),(12, 44572491539299238493159950592)],#[(1, 0),(12, 4233307052664157222993920),(13, 14125873803098441016321686521506673464711032758787292268800)],2304⟩,⟨#[(13, 2011926497416210518993017856),(12, 17337810232299014678497462528)],#[(1, 0),(13, 2011926497416210518993017856),(14, 90034827216888123016893228767575468532541124334761936009831680)],8064⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535686189633192119238656),(12, 52001642784712085843642944128)],#[(1, 0),(12, 4535686189633192119238656),(13, 16480122234044627642189316389547248005577350606819435219584)],2688⟩,⟨#[(13, 1779791487383169833128433152),(12, 38384302352572902819752577664)],#[(1, 0),(13, 1779791487383169833128433152),(14, 199308576012368327894489836613464230270910403910251076030308480)],7616⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 10531048746673030415360530055168),(13, 10531048751391681498914928721920)],#[(1, 0),(13, 10531048746673030415360530055168),(14, 854337443759752482953948571554126448293757223837521608196489216)],4253⟩,⟨#[(13, 154777412718213699092648036),(13, 154777412717791486627582052)],#[(1, 0),(13, 154777412718213699092648036),(14, 3138934024877207521098172830474273439388314836586938376392)],4196⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-12),(-12),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 1107814507301999017984),(11, 160213681373523037353148836),(10, 755947716326174245322752)],#[(1, 0),(10, 1107814507301999017984),(11, 24228655275793255122965076693834296076574782333348),(12, 12307610414745700136260453863873158663015074591043659216012574405634396272869796)],1380⟩,⟨#[(10, 443443490272034750464),(12, 71950162570056697490084986880),(12, 71950431810770842009602359296)],#[(1, 0),(10, 443443490272034750464),(13, 22800474293244593911790496409253436606251425259315509329920),(14, 236756971388576665357512490507667074926752004251662008163755634844905867600816243670479011840)],3783⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (6,7))  :
    siteScore q ≤ 137613 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137613:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dbb490cb4a26f

namespace TileEight.Pack.Dea5d32c96f66
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[181237,186357,187957,194805,188917,208565,162997,210421,198788,213602,157986,194880,155125,206247,229319,218611,155125,249500,162997,254584,228776,211985,148853,305472,202229,212067,219837,246655,162037,435904,175861,243022,206435,194037,212149,423360,181237,201909,204085,262895,181237,322048,181237,239139,258428,190965,181237,454720,162997,243508,204085,240227,181237,265068,211509,264436,210421,201461,181237,555072,181237,202613,256240,243673]
private noncomputable def cols : Array ℤ := #[0,0,(-57717),(-82421),(-82421),(-57717),(-227),0,(-402),(-82421),(-123381),(-141557),(-141557),(-123381),(-82421),494,(-57717),(-123381),(-156661),(-170997),(-170997),(-156661),(-123381),(-57362),(-82421),(-141557),(-170997),(-179189),(-179189),(-170997),(-141557),(-82421),(-82421),(-141557),(-170997),(-179189),(-179189),(-170997),(-141557),(-82421),(-57717),(-123381),(-156661),(-170997),(-170997),(-156661),(-123381),0,(-69),(-81543),(-123381),(-141557),(-141557),(-123381),(-81543),827,0,0,(-57216),(-82421),(-82421),(-57490),0,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-18),(-24),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 443154485083514601472),(12, 47254495076273031855042128980),(10, 346070154729541514101)],#[(1, 0),(10, 443154485083514601472),(12, 914293108129296254660484420114166036858517871516798036),(13, 37082895275272359136739851983053801801376820393955079826227281910174370035536217321417)],3712⟩,⟨#[(9, 6931057453169836032),(12, 47322260625875994531827144462),(10, 756169077184690149916672)],#[(1, 0),(9, 6931057453169836032),(12, 915415815485241960783813713483690689753058901857199886),(12, 22339531668130420772882711942442885563091718306335929027814011639968624882018062)],2830⟩⟩,
  ⟨7,96,(-63),(-61),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(14, 267411369980391919158432890880),(13, 18662986335664811171386303807488),(13, 11256685043900677109555404578816),(13, 14334619515372524908328076424506),(11, 232227094188632464935618048),(14, 267411369980391919158432890880),(14, 4456697691736494244999445710878062),(12, 74855618791277670708131518749)],#[(1, 0),(14, 267411369980391919158432890880),(15, 12403240562627922990116194211118307613555915570661516307122012291072),(15, 806588129946368325307429397248429340619399230989603684890973553477099806592919374184548470274129920),(15, 48394369938881836373575173014302562760097308299699349227273255273481328220677019325796133420438893641671974629954583647491918206266),(16, 73246976471298901808711166784158697581917712045094536139843101630073150841168709652967604339855861342990983448461702259517649878226390058713429943887772602755245885554826042),(16, 380320045892171863265907495887711212860469994605783576550518510383468715630753965639700042448296055745762019266108657720011209765560674058376013806129575939235766234418834931433684117335518567753430156843834),(16, 3405506212317771698415786655583689573270119502468043823010018257385530643168278415511160393559378295236076548493595311653394288579149919700513868320199221751238835133165459397233802381793571694204291153163333724325518537770666055444065702056),(16, 19726401937908794329169585117803220713860067734547358039053938440365480605514592574143150859306602153364089582980135995313303016925810899243243149653068498377206278482524686761376807219659641067507860896242471232355741028265676519674761939431333093307966257598505895372085701)],64891⟩,⟨#[(14, 267411369980391919158432890880),(13, 14262810263898385917155589210112),(11, 261430221168220661898806667),(13, 16191717563483030926683976620427),(11, 232227094188632464935618048),(14, 267411369980391919158432890880),(14, 5039535628657848259065514815405597),(13, 15602424909243253451986281961629)],#[(1, 0),(14, 267411369980391919158432890880),(15, 9479089726266541910668989046798480732621576895887503389379656679424),(15, 499997884305071478826430137958557367870380181455239088798445009612109704426062194678353321349449099),(15, 37988417965731980476742534606478231527033576930290602038083982623996673844362293638294641036612065592575822023769656224919050723094),(15, 1709707722802134455016816432827301557222902219912500162121472209697816646311985948923274248469411573119147412870141941563441940906634121862166084864952123400070422),(16, 305013262550425208224085541404046061137102218716075842170854772471128154270994503856312212878327880574033591003053652184625427425757096867372696637213075084998071444754622181783389037968817902922499777504534),(16, 3201604466327213554443008399863762807031039687439111497482680183764181278331373942003432459927783043864308309524659014806616823735709693750700056379574044618220223768408519057336650282206514545318951560966722939412689756774283651260787942195),(16, 19952515447453205374357000855680013576224035207465587920975784753563900673810401206585976756500976131046097412877427922546422295947620544527900806874809708495037219456374616801812041692563666355172226904371401601540053014301424597150550032705928923977118602707101384744926160)],65319⟩⟩,
  ⟨8,64,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(13, 19532126352532072065149611761664),(12, 51503142458881770073138555494),(14, 3903650383877335038334626028808733),(9, 2837106022684933645886),(12, 41171557896876521036762646608)],#[(1, 0),(1, 0),(13, 48359202528365413615076749574178559580235485770846415052800),(14, 335813145631702375742771050189589729437087580883413332461581403016316487453296826064699411046),(15, 61918528173306727762912293123007801797155437216827952634710147716826851840538337837023927482536317375264655258239570280260207326339),(15, 2545434816119731021460650517340371559128302524357521068281549354892586421570020078903126898642452875724778397363718698045844376539079256017894035768507845604947137),(15, 112736714384180946363899214665905352192094209603958190485319722001171871974329250998502255026779021485957660052448949925254111130696362884347582713546298618381812891204027632305346411057538022673)],25302⟩,⟨#[(1, 0),(13, 419912153562102498859818320),(12, 69206261348991655552057609747),(14, 4396480614694509772575937059107619),(9, 2365794927453249995008),(12, 66942599562869930928394735006)],#[(1, 0),(1, 0),(13, 1039652135754155604355114048176438449826469463263419728),(14, 113860861944733900381904842076177240429766687531513627345765131600608192120013663811050990435),(15, 47247956568473398387586862216394007456378485149769052761958382320432761788891534858468300645650098999164902010678198215266221121158),(15, 1944723885456434174562077390773722734986004413366120586953366891614796588098868257270813485621631819234178050116768550221306045728288805225444843781370082859638662),(15, 94303902414948518133406861704566651291856330385484466710077120543596372095270004784051240145173169341760428307980356979264280247536419902796041701436133372485802371848926076598152331247869914404)],28721⟩⟩,
  ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(12, 13230578561108975033454592),(11, 37843754269086843930),(12, 64640785157658008015592290392),(13, 11256607642411979117479315353399),(14, 2573176312039865099092675248463148),(12, 58234752483608540806249566208)],#[(1, 0),(12, 13230578561108975033454592),(12, 255916615744500612419840473320517999779881157702682),(13, 50718074048568548968241851788724927213860651146432472396642984589630496636335310007410),(14, 79562067996946196621575035138365177184061873841249411804960449506209033503760598949820131648630659006578551134505086131113),(15, 1758110263682485014720092142674475822873196929273888920738877544358059046598991472301205007836273616584651905934335899568346074672954157846630875737602056366799061),(15, 84728914610063069065327880332744758631997450220020546219665288708545972237188873420991731030737818229303424958468474456245548523145900678864925184703877311620559070487875070548375123773144381653)],21611⟩,⟨#[(12, 10882989356336368449486848),(10, 639324406751120038574080),(12, 39433233510367900948551113506),(13, 11120556985607052741101706285981),(14, 2947467541303932063795536503776797),(13, 9988919576014752685964269810059)],#[(1, 0),(12, 10882989356336368449486848),(12, 202672067484782157473673336237139935971831076264869888),(13, 39150790608600117989734863654306144522851966363158184821563194808951372150694809455394),(14, 71320250593363291035282755896538218092202451492085357875150430786087590618590917936744156818507597923627184051923629104831),(15, 1798090399467054423430331922318298462196972199723652473759098881173658160902134396063682620708340651540293267054255030107934398994622965898832714988019592733803740),(15, 90913281446556983634378038675584540572672174495009787218152550475176982011359692500562058230030714853608847895019812800560605340792827888259592604874278339845018715550600737087803641129086473831)],24225⟩⟩,
  ⟨10,64,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(12, 37259787948938106161156065158),(12, 51376568220946571182242784626),(13, 14993206515979362741511757060007),(12, 38402362487478472583647717540)],#[(1, 0),(12, 37259787948938106161156065158),(13, 28090442337425802879869728013899898735549923045301522681080),(14, 338581913039214368499528784743547168090815112509498155636858269911393685042238931794483635359),(14, 127324636979809182510273155185618509940160990744356135889907995769485000263448086601094314276938648647872612571173035666755)],12904⟩,⟨#[(11, 195479040167213499244911885),(12, 54940416196497145898380560126),(10, 461021316254809834127482),(12, 38397470263376172223022385444)],#[(1, 0),(11, 195479040167213499244911885),(13, 25338218034551631567760011348767765602679812547861873306635),(13, 68654633249985104803080228394975451229363822743756303503178587016355775758960179637381),(13, 244579457762361823733422929758743300963882831161705620732591945258783922291778031695137967691139251278264217761193)],6863⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 297124069105170433138963251200),(11, 196243989750550096255685906),(10, 907082125008685516800),(1, 0),(10, 604462910370814297113088)],#[(1, 0),(14, 297124069105170433138963251200),(15, 2136701453039128954424078163182036160270254459036122926281520645394),(15, 86674908174282628484762570618013743082918012055511751042568266210506517763936706435737598984520978),(15, 3515951979899393311541907075874785182861199197658750694893044436191785332386420300198515110515601197128599350488247156636260042002),(15, 198862095089759955134356842207256548137968182621248458784182114132889330778880808503451807835604335090690913059442964019903042773529753402673838019109063058065170)],18071⟩,⟨#[(14, 297124348905384543229061365760),(10, 777314667109681293858450),(11, 75594771065876735066112),(10, 755579358539458921104000),(1, 0)],#[(1, 0),(14, 297124348905384543229061365760),(15, 1083546396975046272203445223300171932570783282934916888852456604306),(15, 43953863727848767098919227686468419604962273326775506423056503972068195246262149716417810411356818),(15, 3515951980499601225636571913372272663022800119721473396625660198807018985120205141300480276932726138141572275034781117766020171026),(15, 142623956430526445108464257761845039705289329944310634690195219692792292401400370565820245660625848499652503613345690411520649939008552282339331535678001113531666)],18034⟩⟩,
  ⟨12,64,3,(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19966135285907725832907890098176),(12, 39623752664265687319969794048),(11, 232227149501829900602967552),(10, 906695230106475778016000)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 3370906103235450607996451788458381371634571598843348341606576031744),(15, 239270703349493774390620453113914325888544005587574964185963139830688491866100698565279866599509504),(15, 11785538556876886393085436520379849605238414153648540855133872506467958203136800480034417691207653999594799367054362788410534400256)],21248⟩,⟨#[(15, 19966135285907725832907890098176),(11, 176891731901497385400177810),(11, 232227149501829900602967552),(8, 9259541571370516608)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 1926109010199270198455289079244645861428973722749069180352328172690),(15, 180662770479243691392510862507228588445992573954400107800519657289475114587220970162000818489330322),(15, 7675146910964453072400569202378981842607463277051486930286275347499000268386409224661945485912244467270849189630090199978140568338)],19730⟩⟩,
  ⟨14,96,(-28),(-26),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 869280528456493062212345683665),(13, 140269678499976731591720305),(13, 140269678499554467587046769)],#[(1, 0),(13, 869280528456493062212345683665),(14, 35257205890337385080080612895079748459147610751662596669881410),(15, 23430770101190503323076356488138211422134503257736505452002992686189623577535803973456935622138291)],7969⟩,⟨#[(13, 116085221530079772555613824),(13, 116085221530502036560287360),(13, 116085218071315258735072896)],#[(1, 0),(13, 116085221530079772555613824),(14, 2354200537533248862966676047495045611320280728721046908160),(15, 782269561585820033680451060665979649706815706854627253924788204825159208055406865965486457728)],6144⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(11, 37815210309438373852014),(11, 154780302289279567383983982)],#[(1, 0),(11, 37815210309438373852014),(12, 383264234660103283681364691735557298967846899896142556)],1902⟩,⟨#[(11, 37815858827782612058112),(11, 287524695957171987253262190)],#[(1, 0),(11, 37815858827782612058112),(12, 711843254568293356018858219039698241196918458006562670)],1902⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 9905751805545860237228548293),(14, 9905752986209542946992742597),(14, 9905752986209542946992742597)],#[(1, 0),(14, 9905751805545860237228548293),(15, 25713906769600873920441921378891637512066823994403846171672970),(15, 1043079979222312932414098760969459077694128274941250031567212345205266440623126937350899688015)],8390⟩,⟨#[(13, 18583518464225119619217802305536),(13, 18581042281878195962713840984064),(13, 18581042281878195962713840025600)],#[(1, 0),(13, 18583518464225119619217802305536),(14, 1507495664224330580442532402026953135498685586658782387136970752),(15, 1502777940284948470139916588308971170673464120351634469672970792913663076195752481151757497279348736)],7622⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19966135285907725832907890098176),(12, 18138315521849799488831488),(11, 113392162855890963136512)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557585918006663594787906477075686285629927819215552437863215275560321067750191698418860032)],22016⟩,⟨#[(15, 19966135285907725832907890098176),(12, 18138315521849799488831488),(11, 113392162855890963136512)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557585918006663594787906477075686285629927819215552437863215275560321067750191698418860032)],22016⟩⟩,
  ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537144383081472),(13, 11409551771660361537144389372928)],#[(1, 0),(13, 11409551771660361537144383081472),(14, 925638685941397890734765000942108534637679391213868503506360320)],2976⟩,⟨#[(13, 7606367857218307323852736172544),(13, 7606599970975673332654279758336)],#[(1, 0),(13, 7606367857218307323852736172544),(14, 617097165216347771804556046510848072881921443044336600008893440)],2976⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 267411369980391919158432890880),(11, 113392144832696360632320),(1, 0)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746620636780240376573338305981767690826316313343056412672),(14, 26857276129382131072076982298108683617906230590779894660545137022792389654267399336099840)],15072⟩,⟨#[(14, 267411369980391919158432890880),(11, 113392144841492453654528),(1, 0)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746620636780240376573338305981767690826316313343056412672),(14, 26857276129382131072076982298108683617906230590779894660545137022792389654267399336099840)],15072⟩⟩,
  ⟨20,128,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(13, 10847535767981724064158180186112),(13, 10847759117026897866898207152128)],#[(1, 0),(13, 10847535767981724064158180186112),(14, 880045135266744479525286676606292203784037645868855374477537280)],4253⟩,⟨#[(13, 10394394405247027514260357912576),(13, 10394673062648448686285127686144)],#[(1, 0),(13, 10394394405247027514260357912576),(14, 843285305649111555199617250394697314277756743794531152978522112)],4070⟩⟩,
  ⟨21,192,(-21),(-19),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 1321249091125384415694341485372416),(14, 1321278938070632473337727658501120)],#[(1, 0),(14, 1321249091125384415694341485372416),(15, 13720608347317888969314446731003814661620174495165870969078698493952)],3977⟩,⟨#[(13, 10322872559259362561750827274752),(13, 10323204147642488820311972123136)],#[(1, 0),(13, 10322872559259362561750827274752),(14, 837466702815055290561237188555672768842516888530744145961034752)],3977⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 35965566214494306023731438),(11, 157492273427706069788394514)],#[(1, 0),(11, 35965566214494306023731438),(12, 479000074337220124804520269255605962968695862329869568)],1280⟩,⟨#[(11, 47238166745108333199360),(11, 157492273427706069786596370)],#[(1, 0),(11, 47238166745108333199360),(12, 390012157334542638983893792318731279365146113017979922)],1042⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 22343076878943108082340305325056),(13, 9825917094479267232703873810432)],#[(1, 0),(15, 22343076878943108082340305325056),(15, 6530467692723332690273403079729007276251718862447396673933537201152)],23424⟩,⟨#[(15, 22343076878943108082340305305600),(13, 1624942710489371104423968768)],#[(1, 0),(15, 22343076878943108082340305305600),(15, 906348955299000208318160041990168317510194442122709442127462400)],23424⟩⟩,
  ⟨24,128,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581081651285924511744),(12, 49523646200729509700515662336)],#[(1, 0),(12, 6047581081651285924511744),(13, 15695628235334881743126059087621610972487291944531281316352)],2560⟩,⟨#[(12, 6047581081651285924511744),(12, 49523646200729509700515662336)],#[(1, 0),(12, 6047581081651285924511744),(13, 15695628235334881743126059087621610972487291944531281316352)],2560⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 16622757716852056843317358),(11, 215539606846825767719929234)],#[(1, 0),(11, 16622757716852056843317358),(12, 574816133102101004037466160739612324651200184495113728)],1536⟩,⟨#[(11, 56692129841583528345600),(11, 215530162113860028427703698)],#[(1, 0),(11, 56692129841583528345600),(12, 533730396619773646145989480988388183498297735377397138)],1426⟩⟩,
  ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348279573268622724058523129),(13, 14262461977613075798947340893305)],#[(1, 0),(13, 348279573268622724058523129),(14, 578540069629768236624995357521606834317806480454256119594656370)],7289⟩,⟨#[(13, 1131963673211296686072270946304),(13, 15394077335801290200789855245952)],#[(1, 0),(13, 1131963673211296686072270946304),(14, 670342009173323879486930604550398386244785438859567512533603968)],6217⟩⟩,
  ⟨28,192,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 16545769764823793435473985232896),(13, 17786375697628219400848771383797)],#[(1, 0),(13, 16545769764823793435473985232896),(14, 1392596394488640591768872838531284750341155432089605162219340277)],7183⟩,⟨#[(13, 13946091167188108835820121621248),(13, 17115604439007984769013781628928)],#[(1, 0),(13, 13946091167188108835820121621248),(14, 1259921034481474545800839425130183228180813035949941558658206464)],7680⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 16163096441973711547885984689152),(13, 12677511894677344146735706933760)],#[(1, 0),(15, 16163096441973711547885984689152),(15, 8425896104503271874749437451484936029447699112353232044696126109184)],16384⟩,⟨#[(15, 16163106113380268464919382327296),(13, 6339258893536197139235011040256)],#[(1, 0),(15, 16163106113380268464919382327296),(15, 4213275879186454232683907044616960540411446259348406863224318727168)],16384⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 580426090353408798071193600),(13, 14262229887467541571149542463104)],#[(1, 0),(13, 580426090353408798071193600),(14, 578544777788301409557334956467469455753513242253291901734098560)],5760⟩,⟨#[(14, 222845075329623093514705305600),(13, 11410016036954025417781960251008)],#[(1, 0),(14, 222845075329623093514705305600),(15, 7583294924569837387866866637660555004158929473947711961885858338432)],15360⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 20212774494065107484393833545728),(13, 20212774796328749615137767088128)],#[(1, 0),(13, 20212774494065107484393833545728),(14, 1639773372638788003487323931712302722094484967456536921649037312)],8163⟩,⟨#[(14, 19809165896998216707359187076),(14, 19809164716327264026712154244)],#[(1, 0),(14, 19809165896998216707359187076),(15, 51425156099236213693815182779346212521863525102191992168005896)],8324⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-18),(-24),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(10, 443154485083514601472),(12, 47254495076273031855042128980),(10, 346070154729541514101)],#[(1, 0),(10, 443154485083514601472),(12, 914293108129296254660484420114166036858517871516798036),(13, 37082895275272359136739851983053801801376820393955079826227281910174370035536217321417)],3712⟩,⟨#[(9, 6931057453169836032),(12, 47322260625875994531827144462),(10, 756169077184690149916672)],#[(1, 0),(9, 6931057453169836032),(12, 915415815485241960783813713483690689753058901857199886),(12, 22339531668130420772882711942442885563091718306335929027814011639968624882018062)],2830⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,1))  :
    siteScore q ≤ 137615 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 16 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 16 * parityCharge 8 (bank j).d)) -
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137615:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dea5d32c96f66

namespace TileEight.Pack.D4ea45db4c7bd
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-61606),(-59046),(-58246),(-54822),(-57766),(-49005),(-70930),(-47117),(-53004),(-45594),(-73554),97440,(-74867),(-48249),(-37677),(-42548),(-74867),(-31610),(-70931),(-24909),(-38361),(-46522),(-78003),152736,(-51213),(-46362),(-43136),(-28370),(-71539),217952,(-69299),(-30426),(-48973),(-55513),(-45882),211680,(-61606),(-51577),(-49517),(-23155),(-61606),161024,(-61606),(-32992),(-22361),(-56946),(-61606),227360,(-70931),(-30669),(-50079),(-32269),(-61606),(-22138),(-46573),(-18693),(-47117),(-51622),(-61606),277536,(-61606),(-50918),(-22547),(-29364)]
private noncomputable def cols : Array ℤ := #[0,152602,123469,111117,111117,123469,152192,0,152128,111309,90637,81446,81446,90637,111117,152589,123469,90637,73894,66726,66726,73894,90637,124122,111117,81446,66726,62630,62630,66726,81446,111117,111117,81446,66726,62630,62630,66726,81446,111117,123469,90637,73894,66726,66726,73894,90637,0,152947,111552,90637,81446,81446,90637,111296,0,0,0,123725,111117,111117,123725,152448,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-6),(-12),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(11, 42533599297603823075328),(12, 43335760795020595481025445888),(12, 43335760795020595481025445888)],#[(1, 0),(11, 42533599297603823075328),(12, 838340793152463931082848488476750635347712750314061824),(13, 68002779560722130865916615706956842484648360405897188413896281519755989028567742152704)],1216⟩,⟨#[(11, 37806621128715213340672),(12, 75529456847104777161540894720),(12, 75529456847349941866255876096)],#[(1, 0),(11, 37806621128715213340672),(13, 23934755236485860041148627018144792829529831591336299986944),(14, 248534553134920753196340526428884342085579037892556601392050119138481783506867931092473610240)],4096⟩⟩,
  ⟨7,48,(-51),(-49),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2120110227212222499851649024),(12, 2418442583729511916636608),(11, 156783570759607596921914573),(12, 54714833422563450688378030860),(10, 680478484004495002501696),(13, 2120110227212222499851649024),(13, 16924706242504284614773179841203),(12, 35407805781502772154505365670)],#[(1, 0),(13, 2120110227212222499851649024),(14, 42998510877308397588631127253179877958104343757161981643200),(14, 33021989996682328246764688018841618599457414562756464009191850079048744756033897795814215309),(14, 38992619164419697808886180658246409153111276445232970005942984260321278366159826177876693656896395033992193194347311651225),(14, 14198648878810968320249749280142443883192188532467084969461481629077333550450296328977965420317043440007508033708295396718896047849134154555596439804889),(15, 19788470502067865808160404994317347313035412080947696571884723803883487280901661635841922446906444141033749497548899907169954615575381730994115367013825862123739515987586016814948401876878466009),(15, 2038090095036511147359550629488012379411155991416507571733879116517118181401674931769530665820836627495260037848327058131702712982981421775135694967738549551918658610608128400578747900084064687220925797884622231773250869343884),(15, 96091919400404074953168181270666030193058126212603537514293510910415415439174415934369021794440948068792933358459217976212734525263529872517605881729696617788164664772582402606344441155218001410901206350670171603046243616868683069979629980389593858798534450)],30158⟩,⟨#[(13, 2120110227212222499851649024),(12, 4534579388688432055508557),(12, 6405535686244486759684364),(12, 39877086227271918605726964109),(10, 696047536017013473687117),(13, 2120412495565118454014730240),(13, 16734148403493798987733749308364),(11, 75528623330714490743529075)],#[(1, 0),(13, 2120110227212222499851649024),(14, 42998678504239244660225756860283989468019317931107347648077),(14, 13626872117698619596873460699852573251997729360177290770595475719670319094574361017833305),(14, 20794716374652738703406121476222822306260792886435710347416996379894620044295786495245637656694777832067450898018504745190),(14, 8473062533502528215512685603378322096882736454521767995526118896963094782975190013373505534165727781677873241850561140820687686016922235129933754426163),(15, 11808411533543089831983602978920040445578058165066336560360859066272871304189087623966493760385889246480844609447740250229918246861703830939601073061788926822061614903354873971069218970919576371),(15, 1700463280207984303442964752439334976555395140881051287032392688398053746960729619486773434263751854957859419718428845107313017055066285103391004547367923444793274475083307877192870815812799919047113136172525059330865622105855),(15, 72637545322840844050717966051525996853032255975570534779073731355597365614444376172332920295162848548315685324170400498809070484161424830705717042683413402878102456080622332932363108915085219181279235542143091464220552929519489355376897500116180546878227826)],31759⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(12, 76035818969679430903196602368),(11, 197419537100670987603072282),(13, 14896496297710505379500766795277),(7, 43687136025241293),(10, 937774521581482323766042)],#[(1, 0),(1, 0),(12, 1470746636288875021574677366715681341001237498447843328),(13, 79477001154976280622804952121131544340312184274658547445924471462964069659404034958618),(14, 113504879460841683992659327442848375452438648182782339611042975102661508316409925886971693155522132244522731290534110632743),(14, 36217290798369423178054740719389484998315168396139296587981403073098797318653294788278158457874790401135220894323264891131951216921144583637000052038516),(14, 12282140570480199630359743766472061681920011151431377046608644035363433811330937058854580615121953072857430990511823101326540051635772923654400923790261510535876003774513363208822414)],12123⟩,⟨#[(1, 0),(12, 4473173593087042642722035),(11, 208953408085791602917926374),(9, 3788968438499345694720),(8, 36028797027385472),(10, 983360113945495231608768)],#[(1, 0),(1, 0),(12, 86523760836820308581117763043043005722766059977971),(13, 20979068627937826074262566990328454889371988335651510195446235388239836785948451615449),(13, 67349978324343404022297725557821398271711580044288152791769878761589976841384994681597435008354882020415760970457),(13, 166750469625414367106814402914674256835030219344303512956632253778644008922538687617939153816410652792633066205031118321267273986959406216025),(13, 604524092431187137331750244079217620830023716350375127993344441297090584787075764711720666599731480959537084709493291063090497598360863751684448071964608163503440869145)],6323⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 92573166814912840151040),(12, 4172315145192182667230144),(12, 41849387591808282740045066240),(11, 261203589772343682333279949),(13, 8716204435171980174932952748301),(11, 274873006721149546989645607)],#[(1, 0),(11, 92573166814912840151040),(13, 938549534227967288726557716080608123075157510793251776),(13, 32834400416425658027924995794073340321991881692935650820227465935203962747076081929152),(14, 39251348542674653484786222666503584021357343116274679467547964019049158092237131083748520726809625354985980697631470178957),(14, 23692215926216866614275140525983448442437238637602067443181406350463884158595956688590906671329751130395936593068036993069561306733984801325110611944346),(14, 9350228113251072904469297088674859696182772913405051797992616791944559624895807309596681166059556579671096786828789630865583217935932495906659226725463974721876402438240467581266625)],14584⟩,⟨#[(11, 103055997966556968230912),(11, 120011443266768160653208551),(11, 69757865656005269497710272),(12, 28983819067582745406691608742),(13, 10174633213426333819953943048666),(11, 85043178176877469316685)],#[(1, 0),(11, 103055997966556968230912),(12, 297270760117287174102056403504311756696107465689117671),(13, 19052173623419032694957610364981697453120721532372220239037864038516770113806829578919),(13, 103467637912377314385784390033271253789576554576842561750042294657032992086919535643192152876129321438150775026509),(14, 21937164397938961784128821048137405830031503379282621801347578426590932325115034211788588505789604213859240155222307015481270480281536075123722396558631),(14, 6952164905394164796281552608085059969114831258955310312815770414826816415804208764362284792422236583312508704912243472110043535446963405501884733197031832251003124297368326305885044)],11346⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 983005087095081503884096),(10, 966905459620459482055104),(13, 14802617961295186188238734448474),(11, 164490472373024495143093568)],#[(1, 0),(10, 983005087095081503884096),(11, 37718597392277014430874874046184474410328739284224),(13, 115800237167936219417810298122118360392991164633089347749982770570630146778128554089562),(14, 87932992740337744714566953149914003439004496209494245659184852666654303594077279026926716101042378812440686555615948349850)],8973⟩,⟨#[(10, 998574139107599975069517),(11, 183814400634866001644618701),(13, 14864483841878179880434279544563),(11, 164432840132852207537226944)],#[(1, 0),(10, 998574139107599975069517),(12, 771299956389892390475123391410508675392925235432236826),(14, 256682199671485890373790644589289481955663243954004127535532793319272179322232457564709412365),(14, 92321067977225954147272854984040665282788610379644358262253089225477177168679765138961651119846593741673660252477050806989)],9280⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2352261768122343295663521792),(10, 680684856953819628110400),(9, 4620710844295151616),(7, 36031013357363264),(7, 36028814333059136)],#[(1, 0),(13, 2352261768122343295663521792),(14, 57901007207322625924629137638078720602623097058635901129294400),(14, 18349561635047243628491717049388613726478095161128551035462761485884567521280128293695750720),(14, 6460810079081110160448896805268641115297395045779453705808108138950259926238143253200778866026661148514431443358430364288),(14, 2252111844426843183802404606978499392576424612860967938935537951984234467831105259442788883029456013451765088303876687754945352248638827130846125327040)],8918⟩,⟨#[(13, 2352261768122343295663521792),(10, 696047536017013473883725),(10, 590872552861401088000),(9, 3423037026124591530355),(8, 13889102078665556160)],#[(1, 0),(13, 2352261768122343295663521792),(14, 59206724062915354884405405682591053909390817638092443778597453),(14, 18763359854333357655525107112649839305846960870374500290145346656849308890917672184963711565),(14, 9688819458366217448597046807816272415233110717967786405840683997690761477595513377842418326493870317002923143610417906624),(14, 3684307652724927889247708852169599093472447995514588075275388464116298095166431819323123983054907923814545243976438580383680947759111518840232158528640)],9622⟩⟩,
  ⟨12,32,3,(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 157963506562056157934265139200),(10, 983211460044406129492800),(9, 6931039826624053248),(9, 3541788394984398913920)],#[(1, 0),(14, 157963506562056157934265139200),(14, 83615939391411540011281167992981460948042081157204030444372800),(14, 26498948939545301516047128261973924463290206511268269825751345438263657271638392807501693760),(14, 12271463375755818749837822366550813617870258445519262248263685877065442752940395622589599394151526398475904413737201272000)],10150⟩,⟨#[(14, 157982850555833674710824632320),(10, 998574139107599975266125),(9, 6931039826624053248),(7, 36312471019980480)],#[(1, 0),(14, 157982850555833674710824632320),(14, 84921662377360599691126545563992651077288142555661190283723597),(14, 26912749071262831878095988983178239418824177898884328354248628695612488506932306825710469965),(14, 9174592502427490989807741090344934861228317084529496616758928015712361327653078141737658029371206135916286427017810609037)],9844⟩⟩,
  ⟨14,48,(-16),(-14),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 48289093647738835965135552512),(12, 48290544299800878875331526656),(12, 48290543414249076946216157184)],#[(1, 0),(12, 48289093647738835965135552512),(13, 30604463167392266287563689340721170614063749969384587132928),(13, 113659648907340437257072798513066038580286368078115142248006171294506124484359258374144)],2688⟩,⟨#[(12, 70809262150316565488105947136),(12, 76035393188338390912318832640),(12, 78008359240397663796323942400)],#[(1, 0),(12, 70809262150316565488105947136),(13, 46532177419511359845403332692750605900048103721131350425600),(14, 369935406029829900422392389861543928944747762775382085682524163146754549181715946296201707520)],4032⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(10, 295725422494148447475),(10, 847015977098384081880000)],#[(1, 0),(10, 295725422494148447475),(11, 16384241539034728506355738271448210470248737774771)],960⟩,⟨#[(10, 605587713555772486656),(10, 1118817221809448256196275)],#[(1, 0),(10, 605587713555772486656),(11, 21642077013952705520479089480710536434904968594099)],960⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77405273557718589972680794),(13, 77405273728855378362896474),(13, 77405273557718589972680794)],#[(1, 0),(13, 77405273557718589972680794),(14, 1569620422772376393747153159960062242493426684389757460660),(14, 497432567764472532156439167605348352022511620069162093387163211326396465190118432256270)],4186⟩,⟨#[(12, 64154556371694881842928971776),(12, 72067698383144508847081811968),(12, 72067698383144508847081652224)],#[(1, 0),(12, 64154556371694881842928971776),(13, 43166176661452693035105682682950670209739434683886356193280),(14, 342687790420932729799961214205726825056057980894707418824926980354798245775775229982320214016)],3765⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 157982850555833674710824632320),(11, 149270151444708062081024),(10, 787042614969202744388250)],#[(1, 0),(14, 157982850555833674710824632320),(14, 50067376727953020145102469528855692572846583956759564107776),(14, 21215066510226401129672559998279701820392967583857443145083886942530242182814018230309372570)],11111⟩,⟨#[(14, 157963506562056157934265139200),(11, 149343974449585175083008),(10, 665440523987904865396377)],#[(1, 0),(14, 157963506562056157934265139200),(14, 50061246745789556589669036140747091336112109000270829682688),(14, 17936509686034727460706486879947762797317197780015092007723246291028048499539497767931986585)],11110⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44568925562308861550167852544),(12, 44571282023183813503131059712)],#[(1, 0),(12, 44568925562308861550167852544),(13, 28249544141023243291258913906589309265627557920795670875136)],1488⟩,⟨#[(13, 232170912356287835809100301),(13, 232142096754108502597808653)],#[(1, 0),(13, 232170912356287835809100301),(14, 4708405904159440438896726961584071947359022445792116253722)],2269⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2120412495565118454014730240),(10, 1004021749736838895616),(1, 0)],#[(1, 0),(13, 2120412495565118454014730240),(13, 5249966534975726290188145797974552659437198792211619840),(13, 12998287557109564721382827930622438318221962956940770160573387519708460028542115840)],7741⟩,⟨#[(13, 2120110227212222499851649024),(10, 1004021749736838895616),(1, 0)],#[(1, 0),(13, 2120110227212222499851649024),(13, 5249218154782408800817686343926377682421635984680337408),(13, 12996434657497733014830934596945590712135020727245971620711370698264059443787120640)],7740⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 47299889136392261447656147968),(12, 47300432208537791456855723008)],#[(1, 0),(12, 47299889136392261447656147968),(13, 29978591987333149142317805112114056024056813933849152067584)],2381⟩,⟨#[(12, 39618917550706437680772680704),(12, 39621335402345666939122093056)],#[(1, 0),(12, 39618917550706437680772680704),(13, 25111089042606339084891622550627668591544619741006855673856)],1984⟩⟩,
  ⟨21,96,(-9),(-7),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 44569468191732533796785883187),(12, 43331528152447157027435919411)],#[(1, 0),(12, 44569468191732533796785883187),(13, 27856937904571624162906463673660924041980132204263968133222)],2003⟩,⟨#[(13, 11409551771660361537134919575795),(13, 11409551771660361537144384129267)],#[(1, 0),(13, 11409551771660361537134919575795),(14, 925638685941397890734764997618791021288036006923106128530035174)],2195⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 162922924494727479296),(10, 755947932428587950919296)],#[(1, 0),(10, 162922924494727479296),(11, 14623730044450697108962023105977875093404035973760)],640⟩,⟨#[(10, 369295873819352891392),(10, 756169293357472465355392)],#[(1, 0),(10, 369295873819352891392),(11, 14625725961145965721427648174666850510775933993600)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 176534118419298600529531872870),(12, 40362285963454553254053961728)],#[(1, 0),(14, 176534118419298600529531872870),(14, 209573281338875717030404311711504171968607049293247169153934950)],11916⟩,⟨#[(14, 176553462413076117306091356160),(12, 13177807996689919060631552)],#[(1, 0),(14, 176553462413076117306091356160),(14, 55952806173205600055971401429412307425060038580670407753728)],11917⟩⟩,
  ⟨24,64,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269797459181373227008),(11, 193475354809928062382376192)],#[(1, 0),(11, 47269797459181373227008),(12, 479080293818827848943320992222187130378992908219450624)],1280⟩,⟨#[(11, 47269797459181373227008),(11, 193475354809928062382376192)],#[(1, 0),(11, 47269797459181373227008),(12, 479080293818827848943320992222187130378992908219450624)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 236782099258598096896),(10, 907137518914305541066496)],#[(1, 0),(10, 236782099258598096896),(11, 17548875236679890228908661216529240686822521307904)],768⟩,⟨#[(10, 443155048583223508992),(10, 907300080846455106306816)],#[(1, 0),(10, 443155048583223508992),(11, 17550871153375158809049195979398366366028487590656)],768⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721412070591698496915827),(12, 20063938029317019353312660864)],#[(1, 0),(12, 2721412070591698496915827),(13, 6357998693403281417756732629036578303911400620128826562291)],3456⟩,⟨#[(12, 13874905178264643904622297088),(12, 66862363865208902326113745587)],#[(1, 0),(12, 13874905178264643904622297088),(13, 25583969678309660940862988305123438097160179793342463109811)],3456⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 1721510810285620051620346649),(12, 9170306804794925507484269722)],#[(1, 0),(12, 1721510810285620051620346649),(13, 3451534725334784126505610244312122248283671499213212071859)],3315⟩,⟨#[(12, 1814274713765629715967910),(12, 1813388837613929389780902)],#[(1, 0),(12, 1814274713765629715967910),(13, 287413087403546764072400080995090303891475319974633292)],4006⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 128251736684163481445800187494),(12, 52001945163740942092760778010)],#[(1, 0),(14, 128251736684163481445800187494),(14, 270022714431074340003030337962597432775779037964725792614128512)],8422⟩,⟨#[(14, 128271080677940998187999943629),(12, 25270177440422261781657815680)],#[(1, 0),(14, 128271080677940998187999943629),(14, 131214974836111331215155816281039361814519222780677316731856461)],8423⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1771932511072671706459722534),(12, 55716369818293866527957977920)],#[(1, 0),(13, 1771932511072671706459722534),(14, 289302439900883894557442377131130871665583315867671416481095270)],7782⟩,⟨#[(13, 1772234779425567660622804429),(12, 42601942527114369237960362816)],#[(1, 0),(13, 1772234779425567660622804429),(14, 221204290024173284144622265410233286614004869722272126875590925)],7783⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 76033400158485136275610271744),(12, 76033400201986252113289674752)],#[(1, 0),(12, 76033400158485136275610271744),(13, 48187158876716221348311134472233513531230757787855086419968)],3930⟩,⟨#[(12, 2418841231685700772802522),(12, 2418841231630312874553306)],#[(1, 0),(12, 2418841231685700772802522),(13, 383217436600931101145459241845874367438676744650268596)],4058⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-6),(-12),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(11, 42533599297603823075328),(12, 43335760795020595481025445888),(12, 43335760795020595481025445888)],#[(1, 0),(11, 42533599297603823075328),(12, 838340793152463931082848488476750635347712750314061824),(13, 68002779560722130865916615706956842484648360405897188413896281519755989028567742152704)],1216⟩,⟨#[(11, 37806621128715213340672),(12, 75529456847104777161540894720),(12, 75529456847349941866255876096)],#[(1, 0),(11, 37806621128715213340672),(13, 23934755236485860041148627018144792829529831591336299986944),(14, 248534553134920753196340526428884342085579037892556601392050119138481783506867931092473610240)],4096⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (6,7))  :
    siteScore q ≤ 137614 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D4ea45db4c7bd

namespace TileEight.Pack.D775c90fc6302
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[22880,23520,23720,24576,23840,26142,20632,26544,24972,26942,20006,24360,19648,25966,28906,27610,19648,30848,20632,32184,28844,26740,18864,38184,25520,26750,27858,30946,21920,54488,22320,30762,26046,24528,26870,52920,22880,25368,25752,34192,22880,40256,22880,30134,32696,24128,22880,56840,20632,30687,25752,30240,22880,32982,26616,33562,26544,25424,22880,69384,22880,25648,32942,30902]
private noncomputable def cols : Array ℤ := #[0,(-306),(-7456),(-10544),(-10544),(-7456),0,0,(-306),(-10544),(-15664),(-17920),(-17920),(-15664),(-10544),(-84),(-7456),(-15664),(-19808),(-21600),(-21600),(-19808),(-15664),(-7382),(-10544),(-17920),(-21600),(-22624),(-22624),(-21600),(-17920),(-10544),(-10544),(-17920),(-21600),(-22624),(-22624),(-21600),(-17920),(-10544),(-7456),(-15664),(-19808),(-21600),(-21600),(-19808),(-15664),0,(-284),(-10434),(-15664),(-17920),(-17920),(-15664),(-10434),(-62),0,0,(-7408),(-10544),(-10544),(-7408),0,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([1] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,4,(-18),(-14),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(8, 40744373863878656),(9, 2716797460373755749756),(8, 5350293949774860448)],#[(1, 0),(8, 40744373863878656),(10, 410373014379125803265861911417554025790845308),(10, 606369309041483707479648630626873498016743199725439385433482637852)],646⟩,⟨#[(8, 20964159675582976),(10, 918874343159008086507520),(10, 945230153882582843987990)],#[(1, 0),(8, 20964159675582976),(10, 1085534615163570458071158798204482568868407296),(11, 5448262881505448611254187223804558495643829794684329883668666182587842582)],858⟩⟩,
  ⟨7,12,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(11, 126385014849795135995904),(10, 1134475804135438860679168),(10, 659414083426161216794624),(10, 659413709013448181463598),(8, 13858139831227433152),(11, 126385014849795135995904),(11, 249765104208340604910020212),(9, 4195602037660674908496)],#[(1, 0),(11, 126385014849795135995904),(12, 359422772766019436754036657246066762210876807921205248),(12, 10991482776039893749468472634347282075991170218342053378136366777999718162825216),(12, 290736369813494539579132036870770194337283576421621980639815117576463016660897832840088539982620020040238),(12, 6143661788085199180326918471247904658276444430047570674794433187029227002298320679501139870424154924809132481670297331653917926126),(13, 522532998104665840826167942739595539576125584402037491775174018499070488848173620109506533034442242533806161740508970673783775870612453187140556902983409841601045054190),(13, 2235988049793910713169149074190849093443860983838177670968731216239158216677674533280687222248920637359263671062051063917729430795477086372028085718691662245404092738984893769859576845013394540898),(13, 6177167699903850445195243049889530877125246218867039612648040441802880113493950349452949824150141265354909472561656279273291253698609846663694872471172731268790496176567074299410523417006852223287431511112681786543568603826)],7786⟩,⟨#[(11, 126385014849795135995904),(10, 235426440982622352108),(8, 11728715675672258244),(10, 1077752049679039900566416),(7, 46522558178142546),(11, 126385014849795135995904),(11, 251579390055651560234681984),(10, 813082547465602053296852)],#[(1, 0),(11, 126385014849795135995904),(12, 156423413857110133686447087010465241627951864857324),(12, 1175706871514013716924806808690448265026817035361166263813922062686715900199856),(12, 150438104530621132619436024803891990090121503849486111836669943901757701461721869208717844612848084256576),(12, 3131980551311460138320947145408225425200912299112112941397995966584312286332309297296009041694950671669769326614937362647807698834),(13, 266358769292545615186374875823466144523285791922125201465616991454606316619729890064646208902032323485670480964912664087821198896335315735633359307255161049264406677394),(13, 1608575876471006669152609681098329332040161484538633852323351206530664150645389167933559471677999276162638630302974855727952840294711405504235828066995981635574730066268314258218992953025443155474),(13, 4954220370221010814410862716230607632486752192576553182716973774740760987937710185679588096440877315555825848249529924179960606385416691912237483128362020772583754579581629294736176738286752866060242605795373305483844833510)],7738⟩⟩,
  ⟨8,8,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(10, 1148656790431246231826432),(8, 17506292196271372018),(11, 214235566408485632519982426),(6, 142942955636768),(8, 16638210448631966438)],#[(1, 0),(1, 0),(10, 1356094581925897364993796639594188678300463104),(11, 4191406617764452518053977852275335765929781047009284641249041011545501938),(12, 368387964509760570637855297652001876754320054120985814197411247645115634126300581808994553526054160860748),(12, 7212326637796073231802019020632998195117198468108229098587533209452245707141764135927181287868448055163226173123043767552832996972),(12, 151555705362926235542144681103040831635840020782315190395132652529180223058374686803957303422112240747476482210436157831970344255824025056819023626816120658)],2893⟩,⟨#[(1, 0),(10, 401609302606382789532),(9, 3546003750998528688512),(11, 216503415609809705408185678),(8, 10561629912001712786),(9, 2363101774884739612928)],#[(1, 0),(1, 0),(10, 474136577459258733084817980118745683489692),(11, 1326369318847070784743895750018631724460764744173773678007198003038315804),(12, 254285002713269647174036906515670556992800037520018427953532593616432144754107418069409272914080036506218),(12, 5314005869105860305471454183819795872619113408246521794002437884006646787423182812163011830657609460955046277112993921174315756284),(12, 116198904531845311199731347901232572110544077880384192338393865158385380700294759835817717293250495765356734734674178482444789639570722249307024404729064444)],3142⟩⟩,
  ⟨9,12,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(9, 6714470445616392192),(9, 192979877489231266),(9, 3826777649692464572416),(10, 614537613044330346785226),(10, 1177018305071191360942892),(8, 13874007155190818824)],#[(1, 0),(9, 6714470445616392192),(10, 506848883457791144701547571609220640692642),(11, 1429986586157797308262577399696159491282227678578428571058547687989752226),(11, 487396164405305635121160373992359065968324004916606723417965946015008520020389617925684290061164),(12, 5227354658848573126263217399036605403517723038715954303440626832450544425053463945983559597175823400611360595384991727086427227800),(12, 111170055835772743985570501584723450782271539651952373802576893240563510322635373372431796717432213183636077073997936774435495026476650384901507521615840928)],2796⟩,⟨#[(9, 6931065440198393856),(9, 2772209910717622540440),(8, 8556839501396239588),(9, 3785669551772414495204),(11, 208335645933698571594368390),(8, 9993116428133233362)],#[(1, 0),(9, 6931065440198393856),(10, 419070895093452569481756292848960886331170968),(10, 689111045300800303942948951312274565505985626442563819368230941052),(11, 432095212749613799435708711516647227608973440938992202486973519045509526581630182799733846115168),(12, 5974866222460441712880799090599294042535255211311884978487819892106318665991218398430658029190070665021064935247008004308331817190),(12, 122800132176505233844164422370773056118263920813491567453851005401117774308511284028624356926008267088985283904152968163560676048799685419918162395651082680)],2936⟩⟩,
  ⟨10,8,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(9, 2409930221772295241989),(9, 2520834264928439821864),(6, 94145772633109),(9, 2225688154152055216417)],#[(1, 0),(9, 2409930221772295241989),(10, 744858312337382294425607225082225673249349933),(10, 914155753462510013408048318166189791424065232811687632776584377666),(10, 1547885560544133567384901035066449071669197592228857303204857874260744447214866885425763)],844⟩,⟨#[(8, 10561504705568084621),(9, 2702549337790149076142),(6, 140737941341915),(9, 2224085787478392343355)],#[(1, 0),(8, 10561504705568084621),(9, 37419082677388683204210962384207419441467),(9, 370287663578647752423689068598833616243732941614021379012438),(10, 1384532420782588406272234600327108242994130311335907718515104457295678222978260538120849)],781⟩⟩,
  ⟨11,20,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(11, 140560260784306677055488),(8, 11718929878874104482),(7, 434402326262016),(1, 0),(7, 36310289309769792)],#[(1, 0),(11, 140560260784306677055488),(12, 60800159145308755166354928560948048547719152094224546),(12, 1176046143256384967797395625081268059716411517071681855761074565035467821097122),(12, 22748040762253580713916932101791035425046573189926171320056772386118412757761536620442173280027240636578),(12, 613345274966225823107133678725203352776479742306074395166762574165120894206325534975891207310530569620484664089799819631295537378)],2242⟩,⟨#[(11, 140561341648217371803648),(7, 46390616782805586),(8, 36169957066702848),(7, 45038766696693840),(7, 36310289309769792)],#[(1, 0),(11, 140561341648217371803648),(12, 30861296989112281176292933020757850800066781926662226),(12, 596944327734557625845231149728443421097883771273020601754964893533100354314322),(12, 22748041012686813491159623481495818225431618219896421666187907873556298152897589062157040880875972141218),(12, 613345279810309042210643061426806305018393501064684575213158513756334897753501957779461891558542022179424542932700595991756480738)],2302⟩⟩,
  ⟨12,8,3,(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-72)⟩,⟨#[],#[(1, 0)],(-200)⟩⟩,
  ⟨13,24,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(12, 9447150079328568760664064),(9, 2365542743500663161088),(8, 13889312357055774912),(5, 552440185360)],#[(1, 0),(12, 9447150079328568760664064),(12, 95987095499143051042557908377762853286974156452987136),(12, 3246504837905079991182259131086457835330320944775248883790394034767942729138624),(12, 65036828041146912832159411648074842818949644068480851742427706628854563424930709805459986979903124406736)],2560⟩,⟨#[(12, 9447150079328568760664064),(8, 10561504705651970706),(8, 13889312357055774912),(7, 63124637791027312)],#[(1, 0),(12, 9447150079328568760664064),(12, 54821159114467159853444801421344291578045877224611986),(12, 2450239823760312210198679414885077741277065079528743808490973872212916177084754),(12, 63076572813804971369244180113628614664422665445260098645216092236216167804342261251553988216561136640450)],2546⟩⟩,
  ⟨14,12,(-28),(-16),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 9679670703613930945446960),(10, 55448582908149695472),(10, 55448582907948368880)],#[(1, 0),(11, 9679670703613930945446960),(12, 23955476907265790709679334665980726048572518606768160),(12, 463366312870009889369396980660132015564119590586224007637991917452013606931472)],1072⟩,⟨#[(10, 883765510215011076718592),(10, 883818760882558221729792),(10, 883818544604222991679488)],#[(1, 0),(10, 883765510215011076718592),(11, 34178062476940926492853458713190589820895513116672),(12, 16243611867193157335716767168553793150792367799884795620427692986636331756224512)],796⟩⟩,
  ⟨15,16,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(8, 18156162201333358),(8, 9241456804112674542)],#[(1, 0),(8, 18156162201333358),(9, 10921020522552482884714507434225776671068)],238⟩,⟨#[(8, 18101186616770560),(8, 17198754395722919662)],#[(1, 0),(8, 18101186616770560),(9, 20297082038790775109367667606015494479086)],238⟩⟩,
  ⟨16,16,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 74037241048569052156),(10, 74037241048569052156),(10, 74037241048569052156)],#[(1, 0),(10, 74037241048569052156),(11, 714833290259682237037943696532029642353858552),(12, 113174004007988605984307571667422676287564860023892529279036200878307896308)],1020⟩,⟨#[(10, 1091605372203812291411968),(10, 1091805980545613882785792),(10, 1091805980545613882785792)],#[(1, 0),(10, 1091605372203812291411968),(11, 42220248243790033515414131913071525660946210095104),(12, 20065683928184613296021959949513156959454515519240991920506502738259015308148736)],924⟩⟩,
  ⟨17,32,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(12, 9447150079328568760664064),(9, 8375035100307628032),(8, 54255129628557312)],#[(1, 0),(12, 9447150079328568760664064),(12, 182742667643901447952101187496535929779155942309888),(12, 3534757278274395052444993092861148638298419982087702658689098357963967234048)],2720⟩,⟨#[(12, 9447150079328568760664064),(9, 8375035100307628032),(8, 54255129628557312)],#[(1, 0),(12, 9447150079328568760664064),(12, 182742667643901447952101187496535929779155942309888),(12, 3534757278274395052444993092861148638298419982087702658689098357963967234048)],2720⟩⟩,
  ⟨18,12,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(10, 680352923012946739691640),(10, 680352923012946764882040)],#[(1, 0),(10, 680352923012946739691640),(11, 26316667054130045613196368520118005427389260595440)],108⟩,⟨#[(10, 221622498758528541672),(10, 110896892663802045416)],#[(1, 0),(10, 221622498758528541672),(11, 2142440581603525545507740361493845956428662736)],412⟩⟩,
  ⟨19,36,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(11, 126385014849795135995904),(8, 49733868826177536),(1, 0)],#[(1, 0),(11, 126385014849795135995904),(11, 19099722161299034566089411049520549013975564288),(11, 2886268408532516491979429582449971178913316701888861181004598375448576)],1852⟩,⟨#[(11, 126385014849795135995904),(9, 5775878640436936704),(1, 0)],#[(1, 0),(11, 126385014849795135995904),(11, 19100506554877097196703084997598531760447389696),(11, 2886386942738673969145112046121579960875242805601515243121027262545920)],1996⟩⟩,
  ⟨20,16,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(10, 575214560124634025820928),(10, 575390985262336544473856)],#[(1, 0),(10, 575214560124634025820928),(11, 22251943367337429994934293257294665931294536631808)],471⟩,⟨#[(10, 551631578895398641992448),(10, 551727271380281010291456)],#[(1, 0),(10, 551631578895398641992448),(11, 21337779960843110917106193980555274773019763148288)],451⟩⟩,
  ⟨21,24,(-21),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 82526897792391460060005504),(11, 82545940020422299048084608)],#[(1, 0),(11, 82526897792391460060005504),(12, 408661085161887803276179807675229870232127420112832768)],522⟩,⟨#[(10, 684969112631212157274658),(10, 680242134462319951182366)],#[(1, 0),(10, 684969112631212157274658),(11, 26406984571299338985045350424189377254664783529024)],522⟩⟩,
  ⟨22,20,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(8, 2161816471952453150),(8, 9381648934701670530)],#[(1, 0),(8, 2161816471952453150),(9, 13632962964834232754809764294793360957600)],160⟩,⟨#[(8, 22573534248325120),(8, 9381648934701642370)],#[(1, 0),(8, 22573534248325120),(9, 11094127738276463802662270052970848691330)],130⟩⟩,
  ⟨23,44,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(12, 10580887078211542508636528),(10, 567440835341178819461120)],#[(1, 0),(12, 10580887078211542508636528),(12, 179837841073255427405474414624875497382397496715643248)],2896⟩,⟨#[(12, 10580887078211542508634112),(10, 756857396821393817600)],#[(1, 0),(12, 10580887078211542508634112),(12, 204674828914149729059511835717151436486827855052800)],2896⟩⟩,
  ⟨24,16,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-64)⟩⟩,
  ⟨25,40,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(9, 2893578183897071616),(9, 2954361362165000126784)],#[(1, 0),(9, 2893578183897071616),(10, 446669097527860734576271296910840893517824320)],320⟩,⟨#[(9, 2893578183897071616),(9, 2954361362165000126784)],#[(1, 0),(9, 2893578183897071616),(10, 446669097527860734576271296910840893517824320)],320⟩⟩,
  ⟨26,24,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(8, 106380977528832),(8, 13862185206168993984)],#[(1, 0),(8, 106380977528832),(9, 16365548789312319776084351395981884014784)],192⟩,⟨#[(8, 27127978741751808),(8, 13857681606541598912)],#[(1, 0),(8, 27127978741751808),(9, 16381499525261738766559193703005527621824)],192⟩⟩,
  ⟨27,36,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(10, 166345748413151533518),(10, 475199818683545624986464)],#[(1, 0),(10, 166345748413151533518),(11, 9186149022625695485536206220464415612200060040494)],864⟩,⟨#[(10, 42709365335222277783552),(10, 737242898067378936250956)],#[(1, 0),(10, 42709365335222277783552),(11, 15080706548611661706057588394388449348560505725516)],624⟩⟩,
  ⟨28,24,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(10, 1134395166932994625634304),(10, 1165200875657962838917146)],#[(1, 0),(10, 1134395166932994625634304),(11, 44460493527004840283426729777163692620520309850138)],986⟩,⟨#[(10, 30113770647648578506),(10, 110680570202036290506)],#[(1, 0),(10, 30113770647648578506),(11, 1071101091811788130494062724450094495467034516)],970⟩⟩,
  ⟨29,56,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 359158576176251923562496),(10, 737150538087891181388096)],#[(1, 0),(10, 359158576176251923562496),(11, 21201234922880228596121335897943981797112852578624)],624⟩,⟨#[(11, 119306082162145328529408),(10, 378250739432993673593456)],#[(1, 0),(11, 119306082162145328529408),(12, 119903104010595841083583641173667173038564519170540144)],2016⟩⟩,
  ⟨31,60,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 151392861645264191209472),(10, 737132163401411576857072)],#[(1, 0),(10, 151392861645264191209472),(11, 17182283651957261932248383760519256863800330486256)],624⟩,⟨#[(11, 105129179219784891138048),(10, 586016435949582930018928)],#[(1, 0),(11, 105129179219784891138048),(12, 185751058139493759486204419469496876041871918618378864)],1808⟩⟩,
  ⟨32,32,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(10, 1148508927878470687653888),(10, 1148508927794907803942912)],#[(1, 0),(10, 1148508927878470687653888),(11, 44413370505061658762928527242919098385159275413504)],972⟩,⟨#[(11, 9454900305569169462388),(11, 9454900303919902020724)],#[(1, 0),(11, 9454900305569169462388),(12, 11698304142016150936754696832549238097899828865256)],1140⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,4,(-18),(-14),#[5,17,53],{59,29,47,35,23,11,41},(2, 340282285791300048856692911608403325951),⟨#[(8, 40744373863878656),(9, 2716797460373755749756),(8, 5350293949774860448)],#[(1, 0),(8, 40744373863878656),(10, 410373014379125803265861911417554025790845308),(10, 606369309041483707479648630626873498016743199725439385433482637852)],646⟩,⟨#[(8, 20964159675582976),(10, 918874343159008086507520),(10, 945230153882582843987990)],#[(1, 0),(8, 20964159675582976),(10, 1085534615163570458071158798204482568868407296),(11, 5448262881505448611254187223804558495643829794684329883668666182587842582)],858⟩⟩)
private noncomputable def test := oneRow pins free more 2 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,6)) (m53 : ([1] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137615 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 2 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 2 * parityCharge 8 (bank j).d)) -
        2 * (∑ d ∈ range (64+1), parityCharge 8 d) < 2 * (4*((137615:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 2 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D775c90fc6302

namespace TileEight.Pack.D2fbd05026cbb
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset

private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[365361,375601,378801,392497,380721,416689,327857,423217,398507,427825,317873,389760,312113,419968,460453,436724,312113,440582,327857,512171,456326,426929,299569,610944,406833,427825,271470,499243,350513,871808,354865,489205,415793,389425,426673,846720,365361,403633,413617,541794,365361,644096,365361,480177,522094,383793,365361,909440,327857,488753,413105,482609,365361,601472,424369,525271,423217,407345,365361,1110144,365361,408881,523247,486643]
private noncomputable def cols : Array ℤ := #[0,0,(-117809),(-167217),(-167217),(-117809),0,0,(-3511),(-167217),(-249137),(-286001),(-286001),(-249137),(-167217),512,(-117809),(-249137),(-316209),(-344881),(-344881),(-316209),(-249137),(-114286),(-167217),(-286001),(-344881),(-361265),(-361265),(-344881),(-286001),(-167217),(-167217),(-286001),(-344881),(-361265),(-361265),(-344881),(-286001),(-167217),(-117809),(-248625),(-316209),(-344881),(-344881),(-316209),(-249137),0,(-4023),(-164913),(-249137),(-286001),(-286001),(-249137),(-164779),0,0,0,(-117041),(-167217),(-167217),(-117041),0,0]

private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0

private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-18),(-12),#[5,17],{59,29,47,35,23,11,41,53},(2, 226854911280625642308916404937332269738),⟨#[(12, 10883875088371295857934336),(14, 1495290099994264395382285481812078)],#[(1, 0),(12, 10883875088371295857934336),(14, 473888903450390373548443136658917018825823177291532974360862830)],8302⟩,⟨#[(13, 1315386864594251741086613504),(14, 4095370465301078072545937805189242)],#[(1, 0),(13, 1315386864594251741086613504),(15, 21264077359459134717568493302648626156792163538912135011051916566650)],12666⟩⟩,
  ⟨7,192,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(15, 34861455393464829806717404446720),(14, 4396797548875800600746258892341248),(14, 2692968561512986612414228701396992),(14, 2986767108393794408660775501831888),(12, 59435628996398530979954691072),(15, 34861455393464829806717404446720),(15, 1127979785484801584981852043378386590),(13, 14911393209494928479003253720454)],#[(1, 0),(15, 34861455393464829806717404446720),(16, 374032631750494739701315389501050721642885150764700623186047403284234240),(16, 3131551050729195571745583807279233080405983509984785655530916738577002074382349402173143920164654947500032),(16, 23109775340956080659562845065891240845545657067288663460653270255088479157892229005057591362276248206063617279771571556267059259381250006736),(16, 131586603380531710676096132143862356869105940921101990347237134168068506406359243818904804832988189661680115658639194026330204490025863837204241423125576182088987987810462416),(17, 3004865375581129984835487872642505011209507384814135861157836696674344563357314672421507287057546808836623342520655384768214892120766122413673941650708499807350442802377345245059690014584954309066721569387361520310037200),(17, 3589754466283332242449032492705411470123332406552682588843984146142680321127931093764771935041352063969773646931348069988412319442814653349560505478372601637542772797059511237384902757365796619906267888658023704643258853825458329710639558591289080780984686),(17, 2615046101354723423574503998526245173639724971019978236603784022968250970090334259743446311358221611778620746164842540352352298908400479118324295791974561013165349262053452201411705531244856274567241652091353915647391686512507402969730206825864679177242918583074971491658435242342611103028980)],124822⟩,⟨#[(15, 34861455393464829806717404446720),(14, 81164300736278559691811260998144),(13, 16783563975786200178531816709498),(14, 3368987096759747406855258045950342),(12, 59435628996398530979954691072),(15, 34861455393464829806717404446720),(15, 1168545842899280781630322091185369222),(14, 3855854062687161677649691579267974)],#[(1, 0),(15, 34861455393464829806717404446720),(16, 6913436199180393697867773154013955454286633590541512486739126442271232),(16, 984722957404802946155836049251552287058617619899940454094887393129284442096806628089801438060293696143226),(16, 12839387453236724315574161246815838728203221159676316705688755598325717874902826240857016392485484551629991502705278307195553222810776135936),(16, 78259700615192352747344045205277832149079847742927856997925841066468370065136072601278164147420845343041383599337681296687419772036949573477716543937068920030335254424220928),(17, 1787103483582225229227562164944929260090541890212926523641365386664124394229342516576350301648305118167916847067100609169505600890521221324520793047285081518001776325121961594207752062467877900047024582182623018385175808),(17, 2837691111596134396255090164517075163003217617630392549114405490047279955091869338339133262660096560767892463346923008466071225768469247820467659648370121633036136769605030112085714264424339932858229320454921434387822731058011742461422609715369840221152646),(17, 2349103589235155596186833341751198312061942252604126678426344627349500414015971537816287413553762999858262726260447920864475662139893571620986285609762999293108915253367336106199302946275321190458174378316715212801420133969927785106274414717489882645587780641224922015998825576754668895805708)],130124⟩⟩,
  ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{47,23},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(15, 698263542327516241685917116138389504),(12, 41984152273888829598641662074),(15, 922269309624777325043202859114941001),(11, 154818081221142524544942592),(13, 12135769611193909193479658189605)],#[(1, 0),(1, 0),(15, 28324934353566940079079765049767687172174209840942191151148679692288),(15, 1293846882487536855071023000830739918962385420667230343187985218788540879039322223299983859558058106),(16, 30613460514218830654075336085086281104022145682969767143611213315738660084185694712660215177733926757223334180516151054057342986371291108035),(16, 162818771348938365887513538747686260356994532126718260434462628610052217678278748965618221936127984236533497225317590346811575346151855660340538913555031184941497896327402691),(16, 941442568849215339103370325073829009691844407251946053292267749290288209577653870012828908672906853961839416872743073363658376516050809000096894807769212627296597576497857269061382356178607919379747935905768)],48043⟩,⟨#[(1, 0),(14, 63452487847099991288462376619),(13, 15213664339480495438564930451456),(15, 1085465923976344781374722333688751750),(14, 3855794639622420098013771077791622),(13, 14790237158156551865237403342677)],#[(1, 0),(1, 0),(14, 20108896076337683885408642375337475413610630129353002516139),(15, 410128708730239439520251799491808449077872450231841518262061309816503067676398200442903411704583851),(16, 23914848996437018789145420459865860358563080680582335949301988985775148061241531055945482242775176710900826609987407823967596666555049557297),(16, 170087722780054807949438278664877381217241448855289472965561207877646505902448742747278234441179025117688540253253080416609048462334678188668981078531522268026124644759628983),(17, 4398854579161029095685104248425784826739566078175479208452500539688259701522564705665802132299665241742553279959231687698230503739106232377362860710141395074379683543884696937393448413684877266985201984979731569966646284)],67084⟩⟩,
  ⟨9,192,(-35),(-47),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(13, 1761305995661166800675561472),(13, 6972490939412849944330512130048),(17, 74522408523274080674283244390508921225216),(13, 17447276526622997657388489093754),(13, 10323204133254578552207203893248)],#[(1, 0),(13, 1761305995661166800675561472),(14, 282874080340737685934841296146757016214804750851820513678901248),(17, 33744130327575848304627706159189047882124429015297623534747555876970615255531348723484255932520905906329521356800),(18, 6389160261015867858041519134981709518137959749925980029056479613048273075992864598803051545218814796410206055242765108263255709188057833660409227030669038202),(18, 562104729507078764888618977913857071070588433854119535364829251701221206039389056193077115434964120651529172920840669030717303309248253820976293169002224361598733760380666032747808008142446662266)],132489⟩,⟨#[(13, 1857125062101630049914454016),(16, 268824647682223598210298495368108703744),(17, 44407218837143900341688169056931639197696),(14, 1916157395798160636584069022360283),(11, 256126751123727995677304636)],#[(1, 0),(13, 1857125062101630049914454016),(16, 1395821144831818213825947966340802581973148517504982376025552979924877312),(17, 34814193915888119270503804091137568008934679031980768150583515307635096268090794712073323109507585033274575814656),(18, 6527690743332360290041077011609927800482377718588039276006891190879999694312656320302857763185865157793678882189066047084879713439475720432414354629388935899),(18, 562862174215402556865879336057053803511988949818554397204593300985570211096482386514373760166427928024050017546652818311686467944767707391063748717507058315325827485513259781127542712863546419735)],141144⟩⟩,
  ⟨10,128,(-28),(-28),#[9,19,39,49],{59,29},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 11410093342114105114359800795648),(12, 66964822092318263997580732038),(10, 590295810358705651712),(13, 11409629312918010257028056880384)],#[(1, 0),(13, 11410093342114105114359800795648),(13, 49474612292177543194801332867211347202931634141455709165702),(14, 256874178082286864561934384523229623426913210414274848838490056505497038482021677877688375430),(14, 127890011459322246906391966900245112824683159731823117999781668520684899054145170141965765919337832407277954688389440712070)],13446⟩,⟨#[(13, 8874792141653034062141187952128),(13, 13310950470756596748980804653324),(10, 604463486268066890777088),(13, 11409242428321534678422710653440)],#[(1, 0),(13, 8874792141653034062141187952128),(14, 899943371328637191476200696917321421603589183376396443250269964),(14, 301500721226901634212620760155931710288740457532336275485086021092749510127511272321968185612),(14, 142032727481305892122529684801446724765466403299031855158120428602157550038806282584978191568684770892179345384709269173004)],14080⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38664542597973511626823978450944),(12, 39623752664265687354329532416),(11, 154855897046493633421771776),(1, 0),(11, 154818062792421643290412032)],#[(1, 0),(15, 38664542597973511626823978450944),(16, 55227661584360481255905618297589547156286364854408523753625963965974528),(16, 430104264532179321862867160801098401715189962176133677171821218687331046579314604507836531261250123860992),(16, 2233229021572867176621734595797720039889383699708568925508659064996676985458281982641069083417771663915433733755947434149960188105511144448),(16, 15460184525181547710790101174382753371720771229275869025096156168002269431089044929808668081367851649661081663412748977224475573446075910283031390888590070461432036371468288)],36032⟩,⟨#[(15, 38664561940786625461440529563648),(10, 906989513461400797971200),(11, 154855897046493633421771776),(11, 270799448188821791188190976),(11, 154818062792421643290412032)],#[(1, 0),(15, 38664561940786625461440529563648),(16, 20718403284128382798507370075314234886268168578660981207122123499242240),(16, 250921951069517526226094430091722756257217306210131389221821772354211893538979809104530488554196400342784),(16, 2605376127013045964158595161757523259738105122066208511172149354048669949380280355198875029952743794965825520668733677247841348174145916416),(16, 17392482771671417290143051240400095348709526878167437028003056687819962129268845872204192003703692102474455690902456538400575999719739056875305306717598318070535883216392704)],37056⟩⟩,
  ⟨12,128,3,(-5),#[],{59,47,35,23,11},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2596189900891536639073927531855872),(12, 64388598079431741950782344448),(11, 113392135821099059380224),(10, 907580673681138909184768)],#[(1, 0),(16, 2596189900891536639073927531855872),(16, 89737551777626092790559988577253565972896967187973880743283144913849600),(16, 465944008187575162202748785884501335221837745673211795661391915713518619297241162229619499264118748089600),(16, 2977540267995769824466337948092662401244738746084967811459242349402362609905930678516457689405322339981839995304977894127670943561937850368)],39936⟩,⟨#[(16, 2596189900891536639073927531855872),(11, 154818062792421643290412032),(11, 113392135821099059380224),(11, 270799448184315992537564928)],#[(1, 0),(16, 2596189900891536639073927531855872),(16, 27620886831423338607910756232526561159186386606583385900646680615715840),(16, 143415843924746154023831789300934794497321945868910600325073631685291241162939247357058409991776971523072),(16, 2047172504611940980807654482854274068153225700019121808709293324184035887180310059488843001445318867612642318514484675184713466259945032448)],38656⟩⟩,
  ⟨14,192,(-28),(-16),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 14856849754417591693103610161),(14, 14856849754423437947020785969),(14, 14857094136883081077443279360)],#[(1, 0),(14, 14856849754417591693103610161),(15, 38568867154966819579714595102750235243876472880656318631309922),(16, 1640488107693192848829403839401740646416345292993579812286063547351230823358107462996001524521479266)],14848⟩,⟨#[(14, 2920800687703914994477979022656256),(14, 2920800687703914994477979022656256),(14, 2920800687703914994477979022656256)],#[(1, 0),(14, 2920800687703914994477979022656256),(15, 30330749920858518429029836263520613528127706902705970376111044953600),(15, 1845544427203269768948970083863797385547550414831348840629506512538820441882973497174567741170911488)],9984⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{59,29},(2, 226854911280316157299095059885250489002),⟨#[(13, 272683848837378845584754956),(13, 5070911923701670814081447153932)],#[(1, 0),(13, 272683848837378845584754956),(14, 205706154599529327619441991204584573799842199757859748443462168)],4364⟩,⟨#[(13, 309614120508553258209428102),(13, 9600004117110302009167318094251)],#[(1, 0),(13, 309614120508553258209428102),(14, 389411220651970785304177161483935801600929320939115336814056497)],4523⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 1373033463382007689232328345149),(15, 1373033463746342005069238421053),(15, 1373033463382007691012592289341)],#[(1, 0),(15, 1373033463382007689232328345149),(16, 456242383616716617682372181364680880174731833342601538744478239866),(16, 2368945895183519402333397838812979689854692617094128886178192388558898344567076732810738132445549239)],18066⟩,⟨#[(14, 5084493747203046926595725304266752),(14, 5084493747203046926595725304266752),(14, 5084493766547040704112501863743488)],#[(1, 0),(14, 5084493747203046926595725304266752),(15, 52799150508654230753270143443164012772109065198921260048863186649088),(16, 6737389870021674862048212139099993107578333637756415988997458400716836879086543024895213245421267747602432)],16043⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2596189900891536639073927531855872),(14, 158465997025417433575367639040),(10, 605053782641925843058688)],#[(1, 0),(16, 2596189900891536639073927531855872),(16, 13480230447732771601238682008111648858192158826520111606968478597120),(16, 71742918749945867998206036876163152191884756229465442156023488917351833082302604461941847230661596807168)],42496⟩,⟨#[(16, 2596189900891536639073927531855872),(14, 158465997025417433575367639040),(12, 14510651754388126330519552)],#[(1, 0),(16, 2596189900891536639073927531855872),(16, 13480230447732771601238682008111648858192158826520111606968478597120),(16, 69993358206852314694656604198772256286074368086988961043118712264531297714508251600794121732444127232)],45056⟩⟩,
  ⟨18,192,(-7),(-19),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(16, 365096371576160733275637581675520)],#[(1, 0),(16, 365096371576160733275637581675520)],(-4800)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34861455393464829806717404446720),(13, 1547613959909756287334744064),(1, 0)],#[(1, 0),(15, 34861455393464829806717404446720),(16, 11584560988674683570024522823087304084508558248884573617915324006400),(16, 60150479629000676365922335794790532045485966902878425993532661120764564630229331818874807441854300160)],32704⟩,⟨#[(15, 34861455393464829806717404446720),(12, 16929094554329986665283584),(1, 0)],#[(1, 0),(15, 34861455393464829806717404446720),(15, 1414154127971011052400121856763491696845158985045225764361863168),(15, 57364906532405775789841983933181344647410784879194840426920953850243349857769769457654278651904)],31168⟩⟩,
  ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 3083035200896362657133981524307968),(14, 3083045104416676940176180717301760)],#[(1, 0),(14, 3083035200896362657133981524307968),(15, 32015733726558459678078929478697876141834052583234145698129951875072)],9472⟩,⟨#[(14, 2457103006472731541018386737672192),(14, 2457134129059031700031860373467136)],#[(1, 0),(14, 2457103006472731541018386737672192),(15, 25515869498724210961055379983406901023124852557466322605482346307584)],7497⟩⟩,
  ⟨21,384,(-21),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 342696346382063699014022769395386368),(15, 342701100158857213886531682611251200)],#[(1, 0),(15, 342696346382063699014022769395386368),(16, 455521893634865350235103018077500300687655101200702507425045899521331200)],8064⟩,⟨#[(14, 2920726404047726252814253814718720),(14, 3071289625199160059278698924222208)],#[(1, 0),(14, 2920726404047726252814253814718720),(15, 31112248878985007825625514919071602744378207406645065731805533980672)],9600⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 19807042105170512559911994368),(12, 39617709510330538602547644416)],#[(1, 0),(12, 19807042105170512559911994368),(13, 18832838005750345622607834845439466397459230462733054905344)],3072⟩,⟨#[(12, 6045515118390186613932032),(12, 39617709510330538602538207232)],#[(1, 0),(12, 6045515118390186613932032),(13, 12556694033297234269211241464209927483527823967562745513984)],2048⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2900432234759846647327629676419584),(14, 2677495955103107722941612909658112)],#[(1, 0),(16, 2900432234759846647327629676419584),(16, 227776164707924540348088747593304195744026705867795371737599254418463232)],47872⟩,⟨#[(16, 2839585005948891636055787872190464),(14, 217887421087226980575739904000)],#[(1, 0),(16, 2839585005948891636055787872190464),(16, 14744016515053171243708262539857400553141755171586667879121823989760)],47872⟩⟩,
  ⟨24,256,0,2,#[],{47,23},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901435355549190571687936),(13, 12677279714813765751091436196864)],#[(1, 0),(13, 773901435355549190571687936),(14, 514267256257329916799032337401028565660807998947070905732305920)],5120⟩,⟨#[(13, 773901435355549190571687936),(13, 12677279714813765751091436196864)],#[(1, 0),(13, 773901435355549190571687936),(14, 514267256257329916799032337401028565660807998947070905732305920)],5120⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 29710562714817685505722811904),(12, 44569469962619964885795080448)],#[(1, 0),(12, 29710562714817685505722811904),(13, 23540855916012436201689249630503626091912676778606256459520)],3840⟩,⟨#[(12, 7254441010080002013659136),(12, 44569469962619964885782497536)],#[(1, 0),(12, 7254441010080002013659136),(13, 14126352614418856817433417368591727052210737970874318588160)],2304⟩⟩,
  ⟨27,576,(-14),(-12),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 1531270651233357488543521200414161716224)],#[(1, 0),(17, 1531270651233357488543521200414161716224)],0⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(15, 685402200607870791850235654641287168),(15, 685402200491806829509420558344781824)],#[(1, 0),(15, 685402200607870791850235654641287168),(16, 911043787317940018770265195022734949249339679664656407795699199328124928)],16896⟩,⟨#[(14, 29717815051209672328397844663),(14, 29710561053550663779190960311)],#[(1, 0),(14, 29717815051209672328397844663),(15, 77142442136226409695545891350441212217881431614955409747960174)],12471⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1784921377622192033678731822235648),(14, 2758506743717621647308626293951488)],#[(1, 0),(14, 1784921377622192033678731822235648),(15, 23590570421505750943401781055741061285885611574573068759096407100416)],8704⟩,⟨#[(15, 32959979497254682477772805242880),(14, 973654700409663379423624259707392)],#[(1, 0),(15, 32959979497254682477772805242880),(16, 82833172586583970335163365645153762508203076987313116395218020690043392)],31744⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 892500308030749079120845350109184),(14, 3407578514564500911137539592560384)],#[(1, 0),(14, 892500308030749079120845350109184),(15, 22326938625730269219655362910649228761628351130027984643213903273728)],10752⟩,⟨#[(15, 29156998680874538959464730460160),(13, 19650673440690645391490492145408)],#[(1, 0),(15, 29156998680874538959464730460160),(16, 213967090384143838097602508203876126100402497267477976947378442995769088)],30464⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 698261745944320649228337816450433024),(15, 698261747182303163294904497644863488)],#[(1, 0),(15, 698261745944320649228337816450433024),(16, 928136689700786937177662523951586922341698290592214250187887475388252160)],17213⟩,⟨#[(15, 2535506159778040842041563860578),(15, 2535506159777932755650506968674)],#[(1, 0),(15, 2535506159778040842041563860578),(16, 842532387341161569898792495357993173245287049595986442856124619972)],20066⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-18),(-12),#[5,17],{59,29,47,35,23,11,41,53},(2, 226854911280625642308916404937332269738),⟨#[(12, 10883875088371295857934336),(14, 1495290099994264395382285481812078)],#[(1, 0),(12, 10883875088371295857934336),(14, 473888903450390373548443136658917018825823177291532974360862830)],8302⟩,⟨#[(13, 1315386864594251741086613504),(14, 4095370465301078072545937805189242)],#[(1, 0),(13, 1315386864594251741086613504),(15, 21264077359459134717568493302648626156792163538912135011051916566650)],12666⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,6)) (h53 : q 53 = (0,1))  :
    siteScore q ≤ 137614 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 32 := by decide +kernel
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
  have item25 : (bank 25).verify = true := by decide +kernel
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
    · exact item25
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 8 (bank j).d)) -
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41,53} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D2fbd05026cbb

namespace TileEight.Eight

theorem edge (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=1 ∨ q 41=6 ∨ q 41=55) :
    objective q ≤ 550468 := by
  apply cap
  rcases f with f|f <;> rcases g with g|g|g
  · exact (Pack.D5497f439f91c.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Pack.Dbb9b8ec098db.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Pack.Dbb490cb4a26f.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Pack.Dea5d32c96f66.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · by_cases h : q 53 = 1
    · exact (Pack.D2fbd05026cbb.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
        (placed f) (placed g) (placed h)).trans (by decide)
    have k : ([1] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ h
    rw [← indexed] at k
    exact (Pack.D775c90fc6302.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
      (placed f) (placed g) k).trans (by decide)
  · exact (Pack.D4ea45db4c7bd.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  exact TileEight.Eight.edge
