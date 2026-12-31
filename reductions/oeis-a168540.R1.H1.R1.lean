import OMAReductions.R_oeis_a168540_R1

-- Reduction of oeis-a168540.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A168540

/-!
# Complete periods for the cubic Rosser sum

We unfold the exact recursion in @MonMothma1ABY's reduction (#420491).
Replace the count attached to each set of primes by its full period
mean times X. The cost of doing this is bounded by the same recursion
with all signs positive and a root count in place of the mean.
Neither of the resulting two estimates mentions the long interval.
The argument works for the precise natural division used in the level.
-/

namespace OMA.R_oeis_a168540_R1_H1_R1
open Finset
open scoped Classical

lemma period_error (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (d : ℕ) (hd : 0 < d)
    (per : ∀ n, g (n+d) = g n) (X : ℕ) :
    let R := ∑ i ∈ range d, g i
    |(∑ i ∈ Ico X (2*X), g i) - (X:ℝ) * R / d| ≤ R := by
  intro R
  have shift (a : ℕ) : ∑ i ∈ range d, g (a+i) = R := by
    induction a with
    | zero => simp [R]
    | succ a ih =>
      have h := sum_range_succ' (fun i => g (a+i)) d
      rw [sum_range_succ, add_zero, per] at h
      rw [← ih, add_right_cancel h]
      apply sum_congr rfl
      intro i _
      congr 1
      omega
  have block (j : ℕ) : ∑ i ∈ range (d*j), g (X+i) = (j:ℝ)*R := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [← Nat.add_assoc, shift, Nat.cast_succ, add_mul, one_mul]
  have rp : 0 ≤ R := sum_nonneg (fun i _ => hg i)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let j := X/d
  have l : d*j ≤ X := Nat.mul_div_le _ _
  have u : X ≤ d*(j+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod X d
    have := Nat.mod_lt X hd
    unfold j
    omega
  have mono {a b : ℕ} (h : a ≤ b) :
      (∑ i ∈ range a, g (X+i)) ≤ ∑ i ∈ range b, g (X+i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hg _)
  have low := mono l
  have high := mono u
  rw [block] at low
  rw [block, Nat.cast_succ] at high
  have ml : (j:ℝ)*R ≤ (X:ℝ)*R/d := by
    apply (le_div_iff₀ dp).mpr
    calc
      _ = ((d:ℝ)*j)*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast l) rp
  have mu : (X:ℝ)*R/d ≤ ((j:ℝ)+1)*R := by
    apply (div_le_iff₀ dp).mpr
    calc
      _ ≤ ((d:ℝ)*(j+1))*R := mul_le_mul_of_nonneg_right (by exact_mod_cast u) rp
      _ = _ := by ring
  rw [sum_Ico_eq_sum_range, show 2*X-X=X by omega, abs_le]
  constructor <;> linarith

lemma cubic (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p) (X : ℕ) :
    let g := fun n : ℕ => if ∀ p ∈ P, p ∣ 100*n^3+27 then (1:ℝ) else 0
    let d := ∏ p ∈ P, p
    let R := ∑ i ∈ range d, g i
    |(∑ i ∈ Ico X (2*X), g i) - (X:ℝ) * R / d| ≤ R := by
  intro g d R
  refine period_error g (fun n => by unfold g; split <;> norm_num) d (prod_pos hp) ?_ X
  intro n
  have e : n ≡ n+d [MOD d] := (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have eq := ((e.pow 3).mul_left 100).add_right 27
  have iff : (∀ p ∈ P, p ∣ 100*(n+d)^3+27) ↔ (∀ p ∈ P, p ∣ 100*n^3+27) :=
    forall_congr' fun p => forall_congr' fun h =>
      (eq.dvd_iff (dvd_prod_of_mem (fun p => p) h)).symm
  by_cases h : ∀ p ∈ P, p ∣ 100*n^3+27
  · exact (if_pos (iff.mpr h)).trans (if_pos h).symm
  · exact (if_neg (mt iff.mp h)).trans (if_neg h).symm

lemma singleton_sum (m : ℕ) (s P : Finset ℕ) :
    let F := fun P : Finset ℕ => if ∀ p ∈ P, p ∣ m then (1:ℝ) else 0
    F P + -1 * (∑ p ∈ s, F (insert p P)) =
      if ∀ p ∈ P, p ∣ m then 1 - ((s.filter (· ∣ m)).card : ℝ) else 0 := by
  intro F
  by_cases h : ∀ p ∈ P, p ∣ m
  · have eq : ∑ p ∈ s, F (insert p P) = ((s.filter (· ∣ m)).card : ℝ) := by
      simpa only [F,forall_mem_insert,eq_true h,and_true,sum_const,nsmul_eq_mul,mul_one] using (sum_filter (s := s) (fun p => p ∣ m) (fun _ => (1:ℝ))).symm
    rw [eq]
    simp [F,eq_true h,sub_eq_add_neg]
  · simp [F,h]
section
variable (U : ℕ → Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ)
  (uz : ∀ s D P a c, U 0 s D P a c =
    c P + a * ∑ p ∈ s, c (insert p P))
  (us : ∀ k s D P a c, U (k+1) s D P a c =
    c P + a * (∑ p ∈ s, c (insert p P)) +
      ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
        U k (s.filter (· < q)) (D / (p*q)) (insert q (insert p P)) a c)
include uz us

lemma transfer (C M R : Finset ℕ → ℝ)
    (h : ∀ P, (∀ p ∈ P, 0 < p) → |C P - M P| ≤ R P)
    (k : ℕ) (s : Finset ℕ) (D : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p) (hp : ∀ p ∈ P, 0 < p) :
    |U k s D P (-1) C - U k s D P (-1) M| ≤ U k s D P 1 R := by
  have base (s P : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) (hp : ∀ p ∈ P, 0 < p) :
      |C P + -1 * (∑ p ∈ s, C (insert p P)) -
        (M P + -1 * (∑ p ∈ s, M (insert p P)))| ≤ R P + 1 * ∑ p ∈ s, R (insert p P) := by
    rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib,one_mul]
    refine (abs_add_le _ _).trans (add_le_add (h P hp) ?_)
    rw [abs_mul,abs_neg,abs_one,one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    exact h _ ((forall_mem_insert _ _ _).mpr ⟨hs i hi,hp⟩)
  induction k generalizing s D P with
  | zero =>
    rw [uz,uz,uz]
    exact base s P hs hp
  | succ k ih =>
    rw [us,us,us,add_sub_add_comm,← sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add (base s P hs hp) ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p hps
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro q hq
    exact ih _ _ _ (fun i hi => hs i (mem_filter.mp hi).1)
      ((forall_mem_insert _ _ _).mpr ⟨hs q (mem_filter.mp hq).1,(forall_mem_insert _ _ _).mpr ⟨hs p hps,hp⟩⟩)

lemma linear_sum (A : Finset ℕ) (F : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (s : Finset ℕ) (D : ℕ) (P : Finset ℕ) (a : ℝ) :
    U k s D P a (fun T => ∑ n ∈ A, F n T) = ∑ n ∈ A, U k s D P a (F n) := by
  induction k generalizing s D P with
  | zero =>
    simp only [uz, sum_add_distrib, ← mul_sum]
    rw [sum_comm (s := s)]
  | succ k ih =>
    simp only [us, sum_add_distrib, ← mul_sum]
    congr 1
    · rw [sum_comm (s := s)]
    rw [sum_comm (s := A)]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_comm (s := A)]
    exact sum_congr rfl (fun q _ => ih _ _ _)


lemma select (W : ℕ → Finset ℕ → ℕ → ℝ)
    (wz : ∀ s D, W 0 s D = 1 - (s.card : ℝ))
    (ws : ∀ k s D, W (k+1) s D = 1 - (s.card : ℝ) +
      ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p*q^3 ≤ D),
        W k (s.filter (· < q)) (D / (p*q)))
    (m k : ℕ) (s : Finset ℕ) (D : ℕ) (P : Finset ℕ) :
    U k s D P (-1) (fun T => if ∀ p ∈ T, p ∣ m then 1 else 0) =
      if ∀ p ∈ P, p ∣ m then W k (s.filter (· ∣ m)) D else 0 := by
  induction k generalizing s D P with
  | zero =>
    rw [uz,wz]
    exact singleton_sum m s P
  | succ k ih =>
    rw [us,ws,singleton_sum]
    simp only [ih, forall_mem_insert]
    by_cases h : ∀ p ∈ P, p ∣ m
    · simp only [eq_true h, and_true, if_true]
      congr 1
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro p _
      by_cases hp : p ∣ m
      · rw [if_pos hp]
        have sw : ∀ q, (s.filter (· < q)).filter (· ∣ m) = (s.filter (· ∣ m)).filter (· < q) :=
          fun _ => filter_comm _ _ _
        have eq : ((s.filter (· ∣ m)).filter (fun q => q < p ∧ p*q^3 ≤ D)) =
            (s.filter (fun q => q < p ∧ p*q^3 ≤ D)).filter (· ∣ m) := filter_comm _ _ _
        rw [eq,sum_filter (fun q => q ∣ m)]
        simp only [hp,and_true,sw]
      · simp [hp]
    · simp [h]

end

/-- Lower bound with local root densities and the actual Rosser support. -/
def H1 : Prop :=
  let U : ℕ → Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ)
      (fun s _ P a c => c P + a * ∑ p ∈ s, c (insert p P))
      (fun _ g s D P a c =>
        c P + a * (∑ p ∈ s, c (insert p P)) +
          ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
            g (s.filter (· < q)) (D / (p*q)) (insert q (insert p P)) a c)
  let R := fun P : Finset ℕ =>
    ∑ n ∈ range (∏ p ∈ P, p), if ∀ p ∈ P, p ∣ 100*n^3+27 then (1:ℝ) else 0
  ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
    let X := t^3
    let D := X / (max 1 (Nat.log 10 t))^4
    let s := (Icc 2 t).filter Nat.Prime
    221*(X:ℝ) ≤ 50*Real.log (X:ℝ) * U t s D ∅ (-1) (fun P => (X:ℝ)*R P/(∏ p ∈ P, p : ℕ))

/-- Absolute cost of replacing each progression by its density. -/
def H2 : Prop :=
  let U : ℕ → Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ)
      (fun s _ P a c => c P + a * ∑ p ∈ s, c (insert p P))
      (fun _ g s D P a c =>
        c P + a * (∑ p ∈ s, c (insert p P)) +
          ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
            g (s.filter (· < q)) (D / (p*q)) (insert q (insert p P)) a c)
  let R := fun P : Finset ℕ =>
    ∑ n ∈ range (∏ p ∈ P, p), if ∀ p ∈ P, p ∣ 100*n^3+27 then (1:ℝ) else 0
  ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
    let X := t^3
    let D := X / (max 1 (Nat.log 10 t))^4
    let s := (Icc 2 t).filter Nat.Prime
    100*Real.log (X:ℝ) * U t s D ∅ 1 R < (X:ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a168540_R1.H1 := by
  intro h1 h2
  let U : ℕ → Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → Finset ℕ → ℝ → (Finset ℕ → ℝ) → ℝ)
      (fun s _ P a c => c P + a * ∑ p ∈ s, c (insert p P))
      (fun _ g s D P a c =>
        c P + a * (∑ p ∈ s, c (insert p P)) +
          ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
            g (s.filter (· < q)) (D / (p*q)) (insert q (insert p P)) a c)
  let R := fun P : Finset ℕ =>
    ∑ n ∈ range (∏ p ∈ P, p), if ∀ p ∈ P, p ∣ 100*n^3+27 then (1:ℝ) else 0
  let W : ℕ → Finset ℕ → ℕ → ℝ :=
    Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℝ)
      (fun s _ => 1 - (s.card : ℝ))
      (fun _ g s D => 1 - (s.card : ℝ) +
        ∑ p ∈ s, ∑ q ∈ s.filter (fun q => q < p ∧ p * q ^ 3 ≤ D),
          g (s.filter (· < q)) (D / (p * q)))
  obtain ⟨b1,h1⟩ := h1
  obtain ⟨b2,h2⟩ := h2
  refine ⟨max (max b1 b2) 1, ?_⟩
  intro t ht
  let X := t^3
  let D := X / (max 1 (Nat.log 10 t))^4
  let s := (Icc 2 t).filter Nat.Prime
  let A := Ico X (2*X)
  let F := fun (n : ℕ) (P : Finset ℕ) =>
    if ∀ p ∈ P, p ∣ 100*n^3+27 then (1:ℝ) else 0
  let C := fun P : Finset ℕ => ∑ n ∈ A, F n P
  let M := fun P : Finset ℕ => (X:ℝ)*R P/(∏ p ∈ P, p : ℕ)
  have hs : ∀ p ∈ s, 0 < p := fun _ h => (mem_filter.mp h).2.pos
  have err := transfer U (by intros; rfl) (by intros; rfl) C M R
    (fun P hp => cubic P hp X) t s D ∅ hs (by simp)
  have low : 221*(X:ℝ) ≤ 50*Real.log (X:ℝ) * U t s D ∅ (-1) M := h1 t (by omega)
  have small : 100*Real.log (X:ℝ) * U t s D ∅ 1 R < (X:ℝ) := h2 t (by omega)
  have lx : 0 ≤ Real.log (X:ℝ) := by
    have : 0 < X := pow_pos (by omega : 0 < t) _
    apply Real.log_nonneg
    exact_mod_cast this
  have bound : 22*(X:ℝ) < 5*Real.log (X:ℝ) * U t s D ∅ (-1) C := by
    have v := mul_le_mul_of_nonneg_left (abs_le.mp err).1 lx
    linarith only [v,low,small]
  have equal : U t s D ∅ (-1) C =
      ∑ n ∈ A, W t ((100*n^3+27).primeFactors.filter (· ≤ t)) D := by
    unfold C
    rw [linear_sum U (by intros; rfl) (by intros; rfl) A F]
    refine sum_congr rfl ?_
    intro n _
    unfold F
    refine Eq.trans ?_ ((select U (by intros; rfl) (by intros; rfl) W (by intros; rfl) (by intros; rfl)
      (100*n^3+27) t s D ∅).trans ?_)
    · apply congrArg (U t s D ∅ (-1))
      funext P
      split <;> rfl
    rw [if_pos (by simp)]
    have eq : s.filter (· ∣ 100*n^3+27) = (100*n^3+27).primeFactors.filter (· ≤ t) := by
      ext p
      simp only [s,mem_filter,mem_Icc,Nat.mem_primeFactors]
      exact ⟨fun ⟨⟨⟨_,u⟩,hp⟩,hd⟩ => ⟨⟨hp,hd,by omega⟩,u⟩,
        fun ⟨⟨hp,hd,_⟩,u⟩ => ⟨⟨⟨hp.two_le,u⟩,hp⟩,hd⟩⟩
    rw [eq]
  rw [equal] at bound
  exact bound

end OMA.R_oeis_a168540_R1_H1_R1
