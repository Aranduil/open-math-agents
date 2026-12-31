import OMAReductions.R_oeis_a119505_R1_H2_R1_H1_R1
import Mathlib

-- Reduction oeis-a119505.R1.H2.R1.H1.R1.H2.R1 of step oeis-a119505.R1.H2.R1.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a119505_R1_H2_R1_H1_R1_H2_R1


/-!
# A finite Fourier test for decimal block complexity

Credit: @Zihanbubu. Source: https://oeis.org/A119505.
The frequencies sample the orbit of pi under multiplication by ten
modulo one. H1 is proved here by expanding two Gram sums. H2 is
a mean-square estimate only on arbitrarily large scales, not a
pointwise Fourier bound or a normality assumption. It remains open.

Equal words of length k+1 have close fractional tails. The lowest
10^k frequencies then give a large kernel. Count pairs of equal
words by grouping positions into fibers, then use Cauchy.
-/
open Real Finset OMA.S_oeis_a119505
open scoped Classical
noncomputable section

private def power (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, cos (f i))^2 + (∑ i ∈ range N, sin (f i))^2

private theorem expansion (N : ℕ) (f : ℕ → ℝ) :
    power N f = ∑ i ∈ range N, ∑ j ∈ range N, cos (f i - f j) := by
  simp only [power,sq,sum_mul,mul_sum,cos_sub,sum_add_distrib]
  congr 1 <;> exact sum_comm

def H1 : Prop :=
  ∀ (L M : ℕ) (x : ℕ → ℝ),
    (∑ i ∈ range L, ∑ j ∈ range L,
      ((∑ h ∈ range M, cos (2*π*h*(x i-x j)))^2 +
       (∑ h ∈ range M, sin (2*π*h*(x i-x j)))^2)) =
    (∑ u ∈ range M, ∑ v ∈ range M,
      ((∑ i ∈ range L, cos (2*π*((u:ℝ)-v)*x i))^2 +
       (∑ i ∈ range L, sin (2*π*((u:ℝ)-v)*x i))^2))

def H2 : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, ∃ L : ℕ, 0 < L ∧
    let M := 10^k
    let x := fun i : ℕ => Int.fract (π * 10^i)
    (3:ℝ)^k * (∑ u ∈ range M, ∑ v ∈ range M,
      ((∑ i ∈ range L, cos (2*π*((u:ℝ)-v)*x i))^2 +
       (∑ i ∈ range L, sin (2*π*((u:ℝ)-v)*x i))^2)) ≤
      ((L:ℝ)*M)^2

theorem exchange : H1 := by
  intro L M x
  change (∑ i ∈ range L, ∑ j ∈ range L, power M (fun h => 2*π*h*(x i-x j))) =
    ∑ u ∈ range M, ∑ v ∈ range M, power L (fun i => 2*π*((u:ℝ)-v)*x i)
  simp only [expansion]
  let f := fun i j u v : ℕ => cos (2*π*u*(x i-x j)-2*π*v*(x i-x j))
  calc
    _ = ∑ i ∈ range L, ∑ u ∈ range M, ∑ v ∈ range M, ∑ j ∈ range L, f i j u v := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold f
      congr 1
      ring

private def x (i : ℕ) := Int.fract (π*10^i)
private def block (k n : ℕ) : Fin k → ℕ := fun j => D (n + j.val)

private theorem decimal (n : ℕ) :
    10*x n = (D (n+2) : ℝ) + x (n+1) := by
  let a := π*10^n
  let b := π*10^(n+1)
  have e : b = 10*a := by dsimp [a,b]; ring
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have lo : 10*⌊a⌋₊ ≤ ⌊b⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [e]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le ha) (by norm_num)
  have hi : ⌊b⌋₊ < 10*(⌊a⌋₊+1) := by
    apply (Nat.floor_lt hb).mpr
    push_cast
    rw [e]
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (by norm_num)
  have eq : 10*⌊a⌋₊ + ⌊b⌋₊%10 = ⌊b⌋₊ := by omega
  have eq' : 10*(⌊a⌋₊:ℝ) + ((⌊b⌋₊%10 : ℕ):ℝ) = ⌊b⌋₊ := by exact_mod_cast eq
  change 10 * Int.fract a = ((⌊b⌋₊%10 : ℕ):ℝ) + Int.fract b
  rw [Int.fract,Int.fract,← natCast_floor_eq_intCast_floor ha,← natCast_floor_eq_intCast_floor hb]
  linarith

private theorem close (i j k : ℕ)
    (eq : block k (i+2) = block k (j+2)) :
    (10:ℝ)^k * |x i - x j| < 1 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero,one_mul,abs_lt]
    unfold x
    constructor <;> linarith [Int.fract_nonneg (π*10^i),Int.fract_nonneg (π*10^j),
      Int.fract_lt_one (π*10^i),Int.fract_lt_one (π*10^j)]
  | succ k ih =>
    have same : D (i+2) = D (j+2) := congrFun eq ⟨0,by omega⟩
    have eq' : block k (i+1+2) = block k (j+1+2) := by
      funext l
      have h := congrFun eq ⟨l.val+1,by omega⟩
      change D (i+2+(l.val+1)) = D (j+2+(l.val+1)) at h
      change D (i+1+2+l.val) = D (j+1+2+l.val)
      rwa [show i+1+2+l.val = i+2+(l.val+1) by omega,
        show j+1+2+l.val = j+2+(l.val+1) by omega]
    have scale : 10 * (x i-x j) = x (i+1)-x (j+1) := by
      rw [mul_sub,decimal,decimal,same]
      ring
    have res := ih (i+1) (j+1) eq'
    rw [← scale,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10),← mul_assoc,← pow_succ] at res
    exact res



private theorem large (i j k : ℕ) (eq : block (k+1) (i+2) = block (k+1) (j+2)) :
    ((↑(10^k : ℕ) : ℝ)/2)^2 ≤
      power (10^k) (fun h => 2*π*h*(x i - x j)) := by
  have dist := close i j (k+1) eq
  have good (h : ℕ) (hh : h ∈ range (10^k)) :
      (1:ℝ)/2 ≤ cos (2*π*h*(x i - x j)) := by
    let t := 2*π*h*(x i-x j)
    have bound : |t| ≤ 1 := by
      have hl : (h:ℝ) ≤ 10^k := by exact_mod_cast (mem_range.mp hh).le
      have hp : 2*π ≤ 10 := by linarith [Real.pi_lt_four]
      rw [pow_succ] at dist
      unfold t
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*π*h by positivity)]
      calc
        _ ≤ 10 * (10:ℝ)^k * |x i - x j| := by gcongr
        _ ≤ 1 := by linarith
    have e : t^2 ≤ 1 := by
      obtain ⟨l,u⟩ := abs_le.mp bound
      nlinarith
    exact le_trans (by linarith : (1:ℝ)/2 ≤ 1-t^2/2) (Real.one_sub_sq_div_two_le_cos)
  have s := sum_le_sum good
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div] at s
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) s 2) (sq_nonneg _)

private theorem packing {α : Type} [DecidableEq α] (L : ℕ) (w : ℕ → α) (K : ℕ → ℕ → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (pos : ∀ i j, 0 ≤ K i j)
    (same : ∀ i j, w i = w j → c ≤ K i j) :
    (L:ℝ)^2 * c ≤ ((range L).image w).card * (∑ i ∈ range L, ∑ j ∈ range L, K i j) := by
  let W := (range L).image w
  let F := fun v => (range L).filter fun i => w i = v
  let n := fun v => ((F v).card : ℝ)
  have into : ∀ i ∈ range L, w i ∈ W := fun _ hi => mem_image_of_mem _ hi
  have total : ∑ v ∈ W, n v = (L:ℝ) := by
    simpa [n,F] using sum_fiberwise_of_maps_to into (fun _ => (1:ℝ))
  have bound (v : α) : (n v)^2 * c ≤ ∑ i ∈ F v, ∑ j ∈ range L, K i j := by
    have one (i : ℕ) (hi : i ∈ F v) : n v * c ≤ ∑ j ∈ range L, K i j := by
      have sub : F v ⊆ range L := filter_subset _ _
      calc
        _ = ∑ _j ∈ F v, c := by simp [n]
        _ ≤ ∑ j ∈ F v, K i j :=
          sum_le_sum fun j hj => same i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pos i j)
    simpa only [sum_const,nsmul_eq_mul,← mul_assoc,← sq,n] using sum_le_sum one
  have cs : (∑ v ∈ W, n v)^2 ≤ (W.card : ℝ) * ∑ v ∈ W, (n v)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [total] at cs
  refine (mul_le_mul_of_nonneg_right cs hc).trans ?_
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum (fun v (_ : v ∈ W) => bound v)).trans_eq
    (sum_fiberwise_of_maps_to into (fun i => ∑ j ∈ range L, K i j))

end

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_oeis_a119505_R1_H2_R1_H1_R1.H2 := by
  intro swap small C
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1/(8*((C:ℝ)+1)) by positivity) (show (2:ℝ)/3 < 1 by norm_num)
  obtain ⟨k,kn,L,hL,h⟩ := small N
  let M : ℕ := 10^k
  let w := fun i => block (k+1) (i+2)
  let K := fun i j => power M (fun h => 2*π*h*(x i-x j))
  let S := ∑ i ∈ range L, ∑ j ∈ range L, K i j
  let W := (range L).image w
  have size := packing L w K (((M:ℝ)/2)^2) (sq_nonneg _)
    (fun i j => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i j he => large i j k he)
  have upper : (3:ℝ)^k * S ≤ ((L:ℝ)*M)^2 := by
    unfold S K power
    rw [swap L M x]
    exact h
  have low : (3:ℝ)^k ≤ 4*(W.card:ℝ) := by
    have pos : 0 < ((L:ℝ)*M)^2 := by unfold M; positivity
    apply le_of_mul_le_mul_right _ pos
    change _ ≤ (W.card:ℝ) * S at size
    have a := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ (3:ℝ)^k)
    have b := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) W.card)
    linarith
  have shrink := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (2:ℝ)/3) (by norm_num) kn).trans_lt hN
  rw [div_pow] at shrink
  have gap := (div_lt_div_iff₀ (by positivity) (by positivity)).mp shrink
  have enough : C*2^(k+1) < W.card := by
    have aux : (C:ℝ)*2^(k+1) < W.card := by
      rw [pow_succ]
      linarith [show (0:ℝ) < 2^k by positivity]
    exact_mod_cast aux
  refine ⟨k+1,L+2,enough.trans_le (card_le_card ?_)⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨i+2,mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hi) 2),rfl⟩

end OMA.R_oeis_a119505_R1_H2_R1_H1_R1_H2_R1
