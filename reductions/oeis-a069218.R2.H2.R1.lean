import OMAReductions.R_oeis_a069218_R2
import Mathlib

-- Reduction oeis-a069218.R2.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A069218
-- See also the earlier product bounds of Draconna, huynd2210 and moussan
-- in the parent notes. Here we group all runs of undivided sums with
-- their following divisor and use the quadratic form y(2x+y).

namespace OMA.R_oeis_a069218_R2_H2_R1
open OMA.S_oeis_a069218 Finset Filter

/-- At least three in eleven additions eventually go undivided. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 3*n ≤ 11*((range n).filter (fun i =>
    ¬3 ∣ a (i+1) + a (i+2) ∧ ¬2 ∣ a (i+1) + a (i+2))).card

/-- The excess of other additions over divisions by three is unbounded. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ n : ℕ,
    2*((range n).filter (fun i => 3 ∣ a (i+1) + a (i+2))).card + t ≤ n

/-- A sharp one-step identity. Put q²+q=d and dz=x+y. The term
subtracted from the new energy is the old energy times (1/q)². -/
lemma energy_identity (x y z d q : ℝ) (hd : q^2+q=d) (he : d*z=x+y) :
    d^2*(z*(2*y+z)) - (q+1)^2*(y*(2*x+y)) = (x-q*y)^2 := by
  linear_combination (d*z+x+y+2*d*y)*he - 2*y*(x+y)*hd

/-- For k additions followed by one division, the quadratic form
gains at least (154/141)^(11k) with a loss of (154/141)^6 for a
division by three. The near-tight cases are 3 and 112. -/
lemma block_bound (x y u v z : ℝ) (k d : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (casesK : (k=0 ∧ u=x ∧ v=y) ∨ (k=1 ∧ u=y ∧ v=x+y) ∨
      (k=2 ∧ u=x+y ∧ v=y+(x+y)))
    (casesD : d=2 ∨ d=3) (e : (d : ℝ)*z=u+v) :
    (154/141 : ℝ)^(11*k) * (y*(2*x+y)) ≤
      (154/141 : ℝ)^(if d = 3 then 6 else 0 : ℕ) * (z*(2*v+z)) := by
  have hp : 0 ≤ y*(2*x+y) := by positivity
  rcases casesK with ⟨hk,hu,hv⟩|⟨hk,hu,hv⟩|⟨hk,hu,hv⟩ <;>
    subst k u v <;> rcases casesD with rfl|rfl <;> norm_num at e ⊢
  · have hz : z = (x+y)/2 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (1*x - 1*y)
    linarith only [sq, sq_nonneg y, hp]
  · have hz : z = (x+y)/3 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (100000*x - 130199*y)
    linarith only [sq, sq_nonneg y, hp]
  · have hz : z = (y+(x+y))/2 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (1250*x - 639*y)
    linarith only [sq, sq_nonneg y, hp]
  · have hz : z = (y+(x+y))/3 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (1400*x - 599*y)
    linarith only [sq, sq_nonneg y, hp]
  · have hz : z = ((x+y)+(y+(x+y)))/2 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (3000*x - 1961*y)
    linarith only [sq, sq_nonneg y, hp]
  · have hz : z = ((x+y)+(y+(x+y)))/3 := by linarith only [e]
    rw [hz]
    have sq := sq_nonneg (16000*x - 9909*y)
    linarith only [sq, sq_nonneg y, hp]

lemma incr (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n+1)).filter p).card =
    ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split <;> simp_all

/-- The mark-to-mark estimate, with no frequency hypothesis.
No three consecutive updates can be undivided, by parity. -/
lemma advance (X D U C : ℕ → ℕ)
    (recX : ∀ i, D i * X (i+2) = X i + X (i+1))
    (ds : ∀ i, D i = 1 ∨ D i = 2 ∨ D i = 3)
    (odd : ∀ i, D i = 1 → ¬2 ∣ X i + X (i+1))
    (au : ∀ i, U (i+1) = U i + if D i=1 then 1 else 0)
    (ac : ∀ i, C (i+1) = C i + if D i=3 then 1 else 0) :
    let r : ℝ := 154/141
    let P := fun i => (X (i+1) : ℝ)*(2*X i + X (i+1))
    ∀ i, ∃ j, i < j ∧ j ≤ i+3 ∧
      r^(11*U j) * (r^(6*C i) * P i) ≤ r^(11*U i) * (r^(6*C j) * P j) := by
  intro r P i
  have nxt : ∃ k : ℕ, k ≤ 2 ∧ (D (i+k) = 2 ∨ D (i+k) = 3) ∧
      (∀ l < k, D (i+l)=1) := by
    rcases ds i with h|h
    · rcases ds (i+1) with h'|h'
      · rcases ds (i+2) with h''|h''
        · have t := recX i
          have s := recX (i+1)
          rw [h, one_mul] at t
          rw [h', one_mul] at s
          have f := odd i h
          have g := odd (i+1) h'
          have j := odd (i+2) h''
          change X (i+3) = X (i+1) + X (i+2) at s
          change ¬2 ∣ X (i+2) + X (i+3) at j
          rw [← t] at f
          change ¬2 ∣ X (i+1) + X (i+2) at g
          rw [← s] at g
          omega
        · refine ⟨2,le_rfl,h'',?_⟩
          intro l hl
          interval_cases l <;> assumption
      · exact ⟨1,by decide,h',fun l hl => by interval_cases l; exact h⟩
    · exact ⟨0,by decide,h,by omega⟩
  obtain ⟨k,hk,hd,hprev⟩ := nxt
  have dn : D (i+k) ≠ 1 := by omega
  have us : U (i+k) = U i + k ∧ C (i+k) = C i := by
    interval_cases k
    · simp
    · have b : D i = 1 := hprev 0 (by decide)
      simp only [au i, ac i, b]; norm_num
    · have b : D i = 1 := hprev 0 (by decide)
      have c : D (i+1) = 1 := hprev 1 (by decide)
      rw [show i+2=i+1+1 by omega,au,au,ac,ac,b,c]
      norm_num [Nat.add_assoc]
  have uj : U (i+k+1) = U i + k := by rw [au, if_neg dn, Nat.add_zero, us.1]
  have cj : 6*C (i+k+1) = 6*C i + if D (i+k) = 3 then 6 else 0 := by
    rw [ac,us.2]
    split <;> omega
  have gain : r^(11*k) * P i ≤
      r^(if D (i+k)=3 then 6 else 0 : ℕ) * P (i+k+1) := by
    apply block_bound _ _ (X (i+k)) _ _ _ (D (i+k)) (by positivity) (by positivity) _ hd
    · exact_mod_cast recX (i+k)
    · interval_cases k
      · exact Or.inl ⟨rfl,rfl,rfl⟩
      · have t := recX i
        rw [show D i = 1 from hprev 0 (by decide),one_mul] at t
        exact Or.inr (Or.inl ⟨rfl,rfl,by exact_mod_cast t⟩)
      · have t := recX i
        have s := recX (i+1)
        rw [show D i = 1 from hprev 0 (by decide),one_mul] at t
        change D (i+1) * X (i+3) = X (i+1) + X (i+2) at s
        rw [hprev 1 (by decide),one_mul,t] at s
        exact Or.inr (Or.inr ⟨rfl,by exact_mod_cast t,by exact_mod_cast s⟩)
  refine ⟨i+k+1,by omega,by omega,?_⟩
  rw [uj, Nat.mul_add, cj, pow_add, pow_add]
  have hr : 0 < r := by unfold r; norm_num
  calc
    _ = r^(11*U i) * r^(6*C i) * (r^(11*k)*P i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gain (by positivity)
    _ = _ := by ring

/-- Arbitrarily high energy forces escape, since a repeated pair
would bound the entire orbit, and X i ≤ 3 X (i+1). -/
lemma escape (X : ℕ → ℕ) (recX : ∀ i, X (i+2) = step (X i+X (i+1)))
    (control : ∀ i, X i ≤ 3*X (i+1))
    (unb : ∀ b : ℝ, ∃ i, b < (X (i+1) : ℝ)*(2*X i + X (i+1))) :
    Tendsto X atTop atTop := by
  let P (i : ℕ) := (X (i+1) : ℝ)*(2*X i + X (i+1))
  have nr : ∀ i j, i < j → (X i, X (i+1)) ≠ (X j, X (j+1)) := by
    intro i j lt eq
    have eq' : ∀ k, X (i+k) = X (j+k) ∧ X (i+k+1) = X (j+k+1) := by
      intro k
      induction k with
      | zero => exact Prod.mk.inj eq
      | succ k ih =>
        refine ⟨ih.2,?_⟩
        change X (i+k+2) = X (j+k+2)
        rw [recX,recX,ih.1,ih.2]
    obtain ⟨M, hm⟩ := ((Set.finite_Iic j).image P).bddAbove
    have bd : ∀ n, P n ≤ M := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ j
        · exact hm ⟨n,hn,rfl⟩
        have en : P (i+(n-j)) = P n := by
          obtain ⟨u,v⟩ := eq' (n-j)
          rw [show j+(n-j)=n by omega] at u v
          unfold P
          rw [u,v]
        rw [← en]
        exact ih _ (by omega)
    obtain ⟨n,hn⟩ := unb M
    exact (bd n).not_gt hn
  have inj : Function.Injective (fun i => (X i,X (i+1))) := by
    intro i j e
    rcases lt_trichotomy i j with l|m|g
    · exact (nr i j l e).elim
    · exact m
    · exact (nr j i g e.symm).elim
  rw [tendsto_atTop]
  intro b
  have hf := ((Set.finite_Iic (3*b)).prod (Set.finite_Iic b)).preimage
    (f := fun i => (X i,X (i+1))) inj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  by_contra! he
  have e := control (n-1)
  rw [show n-1+1=n by omega] at e
  have : n-1 ≤ N := hN (show X (n-1) ≤ 3*b ∧ X (n-1+1) ≤ b from
    ⟨by omega,by rw [show n-1+1=n by omega]; omega⟩)
  omega

lemma growth (P : ℕ → ℝ) (U C : ℕ → ℕ) (r : ℝ) (hr : 1 < r)
    (start : 1 ≤ P 0) (startU : U 0 = 0)
    (mono : Monotone U) (inc : ∀ i, C (i+1) ≤ C i + 1)
    (nxt : ∀ i, ∃ j, i < j ∧ j ≤ i+3 ∧
      r^(11*U j) * (r^(6*C i) * P i) ≤ r^(11*U i) * (r^(6*C j) * P j))
    (bal : ∀ t : ℕ, ∃ n, 6*C n + t ≤ 11*U n) :
    ∀ b : ℝ, ∃ i, b < P i := by
  have rp : 0 < r := by linarith
  have good : ∀ n, ∃ i, n ≤ i ∧ i ≤ n+2 ∧ r^(11*U i) ≤ r^(6*C i) * P i := by
    intro n
    induction n with
    | zero =>
      refine ⟨0,le_rfl,by decide,?_⟩
      rw [startU,mul_zero,pow_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr.le) start
    | succ n ih =>
      obtain ⟨i,hi,hi',g⟩ := ih
      by_cases e : n = i
      · subst i
        obtain ⟨j,hj,hj',gj⟩ := nxt n
        refine ⟨j,hj,by omega,?_⟩
        apply le_of_mul_le_mul_left _ (show 0 < r^(11*U n) by positivity)
        rw [mul_comm (r^(11*U n))]
        exact (mul_le_mul_of_nonneg_left g (by positivity)).trans gj
      · exact ⟨i,by omega,by omega,g⟩
  intro b
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt b hr
  obtain ⟨n,hn⟩ := bal (t+12)
  obtain ⟨i,hi,hi',g⟩ := good n
  have ci : C i ≤ C n + 2 := by
    have c1 := inc n
    have c2 : C (n+2) ≤ C (n+1) + 1 := inc (n+1)
    rcases (show i=n ∨ i=n+1 ∨ i=n+2 by omega) with e|e|e <;> subst i <;> omega
  refine ⟨i,ht.trans_le ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < r^(6*C i) by positivity)
  rw [← pow_add]
  exact (pow_le_pow_right₀ hr.le (show 6*C i + t ≤ 11*U i by have := mono hi; omega)).trans g

/-- In particular, for any bounded orbit the discrepancy 11 U − 6 C
is bounded above. A periodic word must have 6 C ≥ 11 U per period.
Here U counts undivided sums and C counts divisions by three. -/
theorem criterion (X : ℕ → ℕ) (x0 : 1 ≤ X 0) (x1 : 1 ≤ X 1)
    (control0 : X 0 ≤ 3*X 1) (recX : ∀ i, X (i+2) = step (X i + X (i+1)))
    (bal : ∀ t : ℕ, ∃ n : ℕ,
      6*((range n).filter (fun i => 3 ∣ X i + X (i+1))).card + t ≤
      11*((range n).filter (fun i => ¬3 ∣ X i + X (i+1) ∧ ¬2 ∣ X i + X (i+1))).card) :
    Tendsto X atTop atTop := by
  let D := fun i => if 3 ∣ X i + X (i+1) then 3 else
    if 2 ∣ X i + X (i+1) then 2 else 1
  let U := fun n => ((range n).filter (fun i =>
    ¬3 ∣ X i + X (i+1) ∧ ¬2 ∣ X i + X (i+1))).card
  let C := fun n => ((range n).filter (fun i => 3 ∣ X i + X (i+1))).card
  let P := fun i => (X (i+1) : ℝ)*(2*X i + X (i+1))
  have sum (i : ℕ) : D i * X (i+2) = X i + X (i+1) := by
    rw [recX]
    unfold step D
    split
    · exact Nat.mul_div_cancel' (by assumption)
    split
    · exact Nat.mul_div_cancel' (by assumption)
    · exact one_mul _
  have ds (i : ℕ) : D i = 1 ∨ D i = 2 ∨ D i = 3 := by
    unfold D
    split_ifs <;> decide
  have odd (i : ℕ) : D i = 1 → ¬2 ∣ X i + X (i+1) := by
    unfold D
    by_cases three : 3 ∣ X i + X (i+1) <;> by_cases two : 2 ∣ X i + X (i+1) <;> simp [three,two]
  have au (i : ℕ) : U (i+1) = U i + if D i = 1 then 1 else 0 := by
    unfold U D
    rw [incr]
    by_cases three : 3 ∣ X i + X (i+1) <;> by_cases two : 2 ∣ X i + X (i+1) <;> simp [three,two]
  have ac (i : ℕ) : C (i+1) = C i + if D i = 3 then 1 else 0 := by
    unfold C D
    rw [incr]
    by_cases three : 3 ∣ X i + X (i+1) <;> by_cases two : 2 ∣ X i + X (i+1) <;> simp [three,two]
  have control : ∀ i, X i ≤ 3 * X (i+1) := by
    rintro (_|i)
    · exact control0
    · have h := ds i
      have u := Nat.mul_le_mul_right (X (i+2)) (show D i ≤ 3 by omega)
      rw [sum] at u
      exact le_trans (Nat.le_add_left _ _) u
  have start : 1 ≤ P 0 := by
    unfold P
    have u : (1 : ℝ) ≤ X 0 := by exact_mod_cast x0
    have v : (1 : ℝ) ≤ X 1 := by exact_mod_cast x1
    exact one_le_mul_of_one_le_of_one_le v (by norm_num; linarith)
  have mono : Monotone U := monotone_nat_of_le_succ fun i => by rw [au]; omega
  have inc (i) : C (i+1) ≤ C i + 1 := by rw [ac]; split <;> omega
  exact escape X recX control (growth P U C (154/141) (by norm_num) start
    (by simp [U]) mono inc (advance X D U C sum ds odd au ac) bal)

theorem main : H1 → H2 → OMA.R_oeis_a069218_R2.H2 := by
  intro h1 h2
  apply OMA.R_oeis_a069218_R2.coding.1
  have h : Tendsto (fun i : ℕ => a (i+1)) atTop atTop := by
    apply criterion _ (by decide) (by decide) (by decide)
    · intro i
      change step (a (i+2)+a (i+1)) = step (a (i+1)+a (i+2))
      rw [add_comm]
    · intro t
      obtain ⟨N,hn⟩ := eventually_atTop.mp h1
      obtain ⟨n,e⟩ := h2 (t+N)
      have l := hn n (by omega)
      refine ⟨n,?_⟩
      change 6*((range n).filter (fun i => 3 ∣ a (i+1) + a (i+2))).card + t ≤
        11*((range n).filter (fun i => ¬3 ∣ a (i+1) + a (i+2) ∧ ¬2 ∣ a (i+1) + a (i+2))).card
      omega
  rw [tendsto_atTop] at h ⊢
  intro b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h b)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have := hN (n-1) (by omega)
  simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using this

end OMA.R_oeis_a069218_R2_H2_R1
