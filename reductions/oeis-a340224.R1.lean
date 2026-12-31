import OMAStatements.S_oeis_a340224

/-! # Adjacent ratios in the triangular-delay recurrence

The first step extracts the parent recurrence and bounds the length of any low-depth block.
The second sums the cubic potential along parent paths under adjacent-ratio regularity.
The remaining step asks only for that ratio limit. Its converse follows directly from the
conjectured asymptotic, so it captures precisely the unresolved oscillation problem.
-/

-- Credit: @para1lel
namespace OMA.R_oeis_a340224_R1
open Filter Asymptotics OMA.S_oeis_a340224
open scoped Topology

def H1 : Prop :=
  let x := fun i : ℕ => a (i+1)
  x 0=0 ∧ (∀ i, x (i+1)=x (i-x i*(x i-1)/2)+1) ∧
    ∀ M s : ℕ, ∃ i, s ≤ i ∧ i ≤ s+(M+1)*(M*(M-1)/2+1) ∧ M<x i

def H2 : Prop := ∀ x : ℕ → ℕ, x 0=0 →
  (∀ i, x (i+1)=x (i-x i*(x i-1)/2)+1) →
  (∀ M N : ℕ, ∃ n ≥ N, M<x n) →
  Tendsto (fun n => (x (n+1):ℝ)/(x n:ℝ)) atTop (𝓝 1) →
  Tendsto (fun n : ℕ => (x n:ℝ)^3/6/(n:ℝ)) atTop (𝓝 1)

def H3 : Prop := Tendsto (fun n : ℕ => (a (n+1):ℝ)/(a n:ℝ)) atTop (𝓝 1)

section CubicNormalization

private theorem cube_to_root (h : Tendsto (fun i : ℕ => ((a (i+1):ℝ)^3/6)/(i:ℝ)) atTop (𝓝 1)) :
    IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => (6*(n:ℝ))^((1:ℝ)/3)) := by
  have hx : Tendsto (fun i : ℕ => (a (i+1):ℝ)^3/(6*((i:ℝ)+1))) atTop (𝓝 1) := by
    have hm := h.mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [mul_one] at hm
    apply hm.congr'; filter_upwards [eventually_gt_atTop 0] with i hi
    change ((a (i+1):ℝ)^3/6/(i:ℝ))*((i:ℝ)/((i:ℝ)+1)) = _
    have hn : (i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    field_simp
  have hy := hx.rpow_const (p:=(1:ℝ)/3) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hy
  apply (isEquivalent_iff_tendsto_one ?_).2
  · apply (tendsto_add_atTop_iff_nat 1).1
    apply hy.congr'; filter_upwards with i
    change ((a (i+1):ℝ)^3/(6*((i:ℝ)+1)))^((1:ℝ)/3) = (a (i+1):ℝ)/(6*((i+1:ℕ):ℝ))^((1:ℝ)/3)
    have hpow := Real.pow_rpow_inv_natCast (x:=(a (i+1):ℝ)) (n:=3) (by positivity) (by decide)
    norm_num at hpow
    rw [Real.div_rpow (by positivity) (by positivity),hpow]
    simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'

end CubicNormalization

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a340224.main := by
  intro h1 h2 h3
  obtain ⟨hz,hr,hb⟩ := h1
  apply cube_to_root
  apply h2 (fun i => a (i+1)) hz hr
  · intro M N
    obtain ⟨i,hi,_,hd⟩ := hb M N
    exact ⟨i,hi,hd⟩
  · exact h3.comp (tendsto_add_atTop_nat 1)

end OMA.R_oeis_a340224_R1
