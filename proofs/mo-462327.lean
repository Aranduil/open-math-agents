import OMAStatements.S_mo_462327

open OMA.S_mo_462327 Filter Topology Finset

/- Use the reciprocal of the shifted tail Tₙ - n³. The recursion in these
coordinates is nonexpansive. The map H transports the recursion at x+1
to the one at x, at a cost of at most 1/m² at the last truncation.
Summing the error over the first m shifts suffices. -/
namespace Ram

noncomputable section

def g (x n u : ℝ) :=
  let a := (n+1)^3
  (1+a*u)/(a+(2*n+1)*(2*x*(x+1))*(1+a*u))

def U (x : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | n, m+1 => g x n (U x (n+1) m)

def H (x n u : ℝ) :=
  let z := x+1
  (1+z*((z-n)^2+n^2)*u)/(z*(z^2+2*z*n+2*n^2)+4*z^2*n^4*u)

variable {x : ℝ}

lemma nn (hx : 0 ≤ x) (n m : ℕ) : 0 ≤ U x n m := by
  induction m generalizing n with
  | zero => exact le_rfl
  | succ m ih =>
    have := ih (n+1)
    rw [U]; dsimp [g]; positivity

lemma pos (hx : 0 ≤ x) (n m : ℕ) : 0 < U x n (m+1) := by
  have := nn hx (n+1) m
  rw [U]; dsimp [g]; positivity

lemma tail (hx : 0 ≤ x) (n m : ℕ) :
    T (2*x*(x+1)) n m = (n:ℝ)^3 + 1 / U x n (m+1) := by
  induction m generalizing n with
  | zero =>
    rw [T,U,U]
    dsimp [b,g]
    field_simp
    ring
  | succ m ih =>
    have := pos hx (n+1) m
    rw [T,U,ih]
    dsimp [b,g]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 2500000 in
lemma transport (hx : 0 ≤ x) {n u : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) :
    H x n (g (x+1) n u) = g x n (H x (n+1) u) := by
  dsimp [g,H]
  field_simp
  ring

lemma contract (hx : 0 ≤ x) {n u v : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) (h : u ≤ v) :
    g x n u ≤ g x n v ∧ g x n v - g x n u ≤ v-u := by
  have hv := hu.trans h
  let a := (n+1)^3
  let b := (2*n+1)*(2*x*(x+1))
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have e : g x n v - g x n u =
      (v-u)*a^2/((a+b*(1+a*v))*(a+b*(1+a*u))) := by
    change (1+a*v)/(a+b*(1+a*v)) - (1+a*u)/(a+b*(1+a*u)) = _
    field_simp
    ring
  rw [← sub_nonneg,e]
  have := sub_nonneg.mpr h
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [sq]
  gcongr <;> exact le_add_of_nonneg_right (by positivity)

lemma gap (hx : 0 ≤ x) (n m : ℕ) (h : n+m ≠ 0) :
    U x n m ≤ H x n (U (x+1) n m) ∧
    H x n (U (x+1) n m) - U x n m ≤ 1/((n:ℝ)+m)^2 := by
  induction m generalizing n with
  | zero =>
    simp only [U, Nat.cast_zero,add_zero,sub_zero]
    dsimp [H]
    have hn : 0 < (n:ℝ) := by positivity
    simp only [mul_zero,add_zero]
    refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ x from hx) (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg (x+1)) (show 0 ≤ (n:ℝ) by positivity),show 0 ≤ (x+1)^3 by positivity]
  | succ m ih =>
    obtain ⟨h1,h2⟩ := ih (n+1) (by omega)
    rw [U,U,transport hx (by positivity) (nn (by positivity) _ _)]
    push_cast at h1 h2 ⊢
    have hc := contract hx (n := (n:ℝ)) (by positivity) (nn hx _ _) h1
    refine ⟨hc.1,hc.2.trans ?_⟩
    simpa [add_assoc, add_comm, add_left_comm] using h2

end
end Ram

open Ram

theorem OMA.solution : type_of% @OMA.S_mo_462327.main := by
  intro x hx
  have hf (m : ℕ) : 1 / T (2*x*(x+1)) 0 m = U x 0 (m+1) := by
    simp [tail hx]
  simp_rw [hf]
  let f (k : ℕ) := 1 / (x + ((k:ℝ)+1))^3
  have hs : Summable f := by
    have h : Summable (fun n : ℕ => ((n:ℝ)^3)⁻¹) :=
      (Real.summable_nat_pow_inv (p:=3)).mpr (by decide)
    refine Summable.of_nonneg_of_le (fun k => by unfold f; positivity) ?_
      ((summable_nat_add_iff 1).mpr h)
    intro k
    unfold f
    simp only [one_div,Nat.cast_add,Nat.cast_one]
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have est (m k : ℕ) :
      U x 0 (m+1) ≤ ∑ j ∈ range k, f j + U (x+k) 0 (m+1) ∧
      (∑ j ∈ range k, f j) + U (x+k) 0 (m+1) - U x 0 (m+1) ≤ (k:ℝ)/((m:ℝ)+1)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have p := gap (show 0 ≤ x+k by positivity) 0 (m+1) (by omega)
      have e (a v : ℝ) (ha : 0 ≤ a) : H a 0 v = 1/(a+1)^3 + v := by
        dsimp [H]
        ring_nf
        field_simp
        ring
      rw [Nat.cast_zero,e _ _ (by positivity)] at p
      simp only [zero_add,Nat.cast_add,Nat.cast_one] at p
      rw [sum_range_succ]
      simp only [Nat.cast_succ,← add_assoc,f,add_div] at *
      constructor <;> linarith
  have bounds (m : ℕ) :
      |U x 0 (m+1) - ∑ j ∈ range (m+1), f j| ≤ 1/((m:ℝ)+1) := by
    obtain ⟨h1,h2⟩ := est m (m+1)
    have hb : U (x+(m+1:ℕ)) 0 (m+1) ≤ 1/((m:ℝ)+1) := by
      have := nn (show 0 ≤ x+(m+1:ℕ) by positivity) 1 m
      rw [U]
      dsimp [g]
      simp only [Nat.cast_zero,zero_add,one_pow,one_mul]
      have ee : (m:ℝ)+1 ≤ 2*(x+(m+1:ℕ))*(x+(m+1:ℕ)+1) := by push_cast; nlinarith
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left ee (add_nonneg zero_le_one this)]
    have hn := nn (show 0 ≤ x+(m+1:ℕ) by positivity) 0 (m+1)
    rw [Nat.cast_succ] at h1 h2 hb hn
    rw [show ((m:ℝ)+1)/((m:ℝ)+1)^2 = 1/((m:ℝ)+1) by field_simp] at h2
    rw [abs_le]
    constructor <;> linarith
  have h0 : Tendsto (fun m : ℕ => U x 0 (m+1) - ∑ j ∈ range (m+1), f j) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact bounds m)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := h0.add (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  simpa [Function.comp_def,f] using h1
