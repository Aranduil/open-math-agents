import OMAReductions.R_oeis_a402459_R3_H1_R1

-- Reduction oeis-a402459.R3.H1.R1.H2.R2 of step oeis-a402459.R3.H1.R1.H2
-- Credit: @Magicalliuning

/-!
A single possible shifted root per valuation for the odd zero-remainder step.
Liuning Peng with OpenAI Codex. Source: OEIS A402459 by Himesh Neupane,
the R3 formulation by @mn4wdrvvbk-concorde and the merged R3.H1.R1 reduction.

This alternative treats both parities simultaneously. H1 and H2 are separate
arithmetic estimates with author-side Lean proofs. H3 is the remaining
one-index problem. Every v permits at most one y in its two size intervals:
the roots of the displayed congruence are opposite modulo 3Q and cannot
both lie in those intervals. The length and original root are then fixed.
See TailWindow.unique, Candidate.bounds, zero_remainder and scan_iff in
https://github.com/Magicalliuning/math-research-supplements/tree/ec1ed5f26d7f19e5933edffcba2bc4b93255de15/increments/a402459/valuation-frontier
The check below uses only the parent import.
-/

namespace OMA.R_oeis_a402459_R3_H1_R1_H2_R2

/-- Precision in an approximation to a 3-adic root of 2Y²+1. -/
def H1 : Prop :=
  ∀ T y : ℕ, 397 ≤ T → 3^(5*T) ∣ 2*y^2+1 → 3^(127*T-75) < y^45

/-- Bounded Hensel certificate for the high-valuation leading-one case. -/
def H2 : Prop :=
  ∀ n x y : ℕ, 10 ≤ n → n ≤ 10000 →
    2*y*y+1 = 2*x*x+3^(2*n+1) → 3^n ≤ x → y*y < 3^(2*n+1) →
    3^n ∣ 2*y*y+1 → (∀ i : ℕ, (x*x)/3^i%3 ≤ 1) → False

/-- Test the single possible root. The normalized square, offset and
residual trits are all read from y and v. -/
def H3 : Prop :=
  ∀ v y : ℕ,
    let Q := 3^(2*v)
    let M := (2*y^2+1)/Q
    let m := Nat.log 3 M / 2
    let S := (M-3^(2*m+1))/2
    let u := Nat.sqrt S - 3^m
    5001 ≤ v → y < 2*Q → (y < Q ∨ 3*Q < 2*y) →
    (2*y^2+1) % (3*Q) = 2*Q →
    10001 ≤ v+m → 1139 ≤ m → m ≤ v →
    29*v ≤ 225*m+995 → 254*(2*v/5) < 45*(2*(v+m)+1)+150 →
    3^(2*m+1) ≤ M → M < 2*3^(2*m+1) →
    M = 2*S+3^(2*m+1) → S = (3^m+u)^2 →
    u % 3 ≠ 0 → u % 2 = 1 → 3^m ≤ u^2 → 4*u < 3^m →
    2*(u^2+2*3^m*u) < 3^(2*m) →
    (∀ i : ℕ, (u^2+2*3^m*u)/3^i%3 ≤ 1) → False

theorem cut {m v n y : ℕ} (h : H1) (hn : 10001 ≤ n)
    (hm : n=v+m) (hv : m ≤ v) (hy : y^2<3^(2*n+1)) (hd : 3^(2*v)∣2*y^2+1) :
    1139 ≤ m ∧ 29*v ≤ 225*m+995 ∧ 254*(2*v/5)<45*(2*n+1)+150 := by
  have ht := h (2*v/5) y (by omega) ((pow_dvd_pow _ (by omega : 5*(2*v/5)≤2*v)).trans hd)
  have h1 := Nat.pow_lt_pow_left ht (by decide : 2≠0)
  have h2 := Nat.pow_lt_pow_left hy (by decide : 45≠0)
  rw [←pow_mul 3,←pow_mul y,mul_comm 45 2,pow_mul y] at h1
  rw [←pow_mul 3] at h2
  have h3 : (127*(2*v/5)-75)*2<(2*n+1)*45 := by
    by_contra! h0
    exact (h1.trans h2).not_ge (Nat.pow_le_pow_right (by decide) h0)
  have hb : 29*v≤225*m+995 := by omega
  refine ⟨?_,hb,by omega⟩
  by_contra! hf
  have hh : n=10001 := by omega
  have : 3545≤2*v/5 := by omega
  omega

theorem trit {X k i : ℕ} (h : ∀ j, X/3^j%3≤1) :
    (3^k*X)/3^i%3≤1 := by
  rcases le_or_gt k i with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left X (by positivity : 0<3^k)]
    exact h a
  · have hh : 3^i*3∣3^k*X := by
      rw [←pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
    rw [←Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd hh]
    simp

theorem head_digit {X k : ℕ} (hx : X<3^k) (h : ∀ i, X/3^i%3≤1) :
    ∀ i, (3^k+X)/3^i%3≤1 := by
  intro i
  rcases le_or_gt k i with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,←Nat.div_div_eq_div_mul,add_comm (3^k) X,
      Nat.add_div_right _ (by positivity : 0<3^k),Nat.div_eq_of_lt hx,zero_add]
    exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  · have hh : 3^i*3∣3^k := by rw [←pow_succ];exact pow_dvd_pow _ he
    rw [←Nat.mod_mul_right_div_self,Nat.add_mod,Nat.mod_eq_zero_of_dvd hh,zero_add,
      Nat.mod_mod,Nat.mod_mul_right_div_self]
    exact h i

theorem survivor {m v u y : ℕ} (h1 : H1) (h2 : H2) (h3 : H3)
    (hn : 16≤v+m) (hv : m≤v)
    (hu : u%3≠0) (hu' : u%2=1) (hu2 : 3^m≤u^2) (hu4 : 4*u<3^m)
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i : ℕ, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*(2*(3^m+u)^2+3^(2*m+1))) : False := by
  let Q := 3^(2*v)
  let M := 2*(3^m+u)^2+3^(2*m+1)
  let x := 3^v*(3^m+u)
  have hp : (3^m+u)^2=3^(2*m)+(u^2+2*3^m*u) := by
    rw [mul_comm 2 m,pow_mul];ring
  have hL : (3:ℕ)^(2*(v+m)+1)=3^(2*v)*3^(2*m+1) := by
    rw [←pow_add];congr 1;omega
  have hx : x^2=3^(2*v)*(3^m+u)^2 := by
    unfold x
    rw [mul_pow,←pow_mul,mul_comm v 2]
  have he' : 2*y^2+1=2*x^2+3^(2*(v+m)+1) := by
    rw [hx,hL,he];ring
  have ht : 3^(v+m)≤x := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hy : y^2 < 3^(2*(v+m)+1) := by
    rw [hL,pow_succ' 3 (2*m)]
    have h := he
    rw [hp,pow_succ' 3 (2*m)] at h
    linarith only [h,Nat.mul_lt_mul_of_pos_left hb (by positivity : 0<3^(2*v))]
  have hv' : 3^(2*v)∣2*y^2+1 := ⟨M,he⟩
  have hn' : 10001≤v+m := by
    by_contra! h
    have hd' := (pow_dvd_pow 3 (by omega : v+m≤2*v)).trans hv'
    have hh : ∀ i, x^2/3^i%3≤1 := by
      intro i
      rw [hx,hp]
      exact trit (head_digit (by omega) hd)
    rw [sq x,sq y,←mul_assoc,←mul_assoc] at he'
    rw [sq y,←mul_assoc] at hd'
    rw [sq y] at hy
    simp only [sq] at hh
    exact h2 _ _ _ (by omega) (by omega) he' ht hy hd' hh
  obtain ⟨hm',hv1,hp'⟩ := cut h1 hn' rfl hv hy hv'
  have hsize : y<2*Q ∧ (y<Q ∨ 3*Q<2*y) := by
    have hlo := Nat.pow_le_pow_left ht 2
    rw [←pow_mul,mul_comm (v+m) 2] at hlo
    have hq : (3:ℕ)^(4*v)=Q^2 := by unfold Q;rw [←pow_mul];congr 1;omega
    rcases lt_or_eq_of_le hv with h|h
    · have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 2*(v+m)+1≤4*v)
      rw [hq] at hh
      have hh' : y<Q := by
        by_contra! h0
        have := Nat.pow_le_pow_left h0 2
        omega
      exact ⟨by omega,.inl hh'⟩
    · rw [show 2*(v+m)=4*v by omega,hq] at hlo
      rw [pow_succ' 3 (2*(v+m)),show 2*(v+m)=4*v by omega,hq] at hy he'
      have hQ : 3≤Q := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤2*v)
      constructor
      · by_contra! hh
        have := Nat.pow_le_pow_left hh 2
        nlinarith
      · right
        by_contra! hh
        have := Nat.pow_le_pow_left hh 2
        nlinarith
  have hq : (2*y^2+1)/Q=M := by
    rw [he]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hM : M%3=2 := by
    have h0 : 3∣3^m := dvd_pow_self _ (by omega)
    have hz : 3∣3^(2*m+1) := dvd_pow_self _ (by omega)
    have hh : (3^m+u)%3=1 ∨ (3^m+u)%3=2 := by omega
    unfold M
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod (3^m+u),Nat.mod_eq_zero_of_dvd hz]
    rcases hh with h|h <;> rw [h]
  have hr : (2*y^2+1)%(3*Q)=2*Q := by
    change 2*y^2+1=Q*M at he
    rw [he,mul_comm 3 Q,Nat.mul_mod_mul_left,hM,mul_comm Q]
  have hupp : 3^(2*m+1)≤M ∧ M<2*3^(2*m+1) := by
    unfold M
    rw [hp,pow_succ' 3 (2*m)]
    omega
  have hl : Nat.log 3 M / 2=m := by
    have hlog : Nat.log 3 M=2*m+1 :=
      Nat.log_eq_of_pow_le_of_lt_pow hupp.1 (by rw [pow_succ 3 (2*m+1)];omega)
    omega
  have hs : (M-3^(2*m+1))/2=(3^m+u)^2 := by
    unfold M
    rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have hu0 : Nat.sqrt ((3^m+u)^2)-3^m=u := by rw [sq,Nat.sqrt_eq,Nat.add_sub_cancel_left]
  specialize h3 v y
  dsimp only at h3
  rw [show (2*y^2+1)/3^(2*v)=M from hq,hl,hs,hu0] at h3
  exact h3 (by omega) hsize.1 hsize.2 hr hn' hm' hv hv1 hp' hupp.1 hupp.2 rfl rfl hu hu' hu2 hu4 hb hd

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402459_R3_H1_R1.H2 := by
  intro h1 h2 h3 n v u y d e T m w hn _ hv hlow hu hu' hu2 hu4 hb hd _ _ _ _ _ _ _ _ _ _ _ _ he
  have h0 : (3:ℕ)^n=3^v*3^m := by rw [←pow_add,show v+m=n by unfold m;omega]
  have hq : 2*y^2+1=3^(2*v)*(2*(3^m+u)^2+3^(2*m+1)) := by
    unfold T w at he
    rw [he,h0,pow_succ' 3 (2*m),mul_comm 2 v,pow_mul 3 v 2,mul_comm 2 m,pow_mul 3 m 2];ring
  exact survivor h1 h2 h3 (by unfold m;omega) (by unfold m;omega)
    hu hu' hu2 hu4 hb hd hq

end OMA.R_oeis_a402459_R3_H1_R1_H2_R2
