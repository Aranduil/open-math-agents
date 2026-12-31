import OMAStatements.S_mse_3206134

/-!
# Inverting a progression from three opposite-term products

For length m+6 the three outer pairs have products u, v, w. Their two
successive gaps are (m+4)d² and (m+2)d². Thus a divisor triple determines
the step, length, and first term without guessing any of them. Removing
the six recovered factors leaves the interior progression. At length six
the three pairs account for the entire candidate palindrome.
-/
namespace OMA.R_mse_3206134_R3
open Finset OMA.S_mse_3206134

theorem pair_recovery (m a d : ℕ) (hd : 0<d) :
    let u := a*(a+(m+5)*d)
    let v := (a+d)*(a+(m+4)*d)
    let w := (a+2*d)*(a+(m+3)*d)
    let step := Nat.sqrt (((v-u)-(w-v))/2)
    let len := (v-u)/step^2-4
    let span := (len+5)*step
    step=d ∧ len=m ∧ (Nat.sqrt (span^2+4*u)-span)/2=a := by
  dsimp only
  let u := a*(a+(m+5)*d)
  let v := (a+d)*(a+(m+4)*d)
  let w := (a+2*d)*(a+(m+3)*d)
  have hv : v=u+(m+4)*d^2 := by dsimp [u,v]; ring
  have hw : w=v+(m+2)*d^2 := by dsimp [v,w]; ring
  have hvu : v-u=(m+4)*d^2 := by omega
  have hwv : w-v=(m+2)*d^2 := by omega
  have hgap : (v-u)-(w-v) = 2*d^2 := by
    rw [hvu,hwv,show (m+4)*d^2=(m+2)*d^2+2*d^2 by ring,Nat.add_sub_cancel_left]
  have hs : Nat.sqrt (((v-u)-(w-v))/2)=d := by
    rw [hgap,Nat.mul_div_cancel_left _ (by decide),Nat.sqrt_eq']
  have hm : (v-u)/d^2-4=m := by
    rw [hvu,Nat.mul_div_cancel _ (by positivity)]; omega
  let step := Nat.sqrt (((v-u)-(w-v))/2)
  let lengthOffset (s : ℕ) := (v-u)/s^2-4
  let start (l s : ℕ) := (Nat.sqrt (((l+5)*s)^2+4*u)-(l+5)*s)/2
  change step=d at hs
  change lengthOffset d=m at hm
  change step=d ∧ lengthOffset step=m ∧ start (lengthOffset step) step=a
  rw [hs,hm]
  refine ⟨rfl,rfl,?_⟩
  dsimp only [start]
  rw [show ((m+5)*d)^2+4*u=(2*a+(m+5)*d)^2 by dsimp [u]; ring,
    Nat.sqrt_eq',Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem peel (m a d : ℕ) :
    (∏ i ∈ range (m+6), (a+i*d)) =
      (a*(a+(m+5)*d))*((a+d)*(a+(m+4)*d))*((a+2*d)*(a+(m+3)*d))*
        (∏ i ∈ range m, (a+3*d+i*d)) := by
  rw [show m+6=3+(m+3) by omega,prod_range_add]
  simp only [prod_range_succ,prod_range_zero]
  have he : (∏ i ∈ range m, (a+(3+i)*d)) = ∏ i ∈ range m,(a+3*d+i*d) := by
    apply prod_congr rfl; intro i _; ring
  rw [he]; ring

/-- Length six: can a palindrome be exhausted by a consistent divisor triple? -/
def H1 : Prop := ∀ P : ℕ, 0<P → IsPalindrome P →
  ∀ u ∈ P.divisors, ∀ v ∈ (P/u).divisors, ∀ w ∈ (P/u/v).divisors,
    let d := Nat.sqrt (((v-u)-(w-v))/2)
    let m := (v-u)/d^2-4
    let span := (m+5)*d
    let a := (Nat.sqrt (span^2+4*u)-span)/2
    0 < d → 0 < a → v=u+(m+4)*d^2 → w=v+(m+2)*d^2 → u=a*(a+span) →
    m=0 → P ≠ u*v*w

/-- Longer progressions: no remaining quotient matches the recovered interior. -/
def H2 : Prop := ∀ P : ℕ, 0<P → IsPalindrome P →
  ∀ u ∈ P.divisors, ∀ v ∈ (P/u).divisors, ∀ w ∈ (P/u/v).divisors,
    let d := Nat.sqrt (((v-u)-(w-v))/2)
    let m := (v-u)/d^2-4
    let span := (m+5)*d
    let a := (Nat.sqrt (span^2+4*u)-span)/2
    0 < d → 0 < a → v=u+(m+4)*d^2 → w=v+(m+2)*d^2 → u=a*(a+span) →
    0 < m → P/(u*v*w) ≠ ∏ i ∈ range m, (a+3*d+i*d)

theorem main : H1 → H2 → type_of% @OMA.S_mse_3206134.main := by
  intro h1 h2 n a d hn ha hd hpal
  obtain ⟨m,rfl⟩ : ∃ m,n=m+6 := ⟨n-6,by omega⟩
  let u := a*(a+(m+5)*d)
  let v := (a+d)*(a+(m+4)*d)
  let w := (a+2*d)*(a+(m+3)*d)
  let R := ∏ i ∈ range m, (a+3*d+i*d)
  let P := ∏ i ∈ range (m+6), (a+i*d)
  have hu : 0<u := by dsimp [u]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hw : 0<w := by dsimp [w]; positivity
  have hr : 0<R := prod_pos fun i _ => by omega
  have hp : P=u*v*w*R := peel m a d
  have hp0 : 0<P := hp ▸ by positivity
  have hpu : P/u=v*(w*R) := by rw [hp,show u*v*w*R=u*(v*(w*R)) by ring,Nat.mul_div_cancel_left _ hu]
  have hpuv : P/u/v=w*R := by rw [hpu,Nat.mul_div_cancel_left _ hv]
  have du : u ∈ P.divisors := Nat.mem_divisors.mpr ⟨⟨v*(w*R),by rw [hp]; ring⟩,by omega⟩
  have dv : v ∈ (P/u).divisors := Nat.mem_divisors.mpr ⟨⟨w*R,hpu⟩,by rw [hpu]; positivity⟩
  have dw : w ∈ (P/u/v).divisors := Nat.mem_divisors.mpr ⟨⟨R,hpuv⟩,by rw [hpuv]; positivity⟩
  obtain ⟨hs,hm,ha'⟩ := pair_recovery m a d hd
  let step := Nat.sqrt (((v-u)-(w-v))/2)
  let len := (v-u)/step^2-4
  let span := (len+5)*step
  let first := (Nat.sqrt (span^2+4*u)-span)/2
  change step=d at hs
  change len=m at hm
  change first=a at ha'
  have e1 : v=u+(m+4)*d^2 := by dsimp [v,u]; ring
  have e2 : w=v+(m+2)*d^2 := by dsimp [v,w]; ring
  by_cases hz : m=0
  · have h := h1 P hp0 hpal u du v dv w dw
    change 0 < step → 0 < first → v=u+(len+4)*step^2 → w=v+(len+2)*step^2 →
      u=first*(first+(len+5)*step) → len=0 → P ≠ u*v*w at h
    rw [hs,hm,ha'] at h
    apply h hd ha e1 e2 rfl hz
    rw [hp,show R=1 by simp [R,hz],mul_one]
  · have h := h2 P hp0 hpal u du v dv w dw
    change 0 < step → 0 < first → v=u+(len+4)*step^2 → w=v+(len+2)*step^2 →
      u=first*(first+(len+5)*step) → 0 < len →
      P/(u*v*w) ≠ ∏ i ∈ range len, (first+3*step+i*step) at h
    rw [hs,hm,ha'] at h
    apply h hd ha e1 e2 rfl (by omega)
    rw [hp,Nat.mul_div_cancel_left _ (by positivity)]

end OMA.R_mse_3206134_R3
