import Mathlib
import Zeta11Tail

/-! Exact modular witnesses and a finite denominator certificate for ζ(11).
The companion file Zeta11Tail.lean proves the analytic error bound. -/
namespace ZetaElevenWitness
open Finset ZetaElevenTail

structure State where
  binom : ℕ
  fourthSum : ℚ
  eighthSum : ℚ
  total : ℚ

def next (j : ℕ) (s : State) : State :=
  let k := j+1
  let c := 2*(2*j+1)*s.binom / k
  let v : ℚ := 1/(k:ℚ)^4
  let a := s.fourthSum
  let b := s.eighthSum
  let term := 5 * (-1:ℚ)^(k+1)/(2*(k:ℚ)^3*c) * (v^2+5*v*a+(25*a^2-15*b)/2)
  ⟨c, a+v, b+1/(k:ℚ)^8, s.total+term⟩

def fast : ℕ → State
  | 0 => ⟨1,0,0,0⟩
  | j+1 => next j (fast j)

lemma fast_spec (j : ℕ) :
    (fast j).binom = j.centralBinom ∧
    (fast j).fourthSum = ∑ i ∈ Icc 1 j, 1/(i:ℚ)^4 ∧
    (fast j).eighthSum = ∑ i ∈ Icc 1 j, 1/(i:ℚ)^8 ∧
    (fast j).total = ∑ i ∈ Icc 1 j, rationalTerm i := by
  induction j with
  | zero => simp [fast, Nat.centralBinom]
  | succ j ih =>
    obtain ⟨hc,ha,hb,hs⟩ := ih
    have hc' : 2*(2*j+1)*j.centralBinom/(j+1) = (j+1).centralBinom := by
      rw [← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (by omega)]
    simp only [fast, next, hc, ha, hb, hs, hc', sum_Icc_succ_top (show 1 ≤ j+1 by omega)]
    simp [rationalTerm, Nat.centralBinom_eq_two_mul_choose]

theorem fast_truncation (n : ℕ) : (fast (2*n)).total = rationalTruncation n :=
  (fast_spec (2*n)).2.2.2

/-- A rational, kernel-evaluable certificate. The last contribution is the
maximum possible q-scaled analytic error for the specified index. -/
def certificate (n q b B : ℕ) : Bool :=
  let u := (q:ℚ) * (fast (2*n)).total - b
  decide (0 ≤ u ∧ (u + (q:ℚ)/(4*16^n))*B < 1)

lemma certificate_bounds {n q b B : ℕ} (h : certificate n q b B = true) :
    0 ≤ (q:ℚ)*rationalTruncation n-b ∧
    ((q:ℚ)*rationalTruncation n-b + (q:ℚ)/(4*16^n))*B < 1 := by
  simpa [certificate, fast_truncation] using h

/-- Every passed interval certificate rules out all rational representations
whose reduced denominators are at most B. -/
theorem denominator_from_certificate {n q b B : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (hcert : certificate n q b B = true) (r : ℚ) (hr : riemannZeta 11 = (r:ℂ)) :
    B < r.den := by
  have hx : seriesValue = (r:ℝ) := Complex.ofReal_injective
    (zeta_eleven_equals_series.symm.trans (hr.trans (Complex.ofReal_ratCast r).symm))
  obtain ⟨hl,hu⟩ := rational_even_tail hn
  rw [hx] at hl hu
  obtain ⟨h0,h1⟩ := certificate_bounds hcert
  have h0' : 0 ≤ (q:ℝ)*(rationalTruncation n:ℝ)-b := by exact_mod_cast h0
  have h1' : ((q:ℝ)*(rationalTruncation n:ℝ)-b + (q:ℝ)/(4*16^n))*B < 1 := by
    have ht := (Rat.cast_lt (K:=ℝ)).mpr h1
    push_cast at ht
    exact ht
  let e := (q:ℝ)*(r:ℝ)-b
  have hep : 0 < e := by
    dsimp [e]
    linarith [mul_pos (show (0:ℝ)<q by exact_mod_cast hq) hl]
  have heu : e ≤ (q:ℝ)*(rationalTruncation n:ℝ)-b + (q:ℝ)/(4*16^n) := by
    have htail := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) q)
    rw [div_pow, one_pow] at htail
    dsimp [e]
    calc
      _ = (q:ℝ)*(rationalTruncation n:ℝ)-b + q*((r:ℝ)-(rationalTruncation n:ℝ)) := by ring
      _ ≤ _ := by
        apply add_le_add_right
        apply htail.trans_eq
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  let z : ℤ := (q:ℤ)*r.num - b*r.den
  have hz : (z:ℝ) = e*r.den := by
    dsimp [z,e]
    push_cast
    have hmul : (r:ℝ)*r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    rw [sub_mul,mul_assoc,hmul]
  by_contra! hle
  have hez : (0:ℝ)<z := by rw [hz]; exact mul_pos hep (by exact_mod_cast r.den_pos)
  have hez' : (z:ℝ)<1 := by
    rw [hz]
    apply lt_of_le_of_lt _ h1'
    exact mul_le_mul heu (by exact_mod_cast hle) (by positivity) (hep.le.trans heu)
  have hi : (0:ℤ)<z := by exact_mod_cast hez
  have hi' : z<1 := by exact_mod_cast hez'
  omega

end ZetaElevenWitness



namespace ZetaElevenWitness
def multiplier : ℕ := 3113662166653245093728558415412384212891390330148360951792485277396800120101034992034375202266698399104126231053505472611465866615707930329445884222424998465164463046035289647196323363020984804896781318791182401152464076186365654357561901574892938305193176308413747034652006638761168462439188631431061971367
def nearInteger : ℕ := 3115200903013083048550185203647988359266496474226194657703880766440521184905417944130904349746496739424052227203629530724722873179004765180681560805182910739079939847804390291056341946091100704979585067986395508735914586318584746423855079185791888231901444798858427172307106079806454192296622745530246780121
def index : ℕ := 512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certificate : certificate index multiplier nearInteger (4^index) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem certified_denominator (r : ℚ) (hr : riemannZeta 11 = (r:ℂ)) :
    2^1024 < r.den := by
  have he : 4^index = (2:ℕ)^1024 := by decide +kernel
  rw [← he]
  exact denominator_from_certificate (by decide : 3 ≤ index) (by decide : 0 < multiplier) checked_certificate r hr


/- The arithmetic condition used in H2 is satisfied at n=512. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_modular_witness :
    ∃ q : ℕ, 2^index ≤ q ∧ q ≤ 4^index ∧
      (2:ℤ)^index * (((q:ℤ) * (ZetaElevenTail.rationalTruncation index).num) %
        ((ZetaElevenTail.rationalTruncation index).den:ℤ)) <
        ((ZetaElevenTail.rationalTruncation index).den:ℤ) := by
  refine ⟨multiplier, by decide +kernel, by decide +kernel, ?_⟩
  rw [← fast_truncation]
  decide +kernel

end ZetaElevenWitness

