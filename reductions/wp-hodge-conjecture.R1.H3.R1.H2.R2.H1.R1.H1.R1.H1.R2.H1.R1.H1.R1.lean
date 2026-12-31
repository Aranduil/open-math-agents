import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moment criterion for projective sampling

By @William7743. The projective problem is due to @Hennyrick,
the original split to @AnilAlapati, and the upper branch to @jimmyvosika.

The geometric premise H1 is open. At a given radius, it asks for
one finite sample that works at all centers. The sample is independent
of every test function except for the initial detecting panel. Its
conditions on conductances and increments involve real rational
expressions and first and second complex moments. It has no Green
function, signed source, logarithm, or Taylor remainder. A lower
mass bound at just the selected radius replaces the unit source.

H2 asks for a one-dimensional barrier with two supporting inequalities.
The first is global. The second is local and uses a logarithmic
increment. The intended positive slope magnitude is proportional to
the reciprocal of (1-x)*(x+e)^k on the inner interval. The source is
constructed below by charging a constant multiple of the mass at the
chosen scale and subtracting the common row error budget.

H3 is the uniform second-order Taylor estimate on a compact ball.
We apply it after taking an upper bound for the finite family of
jets. The family changes the mesh size but does not enter H1.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X d k α → period α c = 0) →
  ∃ M : ℝ, 1 ≤ M ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ η : ℝ, 0 < η ∧
  ∀ e : ℝ, 0 < e → e ≤ 1/4 →
  ∀ h : ℝ, 0 < h → h ≤ 1/16 →
  ∃ (N : ℕ) (z : Fin N → E) (w : Fin N → ℝ),
    (∀ i, (∑ a, z i a * star (z i a)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
    ∀ i,
    let b := fun j => ∑ a, star (z i a) * z j a
    let s := fun j => max (1-‖b j‖^2) (‖(b j)⁻¹ • z j - z i‖^2/2)
    let u := fun j => (b j)⁻¹ • z j
    e^k ≤ M * (∑ j with s j ≤ e, w j) ∧
    ∃ (A : Fin N → Fin N → ℝ) (r : Fin N → ℝ),
      (∀ j, w j ≤ r j) ∧ (∑ j, r j) ≤ 1 ∧
      (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      ∀ j, s j ≤ 1/2 →
        ‖u j‖ ≤ 2 ∧
        (∀ y, A j y ≠ 0 → |s y - s j| ≤ h ∧ ‖u y - u j‖ ≤ h) ∧
        ((k:ℝ) - ((k:ℝ)+1) * s j) * w j - h*r j ≤ (∑ y, A j y * (s y - s j)) ∧
        (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * w j ∧
        (∑ y, A j y * ((s y - s j)/(1-s j) +
          (s y - s j)^2/(2*(1-s j)*(1-s j-h)))) ≤ (k:ℝ)*w j + h*r j ∧
        (∑ y, A j y * ‖u y - u j‖^2) ≤ M * r j ∧
        ∀ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ),
          ‖∑ y, (A j y : ℂ) * (L (u y - u j) +
               Q (u y - u j) (u y - u j))‖ ≤ h*r j*(‖L‖+‖Q‖)

/-- One-variable flux barrier, independent of the graph and ambient variety. -/
def H2 : Prop :=
  ∀ (k : ℕ) (M : ℝ), 2 ≤ k → 1 ≤ M →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ e : ℝ, 0 < e → e ≤ 1/4 →
  ∃ δ : ℝ, 0 < δ ∧
  ∃ G d P Q : ℝ → ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 →
    (∀ y : ℝ, 0 ≤ y → G x - d x * (y-x) ≤ G y) ∧
    0 ≤ d x ∧ d x * x^k ≤ C ∧
    0 ≤ P x ∧ 0 ≤ Q x ∧ (P x + Q x)*δ ≤ 1 ∧
    (if x ≤ e then 2*M/e^k else 0) ≤
      P x * ((k:ℝ) - ((k:ℝ)+1) * x) - Q x * (k:ℝ) ∧
    ∀ h y : ℝ, 0 < h → h ≤ 1/16 → h ≤ δ → 0 ≤ y → |y-x| ≤ h →
      Real.log (1-x) - Real.log (1-y) ≤
        (y-x)/(1-x) + (y-x)^2/(2*(1-x)*(1-x-h)) ∧
      G y - G x ≤ -P x * (y-x) + Q x * (Real.log (1-x) - Real.log (1-y))

/-- A uniform quadratic expansion. The permitted increment radius can
depend on the desired error, but the bound on the two jets cannot. -/
def H3 : Prop :=
  ∀ n : ℕ, let E := Fin (n+1) → ℂ
  ∀ P : E → ℂ, Differentiable ℂ P →
  ∃ B : ℝ, 1 ≤ B ∧ ∀ a : ℝ, 0 < a →
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ ≤ 2 →
    ‖P x‖ ≤ B ∧
    ∃ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ), ‖L‖+‖Q‖ ≤ B ∧
      ∀ y : E, ‖y-x‖ ≤ δ →
        ‖P y - P x - (L (y-x) + Q (y-x) (y-x))‖ ≤ a*‖y-x‖^2

lemma square_tangent (x y : ℂ) :
    2 * (star x * (y-x)).re ≤ ‖y‖^2 - ‖x‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  nlinarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]

lemma square_average {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (y : Fin N → ℂ) (x : ℂ) :
    -(2 * ‖x‖ * ‖∑ i, (w i : ℂ) * (y i - x)‖) ≤
      ∑ i, w i * (‖y i‖^2 - ‖x‖^2) := by
  let d := ∑ i, (w i : ℂ) * (y i - x)
  have lo := (abs_le.mp (Complex.abs_re_le_norm (star x * d))).1
  rw [norm_mul, norm_star] at lo
  calc
    -(2 * ‖x‖ * ‖d‖) ≤ 2 * (star x * d).re := by linarith
    _ = ∑ i, w i * (2 * (star x * (y i - x)).re) := by
      dsimp [d]
      rw [mul_sum, Complex.re_sum, mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm _ (w i : ℂ), Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (square_tangent _ _) (hw i)

lemma jet_error {n N : ℕ} {a h r M : ℝ} (ha : 0 ≤ a)
    (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : Fin N → (Fin (n+1) → ℂ)) (x : Fin (n+1) → ℂ)
    (energy : (∑ i, w i * ‖u i - x‖^2) ≤ M*r)
    (P : (Fin (n+1) → ℂ) → ℂ)
    (L : (Fin (n+1) → ℂ) →L[ℂ] ℂ)
    (Q : (Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ) →L[ℂ] ℂ)
    (moment : ‖∑ i, (w i : ℂ) *
      (L (u i - x) + Q (u i - x) (u i - x))‖ ≤ h*r*(‖L‖+‖Q‖))
    (approx : ∀ i, w i ≠ 0 →
      ‖P (u i) - P x - (L (u i - x) + Q (u i - x) (u i - x))‖ ≤ a*‖u i-x‖^2) :
    ‖∑ i, (w i : ℂ) * (P (u i) - P x)‖ ≤ a*(M*r) + h*r*(‖L‖+‖Q‖) := by
  let T := fun i => L (u i - x) + Q (u i - x) (u i - x)
  let d := ∑ i, (w i : ℂ) * (P (u i) - P x)
  let t := ∑ i, (w i : ℂ) * T i
  have rem : ‖d-t‖ ≤ a*(M*r) := by
    dsimp only [d,t]
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left energy ha)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h0 : w i = 0
    · simp [h0]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
    exact (mul_le_mul_of_nonneg_left (approx i h0) (hw i)).trans_eq (by ring)
  calc
    ‖d‖ = ‖d-t+t‖ := by rw [sub_add_cancel]
    _ ≤ ‖d-t‖ + ‖t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add rem moment

lemma panel_jets (jets : H3) (n : ℕ)
    (F : Finset ((Fin (n+1) → ℂ) → ℂ)) :
    let E := Fin (n+1) → ℂ
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : ℝ, 0 < a →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ P ∈ F, Differentiable ℂ P → ∀ x : E, ‖x‖ ≤ 2 →
      ‖P x‖ ≤ B ∧
      ∃ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ), ‖L‖+‖Q‖ ≤ B ∧
        ∀ y : E, ‖y-x‖ ≤ δ →
          ‖P y - P x - (L (y-x) + Q (y-x) (y-x))‖ ≤ a*‖y-x‖^2 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, le_rfl, fun _ _ => ⟨1, one_pos, fun _ h => (notMem_empty _ h).elim⟩⟩
  | @insert P F _ ih =>
    obtain ⟨B,b1,hb⟩ := ih
    by_cases hp : Differentiable ℂ P
    · obtain ⟨C,c1,hc⟩ := jets n P hp
      refine ⟨max B C, b1.trans (le_max_left _ _), fun a ha => ?_⟩
      obtain ⟨d,hd,jb⟩ := hb a ha
      obtain ⟨t,ht,jc⟩ := hc a ha
      refine ⟨min d t, lt_min hd ht, ?_⟩
      intro p hmem dp x hx
      rcases mem_insert.mp hmem with rfl | hm
      · obtain ⟨bu,L,Q,bq,rq⟩ := jc x hx
        exact ⟨bu.trans (le_max_right _ _),L,Q,bq.trans (le_max_right _ _),
          fun y hy => rq y (hy.trans (min_le_right _ _))⟩
      · obtain ⟨bu,L,Q,bq,rq⟩ := jb p hm dp x hx
        exact ⟨bu.trans (le_max_left _ _),L,Q,bq.trans (le_max_left _ _),
          fun y hy => rq y (hy.trans (min_le_left _ _))⟩
    · refine ⟨B,b1,fun a ha => ?_⟩
      obtain ⟨d,hd,jb⟩ := hb a ha
      refine ⟨d,hd,?_⟩
      intro p hm dp
      rcases mem_insert.mp hm with rfl | h
      · exact (hp dp).elim
      · exact jb p h dp

lemma entire_test {n N : ℕ} {e B M h a r δ : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (ha : 0 < a) (hr : 0 ≤ r)
    (_hh : 0 < h) (ha' : 2*B*a*(M+B) = e) (hh' : h ≤ a) (hδ : h ≤ δ)
    (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : Fin N → (Fin (n+1) → ℂ)) (x : Fin (n+1) → ℂ)
    (hj : ∀ i, w i ≠ 0 → ‖u i-x‖ ≤ h)
    (energy : (∑ i, w i * ‖u i-x‖^2) ≤ M*r)
    (mom : ∀ (L : (Fin (n+1) → ℂ) →L[ℂ] ℂ)
      (Q : (Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ) →L[ℂ] ℂ),
      ‖∑ i, (w i : ℂ) * (L (u i-x) + Q (u i-x) (u i-x))‖ ≤ h*r*(‖L‖+‖Q‖))
    (P : (Fin (n+1) → ℂ) → ℂ)
    (jet : ‖P x‖ ≤ B ∧
      ∃ (L : (Fin (n+1) → ℂ) →L[ℂ] ℂ)
        (Q : (Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ) →L[ℂ] ℂ),
        ‖L‖+‖Q‖ ≤ B ∧ ∀ y, ‖y-x‖ ≤ δ →
          ‖P y - P x - (L (y-x) + Q (y-x) (y-x))‖ ≤ a*‖y-x‖^2) :
    ‖P x‖^2 ≤ B^2 ∧ -e*r ≤ ∑ i, w i * (‖P (u i)‖^2 - ‖P x‖^2) := by
  obtain ⟨px,L,Q,hq,approx⟩ := jet
  have low := jet_error ha.le w hw u x energy P L Q (mom L Q)
    (fun i hne => approx (u i) ((hj i hne).trans hδ))
  have hB' : 0 < B := lt_of_lt_of_le one_pos hB
  have hm0 : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) px _, ?_⟩
  apply le_trans _ (square_average w hw (fun i => P (u i)) (P x))
  rw [neg_mul, neg_le_neg_iff]
  calc
    _ ≤ 2*B*(a*(M*r) + h*r*(‖L‖+‖Q‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left px (by norm_num)) low (norm_nonneg _) (by positivity)
    _ ≤ 2*B*(a*(M*r) + a*r*B) := by gcongr
    _ = e*r := by rw [← ha']; ring

lemma row_barrier {N : ℕ} {x k w r h δ P Q coeff : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hs : h ≤ δ)
    (small : (P+Q)*δ ≤ 1)
    (gain : coeff ≤ P*(k-(k+1)*x)-Q*k)
    (A s : Fin N → ℝ) (pos : ∀ y, 0 ≤ A y)
    (drift : (k-(k+1)*x)*w-h*r ≤ ∑ y, A y * (s y-x))
    (angle : (∑ y, A y * (Real.log (1-x)-Real.log (1-s y))) ≤ k*w+h*r)
    (G : ℝ → ℝ)
    (localBound : ∀ y, A y ≠ 0 → G (s y) - G x ≤
      -P*(s y-x) + Q*(Real.log (1-x)-Real.log (1-s y))) :
    (∑ y, A y * (G (s y) - G x)) ≤ -(coeff*w-r) := by
  have small' := (mul_le_mul_of_nonneg_left hs (add_nonneg hp hq)).trans small
  calc
    _ ≤ ∑ y, A y * (-P*(s y-x) + Q*(Real.log (1-x)-Real.log (1-s y))) := by
      apply sum_le_sum
      intro y _
      by_cases hz : A y = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (localBound y hz) (pos y)
    _ = -P*(∑ y, A y * (s y-x)) +
          Q*(∑ y, A y * (Real.log (1-x)-Real.log (1-s y))) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun y _ => by ring)
    _ ≤ -P*((k-(k+1)*x)*w-h*r) + Q*(k*w+h*r) :=
      add_le_add (mul_le_mul_of_nonpos_left drift (neg_nonpos.mpr hp))
        (mul_le_mul_of_nonneg_left angle hq)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right gain hw,
        mul_le_mul_of_nonneg_right small' hr]

lemma source_total {N k : ℕ} (s w r : Fin N → ℝ) {e M : ℝ} (pe : 0 < e)
    (mass : e^k ≤ M * (∑ j with s j ≤ e, w j)) (hr : ∑ j, r j ≤ 1) :
    1 ≤ ∑ j, ((if s j ≤ e then 2*M/e^k else 0)*w j - r j) := by
  rw [sum_sub_distrib]
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  have hm : 2 ≤ 2*M/e^k * (∑ j with s j ≤ e, w j) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos pe k)]
    linarith only [mass]
  linarith only [hm,hr]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro geom barrier taylor n d X hX k hd hk c hc hsm hcy hoff
  obtain ⟨M,hM,cover⟩ := geom n d X hX k hd hk c hc hsm hcy hoff
  obtain ⟨C,hC,cut⟩ := barrier k M (by omega) hM
  refine ⟨C,hC,?_⟩
  intro F hF
  obtain ⟨η,hη,draw⟩ := cover F hF
  refine ⟨η,hη,?_⟩
  intro Fp
  obtain ⟨B,hB,supply⟩ := panel_jets taylor n Fp
  have b0 : 0 < B := lt_of_lt_of_le one_pos hB
  have m0 : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨B^2,by nlinarith,?_⟩
  intro e pe he
  let a := e/(2*B*(M+B))
  have pa : 0 < a := by dsimp [a]; positivity
  have ea : 2*B*a*(M+B)=e := by
    dsimp [a]
    field_simp
  obtain ⟨t,pt,expansion⟩ := supply a pa
  obtain ⟨δ,pδ,G,D,P,Q,radial⟩ := cut e pe he
  let h := min (min t a) (min (min e δ) (1/16))
  have ph : 0 < h := lt_min (lt_min pt pa) (lt_min (lt_min pe pδ) (by norm_num))
  have h1 : h ≤ min t a := min_le_left _ _
  have h2 : h ≤ min (min e δ) (1/16) := min_le_right _ _
  have sh : h ≤ 1/16 := h2.trans (min_le_right _ _)
  have eh : h ≤ e := h2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have dh : h ≤ δ := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨N,z,w,hz,hdet,hw,ws,all⟩ := draw e pe he h ph sh
  refine ⟨N,z,w,hz,hdet,hw,ws,?_⟩
  intro i
  let b := fun j => ∑ l, star (z i l) * z j l
  let u := fun j => (b j)⁻¹ • z j
  let s := fun j => max (1-‖b j‖^2) (‖u j - z i‖^2/2)
  have ps (j : Fin N) : 0 ≤ s j := le_trans (by positivity) (le_max_right _ _)
  obtain ⟨mass,A,r,wr,rs,nn,sym,rows⟩ := all i
  have pr (j : Fin N) : 0 ≤ r j := (hw j).trans (wr j)
  let f := fun j => (if s j ≤ e then 2*M/e^k else 0)*w j-r j
  have ang (j : Fin N) (tj : s j ≤ 1/2) :
      (∑ y, A j y * (Real.log (1-s j)-Real.log (1-s y))) ≤ (k:ℝ)*w j+h*r j := by
    obtain ⟨_,jump,_,_,angle,_⟩ := rows j tj
    obtain ⟨_,_,_,_,_,_,_,localB⟩ := radial (s j) (ps j) tj
    apply le_trans _ angle
    apply sum_le_sum
    intro y _
    by_cases hy : A j y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left
      (localB h (s y) ph sh dh (ps y) (jump y hy).1).1 (nn j y)
  refine ⟨A,fun j => G (s j),fun j => D (s j),f,r,wr,rs,nn,sym,?_,?_,
    source_total s w r pe mass rs,?_,?_,?_,?_,?_⟩
  · intro j y hne hj
    exact (le_abs_self _).trans (((rows j hj).2.1 y hne).1.trans eh)
  · intro j hj
    obtain ⟨_,_,low,up,_⟩ := rows j hj
    have et := mul_le_mul_of_nonneg_right eh (pr j)
    exact ⟨(sub_le_sub_left et _).trans low, up, (ang j hj).trans (add_le_add le_rfl et)⟩
  · intro j hj
    dsimp [f]
    rw [if_neg (not_le.mpr hj),zero_mul,zero_sub]
    exact neg_nonpos.mpr (pr j)
  · intro j hj y
    exact (radial (s j) (ps j) hj).1 (s y) (ps y)
  · intro j _ hj
    have hh := radial (s j) (ps j) hj
    exact ⟨hh.2.1,hh.2.2.1⟩
  · intro j hj
    obtain ⟨_,jump,low,_⟩ := rows j hj
    obtain ⟨_,_,_,hp,hq,small,gain,lb⟩ := radial (s j) (ps j) hj
    exact row_barrier (hw j) (pr j) hp hq dh small gain (A j) s (nn j) low
      (ang j hj) G (fun y hy => (lb h (s y) ph sh dh (ps y) (jump y hy).1).2)
  · intro R hR dR _ j hj
    obtain ⟨ux,jump,_,_,_,energy,moment⟩ := rows j hj
    exact entire_test hB hM pa (pr j) ph ea (h1.trans (min_le_right _ _))
      (h1.trans (min_le_left _ _)) (A j) (nn j) u (u j)
      (fun y hy => (jump y hy).2) energy moment R (expansion R hR dR (u j) ux)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
