import OMAStatements.S_mo_489001

noncomputable section
open OMA.S_mo_489001 CongruenceSubgroup Filter Complex
open scoped Topology Real
namespace CubicPeriods


private lemma prim3 : IsPrimitiveRoot omegaCM 3 := by
  simpa [omegaCM] using isPrimitiveRoot_exp 3 (by decide)

private lemma cube : omegaCM ^ 3 = 1 := prim3.pow_eq_one

private lemma cyc {t : ℂ} (ht : t ^ 3 = 1) (hne : t ≠ 1) :
    t^2 + t + 1 = 0 := by
  apply (mul_eq_zero.mp (show (t - 1) * (t^2 + t + 1) = 0 by
    linear_combination ht)).resolve_left (sub_ne_zero.mpr hne)

private lemma wne : omegaCM ≠ 1 := prim3.ne_one (by decide)
private lemma quad : omegaCM ^ 2 + omegaCM + 1 = 0 := cyc cube wne

private lemma choices {t : ℂ} (ht : t ^ 3 = 1) :
    t = 1 ∨ t = omegaCM ∨ t = omegaCM^2 := by
  by_cases h : t = 1
  · exact Or.inl h
  right
  have eq : (t - omegaCM) * (t - omegaCM^2) = 0 := by
    linear_combination cyc ht h - t * quad + cube
  simpa only [mul_eq_zero, sub_eq_zero] using eq

private lemma imul {M : AddSubgroup ℂ} {z : ℂ} (hz : z ∈ M) (k : ℤ) :
    (k : ℂ) * z ∈ M := by simpa only [zsmul_eq_mul] using M.zsmul_mem hz k

private lemma rot {M : AddSubgroup ℂ} (hw : ∀ z ∈ M, omegaCM * z ∈ M)
    {z : ℂ} (hz : z ∈ M) {t : ℂ} (ht : t^3 = 1) : t*z ∈ M := by
  rcases choices ht with rfl|rfl|rfl
  · simpa
  · exact hw _ hz
  · rw [sq, mul_assoc]
    exact hw _ (hw _ hz)

private lemma kill {M : AddSubgroup ℂ} (hw : ∀ z ∈ M, omegaCM * z ∈ M)
    {z : ℂ} (hz : (1-omegaCM)*z ∈ M) : 3*z ∈ M := by
  convert M.sub_mem hz (rot hw hz (show (omegaCM^2)^3 = 1 by rw [← pow_mul, mul_comm,
    pow_mul, cube, one_pow])) using 1
  linear_combination z * quad - z * cube

private lemma kill_mod {M : AddSubgroup ℂ} {z : ℂ} {n : ℤ}
    (h3 : 3*z ∈ M) (hn : (n:ℂ)*z ∈ M) (hc : n%3 ≠ 0) : z ∈ M := by
  have hd : (n%3:ℤ) = 1 ∨ (n%3:ℤ) = 2 := by omega
  have hr : ((n%3:ℤ):ℂ) * z ∈ M := by
    have he : n%3 = n - n/3*3 := by omega
    rw [he]
    push_cast
    rw [sub_mul, mul_assoc]
    exact M.sub_mem hn (imul h3 _)
  rcases hd with h|h
  · simpa [h] using hr
  · rw [h] at hr
    convert M.sub_mem h3 hr using 1
    push_cast
    ring

/-- 在周期商群中，用 1/p 处的惰性 Hecke 关系消去 0 处常数的三次分量。 -/
private lemma eliminate {M : AddSubgroup ℂ} (hw : ∀ z ∈ M, omegaCM * z ∈ M)
    {P C t : ℂ} {q : ℤ} (hq : q%3 = 2)
    (ht : t^3 = 1) (hne : t ≠ 1) (hp : ((q:ℂ)+t)*P ∈ M)
    (hc : (1-omegaCM)*(P-C) ∈ M) :
    ∃ k : ℤ, k % 3 ≠ 0 ∧ (1-omegaCM)*((k:ℂ)*C) ∈ M ∧ 3*((k:ℂ)*C) ∈ M := by
  let u := (q+1)/3
  have hu : q = 3*u-1 := by dsimp [u]; omega
  let k := 3*u^2-3*u+1
  have hk : q^2-q+1 = 3*k := by rw [hu]; unfold k; ring
  have h3 : 3*((k:ℂ)*P) ∈ M := by
    have hm := M.add_mem (imul hp q) (rot hw hp (show (t^2)^3 = 1 by
      rw [← pow_mul, mul_comm, pow_mul, ht, one_pow]))
    have e : (q:ℂ)^2 - q + 1 = 3*k := by exact_mod_cast hk
    convert hm using 1
    linear_combination -P * e - q * P * cyc ht hne - P * ht
  have ht' : (1-t)*((k:ℂ)*P) ∈ M := by
    have e : (q:ℂ) = 3*u-1 := by exact_mod_cast hu
    convert M.sub_mem (imul h3 u) (imul hp k) using 1
    linear_combination (k:ℂ) * P * e
  have hw' : (1-omegaCM)*((k:ℂ)*P) ∈ M := by
    rcases choices ht with h|h|h
    · contradiction
    · exact h ▸ ht'
    · rw [h] at ht'
      convert M.neg_mem (hw _ ht') using 1
      linear_combination - (k:ℂ) * P * cube
  have hc' : (1-omegaCM)*((k:ℂ)*C) ∈ M := by
    convert M.sub_mem hw' (imul hc k) using 1
    ring
  exact ⟨k, by unfold k; omega, hc', kill hw hc'⟩

private lemma at_zero {M : AddSubgroup ℂ} (hw : ∀ z ∈ M, omegaCM * z ∈ M)
    {C t z : ℂ} {l k : ℤ} (hl : l%3 = 2)
    (ht : t^3 = 1) (hz : (1-omegaCM)*z ∈ M)
    (he : (1+(l:ℂ)*t)*C + (l-1)*z ∈ M)
    (hk : k%3 ≠ 0) (hc : (1-omegaCM)*((k:ℂ)*C) ∈ M)
    (h3 : 3*((k:ℂ)*C) ∈ M) : z ∈ M := by
  have h₁ : (1-t)*((k:ℂ)*C) ∈ M := by
    rcases choices ht with rfl|rfl|rfl
    · simp
    · exact hc
    · convert M.add_mem hc (hw _ hc) using 1
      ring
  have h₂ : ((l-1:ℤ):ℂ) * ((k:ℂ)*z) ∈ M := by
    have e : (l:ℂ)+1 = 3*((((l+1)/3:ℤ)):ℂ) := by
      exact_mod_cast (show l+1 = 3*((l+1)/3) by omega)
    convert M.add_mem (M.sub_mem (imul he k) (imul h3 ((l+1)/3))) (imul h₁ l) using 1
    push_cast
    linear_combination - (k:ℂ)*C*e
  apply kill_mod (kill hw hz) _ hk
  apply kill_mod _ h₂ (by omega)
  convert imul (kill hw hz) k using 1
  ring

section chars
variable {p : ℕ} {ρ : ℤ}

private lemma rootquad (h : splitData p ρ) : (ρ:ZMod p)^2 + ρ + 1 = 0 := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (ρ^2+ρ+1) p).mpr
    (Int.dvd_of_emod_eq_zero h.2.2)
  push_cast at he
  exact he

private lemma rootne (h : splitData p ρ) : (ρ:ZMod p) ≠ 1 := by
  intro e
  have hq := rootquad h
  rw [e, one_pow] at hq
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num; linear_combination hq)
  have hp := h.1.two_le
  have hm := h.2.1
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

private lemma rootcub (h : splitData p ρ) : (ρ:ZMod p)^3 = 1 := by
  linear_combination ((ρ:ZMod p)-1) * rootquad h

private lemma charform (p : ℕ) (ρ x : ℤ) : cubicChar p ρ x =
    if (x:ZMod p) = 0 then 0 else if (x:ZMod p)^((p-1)/3) = 1 then 1
    else if (x:ZMod p)^((p-1)/3) = ρ then omegaCM^2 else omegaCM := by
  have e0 : x % (p:ℤ) = 0 ↔ (x:ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have e1 : x^((p-1)/3) % (p:ℤ) = 1 % (p:ℤ) ↔ (x:ZMod p)^((p-1)/3) = 1 := by
    simpa [Int.ModEq] using (ZMod.intCast_eq_intCast_iff (x^((p-1)/3)) 1 p).symm
  have er : x^((p-1)/3) % (p:ℤ) = ρ % (p:ℤ) ↔ (x:ZMod p)^((p-1)/3) = ρ := by
    simpa [Int.ModEq] using (ZMod.intCast_eq_intCast_iff (x^((p-1)/3)) ρ p).symm
  unfold cubicChar
  dsimp only
  by_cases h : p = 1
  · subst p; simp [Subsingleton.elim (x : ZMod 1) 0]
  have : 1 % (p:ℤ) = 1 := by
    by_cases hp : p = 0
    · simp [hp]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  rw [this] at e1
  simp only [e0,e1,er]

private lemma char_congr {x y : ℤ} (e : (x:ZMod p) = y) :
    cubicChar p ρ x = cubicChar p ρ y := by rw [charform, charform, e]

private lemma char_cube {x : ℤ} (e : (x:ZMod p) ≠ 0) :
    cubicChar p ρ x ^ 3 = 1 := by
  rw [charform, if_neg e]
  split_ifs
  · simp
  · rw [← pow_mul, mul_comm, pow_mul, cube, one_pow]
  · exact cube

private lemma char_cases (h : splitData p ρ) {x : ℤ} (hx : (x:ZMod p) ≠ 0) :
    let u := (x:ZMod p)^((p-1)/3)
    (u = 1 ∧ cubicChar p ρ x = 1) ∨ (u = ρ ∧ cubicChar p ρ x = omegaCM^2) ∨
    (u = (ρ:ZMod p)^2 ∧ cubicChar p ρ x = omegaCM) := by
  have : Fact p.Prime := ⟨h.1⟩
  let u := (x:ZMod p)^((p-1)/3)
  have hu : u^3 = 1 := by
    unfold u
    rw [← pow_mul, show (p-1)/3*3 = p-1 by have := h.2.1; omega]
    exact ZMod.pow_card_sub_one_eq_one hx
  rw [charform, if_neg hx]
  by_cases e : u = 1
  · exact .inl ⟨e, if_pos e⟩
  by_cases b : u = ρ
  · exact .inr (.inl ⟨b, by rw [if_neg e, if_pos b]⟩)
  refine .inr (.inr ⟨?_, by rw [if_neg e, if_neg b]⟩)
  have hz : (u-1)*(u-ρ)*(u-(ρ:ZMod p)^2) = 0 := by
    linear_combination hu - (u-1)*u*rootquad h + (u-1)*rootcub h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr b)))

private lemma char_mul (h : splitData p ρ) (x y : ℤ) :
    cubicChar p ρ (x*y) = cubicChar p ρ x * cubicChar p ρ y := by
  have : Fact p.Prime := ⟨h.1⟩
  by_cases hx : (x:ZMod p) = 0
  · simp [charform, hx]
  by_cases hy : (y:ZMod p) = 0
  · simp [charform, hy]
  have a := rootne h
  have b := rootcub h
  have c : (ρ:ZMod p)^2 ≠ 1 := by
    intro e
    apply a
    rw [pow_succ, e, one_mul] at b
    exact b
  have d : (ρ:ZMod p)^2 ≠ ρ := by
    intro e
    apply c
    rw [pow_succ, e, ← sq] at b
    exact b
  rw [charform _ _ (x*y), Int.cast_mul, if_neg (mul_ne_zero hx hy), mul_pow]
  rcases char_cases h hx with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
    rcases char_cases h hy with ⟨g,i⟩|⟨g,i⟩|⟨g,i⟩ <;>
    rw [e,f,g,i] <;>
    simp only [mul_one, one_mul, if_true, if_false, a, c, d, ← pow_succ,
      ← pow_succ', ← sq, b, one_pow, show 2 + 1 = (3 : ℕ) by decide, cube, show ((ρ:ZMod p)^2)^2 = ρ by
        rw [← pow_mul, show 2*2 = 3+1 by decide, pow_succ, b, one_mul],
      show (omegaCM^2)^2 = omegaCM by
        rw [← pow_mul, show 2*2 = 3+1 by decide, pow_succ, cube, one_mul]]

private lemma char_one (h : splitData p ρ) : cubicChar p ρ 1 = 1 := by
  have : Fact p.Prime := ⟨h.1⟩
  simp [charform]

private lemma char_neg (h : splitData p ρ) (x : ℤ) :
    cubicChar p ρ (-x) = cubicChar p ρ x := by
  have : Fact p.Prime := ⟨h.1⟩
  have ht := char_cube (ρ := ρ) (p := p) (x := -1) (by simp)
  have he := char_mul h (-1) (-1)
  rw [neg_mul_neg, one_mul, char_one h, ← sq] at he
  rw [pow_succ, ← he, one_mul] at ht
  rw [← neg_one_mul x, char_mul h, ht, one_mul]

private lemma char_nontrivial (h : splitData p ρ) :
    ∃ a : ℤ, (a : ZMod p) ≠ 0 ∧ cubicChar p ρ a ≠ 1 := by
  have : Fact p.Prime := ⟨h.1⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at hu
  let a : ℤ := (u.val.val : ℕ)
  have ha : (a:ZMod p) = u.val := by simp [a]
  have hn : (a:ZMod p) ≠ 0 := ha ▸ u.ne_zero
  refine ⟨a,hn,?_⟩
  have hc : (a:ZMod p)^((p-1)/3) ≠ 1 := by
    rw [ha]
    intro e
    have hd := orderOf_dvd_of_pow_eq_one (x := u) (n := (p-1)/3) (Units.ext (by simpa using e))
    rw [hu] at hd
    have := h.2.1
    have := h.1.two_le
    have := Nat.le_of_dvd (by omega : 0 < (p-1)/3) hd
    omega
  rw [charform,if_neg hn,if_neg hc]
  split
  · exact fun e => by have := cube; rw [pow_succ,e,one_mul] at this; exact wne this
  · exact wne

end chars

private lemma normw : ‖omegaCM‖ = 1 := by
  have h := congrArg norm cube
  rw [norm_pow, norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    (by simpa using h)

private lemma normchar (p : ℕ) (ρ a : ℤ) : ‖cubicChar p ρ a‖ ≤ 1 := by
  unfold cubicChar
  dsimp only
  split_ifs <;> simp [normw,norm_pow]

private def E (x : ℂ) : ℂ := Complex.exp ((2 * (Real.pi:ℂ) * I) * x)
private lemma eadd (x y : ℂ) : E (x+y) = E x * E y := by
  simp [E,mul_add,Complex.exp_add]
private lemma eint (x : ℤ) : E x = 1 := by
  rw [E,mul_comm,exp_int_mul_two_pi_mul_I]
private lemma enorm (x : ℂ) : ‖E x‖ = Real.exp (-2 * π * x.im) := by
  rw [E,norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

private def Q (v : ℤ × ℤ) : ℂ := normIndex v
private def L (v : ℤ × ℤ) : ℂ := (v.1:ℂ) + (v.2:ℂ)*omegaCM
private def bnd (T : ℝ) (n : ℤ) :=
  (1+|(n:ℝ)|) * Real.exp (-π * (T*(n:ℝ)^2))
private lemma sbnd {T : ℝ} (h : 0 < T) : Summable (bnd T) := by
  unfold bnd
  simpa [add_mul, Int.cast_abs] using
    (summable_pow_mul_jacobiTheta₂_term_bound 0 h 0).add
      (summable_pow_mul_jacobiTheta₂_term_bound 0 h 1)
private def Bnd (T : ℝ) (v : ℤ × ℤ) := bnd T v.1 * bnd T v.2
private lemma sBnd {T : ℝ} (h : 0 < T) : Summable (Bnd T) :=
  (sbnd h).mul_of_nonneg (sbnd h) (fun n => by change 0 ≤ bnd T n; unfold bnd; positivity)
    (fun n => by change 0 ≤ bnd T n; unfold bnd; positivity)

private lemma Npos (v : ℤ × ℤ) : 0 ≤ normIndex v := by
  unfold normIndex
  nlinarith [sq_nonneg v.1, sq_nonneg v.2, sq_nonneg (v.1-v.2)]

private lemma Nbound {z : ℂ} {T : ℝ} (hT : 0 ≤ T) (hz : T ≤ z.im)
    (v : ℤ × ℤ) :
    ‖L v‖ * ‖E (Q v * z)‖ ≤ Bnd T v := by
  have he : (v.1:ℝ)^2 + (v.2:ℝ)^2 ≤ 2*(normIndex v:ℝ) := by
    unfold normIndex
    push_cast
    nlinarith [sq_nonneg ((v.1:ℝ)-v.2)]
  have hn : 0 ≤ (normIndex v:ℝ) := by exact_mod_cast Npos v
  unfold Bnd bnd
  rw [mul_mul_mul_comm, ← Real.exp_add, enorm]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, normw, norm_intCast]
    nlinarith [abs_nonneg (v.1:ℝ),abs_nonneg (v.2:ℝ),mul_nonneg
      (abs_nonneg (v.1:ℝ)) (abs_nonneg (v.2:ℝ))]
  · rw [Real.exp_le_exp]
    simp [Q,Complex.mul_im]
    have hm := mul_le_mul he hz hT (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]


private def term (p : ℕ) (ρ : ℤ) (z : ℂ) (v : ℤ × ℤ) :=
  primaryCoefficient p ρ v * E (Q v * z) / Q v
private def F (p : ℕ) (ρ : ℤ) (z : ℂ) := ∑' v, term p ρ z v
private def theta (p : ℕ) (ρ : ℤ) (z : ℂ) :=
  ∑' v, primaryCoefficient p ρ v * E (Q v * z)

private lemma normalized (p : ℕ) (ρ : ℤ) (z : ℂ) :
    (2 * (Real.pi:ℂ) * I) * primitive p ρ z = F p ρ z := by
  have ht : (2 * (Real.pi:ℂ) * I) ≠ 0 := by exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [primitive, ← tsum_mul_left]
  apply tsum_congr
  intro v
  unfold term E Q
  rw [← mul_assoc (2 * (Real.pi:ℂ) * I)]
  rw [mul_comm (2 * (Real.pi:ℂ) * I) (normIndex v : ℂ), ← div_div, mul_div_cancel₀ _ ht]

private lemma cbound (p : ℕ) (ρ : ℤ) (v : ℤ × ℤ) :
    ‖primaryCoefficient p ρ v‖ ≤ ‖L v‖ := by
  unfold primaryCoefficient
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (normchar _ _ _)
  · simp

private lemma tb {p : ℕ} {ρ : ℤ} {z : ℂ} {T : ℝ} (hT : 0 ≤ T) (hz : T ≤ z.im)
    (v : ℤ × ℤ) : ‖term p ρ z v‖ ≤ Bnd T v := by
  refine le_trans ?_ (Nbound hT hz v)
  rw [term,norm_div,norm_mul]
  by_cases e : normIndex v = 0
  · simp [Q,e,mul_nonneg]
  have h1 : 1 ≤ ‖Q v‖ := by
    rw [Q,norm_intCast,abs_of_nonneg (by exact_mod_cast Npos v)]
    exact_mod_cast (show 1 ≤ normIndex v from by have := Npos v; omega)
  exact (div_le_self (by positivity) h1).trans
    (mul_le_mul_of_nonneg_right (cbound p ρ v) (norm_nonneg _))

private lemma st (p : ℕ) (ρ : ℤ) {z : ℂ} (hz : 0 < z.im) :
    Summable (term p ρ z) := (sBnd hz).of_norm_bounded (tb hz.le le_rfl)

private lemma sθ (p : ℕ) (ρ : ℤ) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun v => primaryCoefficient p ρ v * E (Q v * z)) := by
  apply (sBnd hz).of_norm_bounded
  intro v
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (cbound p ρ v) (norm_nonneg _)).trans (Nbound hz.le le_rfl v)

private lemma dF (p : ℕ) (ρ : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (F p ρ) ((2 * (Real.pi:ℂ) * I) * theta p ρ z) z := by
  have ht : 0 < z.im/2 := half_pos hz
  let U := {w : ℂ | z.im/2 < w.im}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_im
  have hv : Convex ℝ U := convex_halfSpace_gt imLm.isLinear _
  have hm : z ∈ U := half_lt_self hz
  rw [theta, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun v w => term p ρ w v)
    (g' := fun v w => (2 * (Real.pi:ℂ) * I) * (primaryCoefficient p ρ v * E (Q v * w)))
    ((sBnd ht).mul_left ‖(2 * (Real.pi:ℂ) * I)‖) hu (hv.isPreconnected) ?_ ?_ hm (st p ρ hz) hm
  · intro v w _
    by_cases e : normIndex v = 0
    · have hc : primaryCoefficient p ρ v = 0 := by
        have he : v.1 = 0 := by
          unfold normIndex at e
          nlinarith [sq_nonneg v.1,sq_nonneg v.2,sq_nonneg (v.1-v.2)]
        simp [primaryCoefficient,he]
      simp [term,hc]; exact hasDerivAt_const _ _
    have hn : Q v ≠ 0 := by unfold Q; exact_mod_cast e
    convert! (((((hasDerivAt_id' w).const_mul (Q v)).const_mul (2 * (Real.pi:ℂ) * I)).cexp).const_mul
      (primaryCoefficient p ρ v)).div_const (Q v) using 1
    unfold E
    field_simp
  · intro v w hw
    rw [norm_mul (2 * (Real.pi:ℂ) * I) (_ * _), norm_mul (primaryCoefficient _ _ _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (cbound p ρ v) (norm_nonneg _)).trans
        (Nbound ht.le (le_of_lt hw) v)) (norm_nonneg _)

private lemma vanish (p : ℕ) (ρ : ℤ) {α : Type} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto (fun a => (z a).im) l atTop) :
    Tendsto (fun a => F p ρ (z a)) l (𝓝 0) := by
  suffices Tendsto (fun a => F p ρ (z a)) l (𝓝 (∑' _ : ℤ × ℤ, (0:ℂ))) by simpa
  refine tendsto_tsum_of_dominated_convergence (f := fun a v => term p ρ (z a) v)
    (sBnd zero_lt_one) ?_ ?_
  · intro v
    by_cases e : normIndex v = 0
    · simp [term,Q,e]; exact tendsto_const_nhds
    have ep : (0:ℝ) < normIndex v := by
      exact_mod_cast ((Npos v).lt_of_ne (Ne.symm e))
    have hx : Tendsto (fun a => E (Q v * z a)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [enorm,Q,Complex.mul_im,intCast_re,intCast_im,zero_mul,add_zero]
      exact Real.tendsto_exp_atBot.comp
        ((hz.const_mul_atTop ep).const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) Real.pi_pos))
    simpa [term] using (hx.const_mul (primaryCoefficient p ρ v)).div_const (Q v)
  · filter_upwards [hz.eventually (eventually_ge_atTop 1)] with a ha
    exact tb zero_le_one ha

private lemma filter_exp {m : ℕ} (hm : 0 < m) (n : ℤ) :
    ∑ j ∈ Finset.range m, E (n*j/(m:ℂ)) = if (m:ℤ) ∣ n then (m:ℂ) else 0 := by
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : (2 * (Real.pi:ℂ) * I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he : ∀ j : ℕ, E (n*j/(m:ℂ)) = E (n/(m:ℂ))^j := by
    intro j
    rw [E,E,← exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  split
  · rename_i hd
    obtain ⟨k,rfl⟩ := hd
    simp [mul_div_cancel_left₀ _ h0, eint]
  · rename_i hd
    have hn : E (n/(m:ℂ)) ≠ 1 := by
      intro h
      obtain ⟨k,hk⟩ := exp_eq_one_iff.mp h
      apply hd
      refine ⟨k,?_⟩
      have e : (n:ℂ) = m*k := by
        field_simp at hk
        exact hk
      exact_mod_cast e
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,E, ← exp_nat_mul, show (m:ℂ) * ((2 * (Real.pi:ℂ) * I) * (n/m)) = (n:ℂ)*(2 * (Real.pi:ℂ) * I) by field_simp,
      exp_int_mul_two_pi_mul_I, sub_self]

private lemma inert {l : ℕ} (hl : l.Prime) (hm : l % 3 = 2)
    {a b : ℤ} (h : (l:ℤ) ∣ a^2-a*b+b^2) : (l:ℤ) ∣ a ∧ (l:ℤ) ∣ b := by
  have : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h
  have hb : (b:ZMod l) = 0 := by
    by_contra hb
    let r := -(a:ZMod l)/b
    have hr : r^2+r+1 = 0 := by
      unfold r
      field_simp
      linear_combination h
    have h3 : r^3 = 1 := by linear_combination (r-1)*hr
    have h0 : r ≠ 0 := by intro e; simp [e] at h3
    have e := ZMod.pow_card_sub_one_eq_one h0
    rw [show l-1 = 3*(l/3)+1 by omega,pow_succ,pow_mul,h3,one_pow,one_mul] at e
    rw [e,one_pow] at hr
    have hd : l ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by norm_num; linear_combination hr)
    have := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3)).mp hd
    omega
  simp [hb] at h
  exact ⟨h,hb⟩

private def dil (l : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (-l * v.1, -l * v.2)
private lemma dil_Q (l : ℕ) (v : ℤ × ℤ) :
    normIndex (dil l v) = (l:ℤ)^2 * normIndex v := by
  simp only [dil,normIndex]
  ring
private lemma dil_c {p l : ℕ} {ρ : ℤ} (h : splitData p ρ) (hm : l%3 = 2)
    (v : ℤ × ℤ) : primaryCoefficient p ρ (dil l v) =
    -(l:ℂ)*cubicChar p ρ l*primaryCoefficient p ρ v := by
  have hx : -(l:ℤ) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
  have he (x : ℤ) : (-(l:ℤ)*x)%3 = x%3 := by
    simpa only [one_mul,Int.ModEq] using hx.mul_right x
  simp only [primaryCoefficient,dil,he]
  split
  · rw [show -(l:ℤ)*v.1 + ρ * (-(l:ℤ)*v.2) = -(l:ℤ)*(v.1 + ρ*v.2) by ring,
        char_mul h,char_neg h]
    push_cast
    ring
  · ring

private lemma hecke {p l : ℕ} {ρ : ℤ} (h : splitData p ρ) (hl : l.Prime) (hm : l%3 = 2)
    {z : ℂ} (hz : 0 < z.im) :
    (∑ j ∈ Finset.range l, F p ρ ((z+j)/l)) = -cubicChar p ρ l * F p ρ (l*z) := by
  have hl0 : (l:ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hc : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hs (j : ℕ) (_ : j ∈ Finset.range l) : Summable (term p ρ ((z+j)/l)) := by
    apply st
    rw [← ofReal_natCast l,div_ofReal_im]
    simpa using div_pos hz (Nat.cast_pos.mpr hl.pos : (0:ℝ)<l)
  unfold F
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  have aux (v : ℤ × ℤ) :
      ∑ j ∈ Finset.range l, term p ρ ((z+j)/l) v =
      term p ρ (z/l) v * (if (l:ℤ) ∣ normIndex v then (l:ℂ) else 0) := by
    rw [← filter_exp hl.pos, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold term Q
    rw [show (normIndex v:ℂ)*((z+j)/l) = (normIndex v:ℂ)*(z/l) + (normIndex v:ℂ)*j/l by ring,eadd]
    ring
  simp_rw [aux]
  apply tsum_eq_tsum_of_ne_zero_bij (fun v => dil l v.val)
  · intro x y e
    apply Subtype.ext
    exact Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr hl0) (congrArg Prod.fst e))
      (mul_left_cancel₀ (neg_ne_zero.mpr hl0) (congrArg Prod.snd e))
  · intro v hv
    change term p ρ (z/l) v * _ ≠ 0 at hv
    have hd : (l:ℤ) ∣ normIndex v := by by_contra hd; simp [hd] at hv
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert hl hm hd
    let u : ℤ × ℤ := (-a,-b)
    have hvu : v = dil l u := Prod.ext (by simpa [dil,u] using ha) (by simpa [dil,u] using hb)
    refine ⟨⟨u,?_⟩,hvu.symm⟩
    change -cubicChar p ρ l * term p ρ (l*z) u ≠ 0
    rw [hvu,if_pos (hvu ▸ hd)] at hv
    simp only [term,Q,dil_c h hm,dil_Q,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hv ⊢
    simp only [ne_eq,mul_eq_zero,div_eq_zero_iff,E,exp_ne_zero,neg_eq_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0),hc] at hv ⊢
    tauto
  · intro v
    rw [if_pos (show (l:ℤ) ∣ normIndex (dil l v.val) by rw [dil_Q,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)]
    simp only [term,Q,dil_c h hm,dil_Q,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    rw [show (l:ℂ)^2*normIndex v.val*(z/l) = (normIndex v.val:ℂ)*(l*z) by field_simp]
    by_cases hn : (normIndex v.val:ℂ) = 0
    · simp [hn]
    field_simp

private lemma nzτ : (2 * (Real.pi:ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
private lemma upper_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro e; simp [e] at hz
private lemma dual_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  rw [neg_div,neg_im,one_div,inv_im,neg_div,neg_neg]
  exact div_pos hz (normSq_pos.mpr (upper_ne hz))

private lemma gauss {z : ℂ} (hz : 0 < z.im) (x y a b : ℂ) :
    HasSum (fun n : ℤ => (a*n+b)*E (z*n^2+x*n+y))
      (E y*(a/(2 * (Real.pi:ℂ) * I)*jacobiTheta₂' x (2*z)+b*jacobiTheta₂ x (2*z))) := by
  have h : 0 < (2*z).im := by simpa [two_mul] using add_pos hz hz
  refine HasSum.congr_fun ((((hasSum_jacobiTheta₂'_term x h).mul_left (a/(2 * (Real.pi:ℂ) * I))).add
    ((hasSum_jacobiTheta₂_term x h).mul_left b)).mul_left (E y)) ?_
  intro n
  simp only [jacobiTheta₂'_term,jacobiTheta₂_term]
  have he : E (z*n^2+x*n+y) = E y * exp ((2 * (Real.pi:ℂ) * I)*n*x+π*I*n^2*(2*z)) := by
    rw [E,E,← exp_add]
    congr 1
    ring
  rw [he]
  have := nzτ
  field_simp

private def K (z : ℂ) := 1 / (-I*(2*z))^(1/2:ℂ)

private lemma jac {z : ℂ} (hz : 0 < z.im) (x y a b : ℂ) :
    (∑' n : ℤ, (a*n+b)*E (z*n^2+x*n+y)) =
    K z * ∑' n : ℤ, (a*((n-x)/(2*z))+b)*E (-(n-x)^2/(4*z)+y) := by
  have hz' := upper_ne hz
  have ht := nzτ
  have hh : 0 < (-1/(4*z)).im := dual_im (by simp [mul_im]; positivity)
  have he : (∑' n : ℤ, (a*((n-x)/(2*z))+b)*E (-(n-x)^2/(4*z)+y)) =
      ∑' n : ℤ, (a/(2*z)*n+(b-a*x/(2*z))) *
        E (-1/(4*z)*n^2+x/(2*z)*n+(-x^2/(4*z)+y)) := by
    apply tsum_congr
    intro n
    congr 1
    · ring
    · congr 1; ring
  rw [he, (gauss hz _ _ _ _).tsum_eq, (gauss hh _ _ _ _).tsum_eq,
    jacobiTheta₂'_functional_equation x (2*z),jacobiTheta₂_functional_equation x (2*z),
    show 2 * (-1 / (4*z)) = -1/(2*z) by ring, eadd, show
      E (-x^2/(4*z)) = exp (-π*I*x^2/(2*z)) by unfold E; congr 1; ring]
  unfold K
  generalize jacobiTheta₂' (x / (2*z)) (-1 / (2*z)) = t
  generalize jacobiTheta₂ (x / (2*z)) (-1 / (2*z)) = u
  generalize (-I * (2*z)) ^ (1/2:ℂ) = w
  by_cases hw : w = 0
  · simp [hw]
  field_simp
  ring

private lemma swp {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (x y a b c d : ℂ) :
    (∑' n : ℤ, ∑' m : ℤ, (a*n+b*m+c)*E (z*n^2+x*n+w*m^2+y*m+d-n*m/2)) =
    ∑' m : ℤ, ∑' n : ℤ, (a*n+b*m+c)*E (z*n^2+x*n+w*m^2+y*m+d-n*m/2) := by
  symm
  apply Summable.tsum_comm
  have h1 := summable_mul_of_summable_norm (gauss hz x d a c).summable.norm
    (gauss hw y 0 0 1).summable.norm
  have h2 := summable_mul_of_summable_norm (gauss hz x d 0 1).summable.norm
    (gauss hw y 0 b 0).summable.norm
  refine (h1.add h2).norm.of_norm_bounded ?_
  rintro ⟨n,m⟩
  dsimp
  simp only [add_zero, zero_mul,zero_add, one_mul]
  rw [sub_eq_add_neg, eadd (z*n^2+x*n+w*m^2+y*m+d) (-(n*m/2))]
  have en : ‖E (-(n*m/2))‖ = 1 := by simp [enorm,mul_im]
  rw [← mul_assoc, norm_mul _ (E _), en, mul_one]
  apply le_of_eq
  congr 1
  rw [show z*n^2+x*n+w*m^2+y*m+d = (z*n^2+x*n+d)+(w*m^2+y*m) by ring,eadd]
  ring

private def Qf (u v : ℂ) := u^2-u*v+v^2
private def Th (z A B x y : ℂ) :=
  ∑' n : ℤ, ∑' m : ℤ, (m+A+omegaCM*(n+B)) *
    E (z*Qf (m+A) (n+B)+x*(m+A/2)+y*(n+B/2))

private def dual (z A B x y : ℂ) :=
  ∑' m : ℤ, ∑' n : ℤ, ((2+omegaCM)*(m-x)+(1+2*omegaCM)*(n-y)) *
    E (-( (m-x)^2+(m-x)*(n-y)+(n-y)^2)/(3*z)+A*(m-x/2)+B*(n-y/2))

set_option maxHeartbeats 1000000 in
private lemma transform {z : ℂ} (hz : 0 < z.im) (A B x y : ℂ) :
    Th z A B x y = (K z * K (3*z/4) / (3*z)) * dual z A B x y := by
  have hn := upper_ne hz
  have h1 : 0 < (3*z/4).im := by simp [mul_im]; positivity
  have h2 : 0 < (-1/(4*z)).im := dual_im (by simp [mul_im]; positivity)
  let X := 3*z*B/2+y+x/2
  let Y := x/(2*z)-B/2+A
  let C := (omegaCM+1/2)*B-x/(2*z)
  let D := 3*z*B^2/4+y*B/2-x^2/(4*z)+x*B/2-A*x/2
  calc
    _ = K z * (∑' n : ℤ, ∑' m : ℤ, ((omegaCM+1/2)*n+1/(2*z)*m+C) *
        E (3*z/4*n^2+X*n+-1/(4*z)*m^2+Y*m+D-n*m/2)) := by
      unfold Th
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      let f := 2*z*A-z*(n+B)+x
      let g := z*Qf A (n+B)+x*A/2+y*(n+B/2)
      trans ∑' m : ℤ, (1*(m:ℂ)+(A+omegaCM*(n+B))) * E (z*m^2+f*m+g)
      · apply tsum_congr
        intro m
        dsimp [f,g,Qf]
        congr 1 <;> first | ring1 | congr 1; ring
      rw [jac hz]
      apply congrArg (K z * ·)
      apply tsum_congr
      intro m
      dsimp [f,g,Qf,X,Y,C,D]
      congr 1
      · field_simp; ring
      · congr 1; field_simp; ring
    _ = _ := by
      rw [swp h1 h2,dual, ← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro m
      let f := X-m/2
      let g := -1/(4*z)*m^2+Y*m+D
      have e : (∑' n : ℤ, ((omegaCM+1/2)*n+1/(2*z)*m+C) *
          E (3*z/4*n^2+X*n+-1/(4*z)*m^2+Y*m+D-n*m/2)) =
          ∑' n : ℤ, ((omegaCM+1/2)*n+(1/(2*z)*m+C)) * E (3*z/4*n^2+f*n+g) := by
        refine tsum_congr fun n => ?_
        dsimp [f,g]
        rw [add_assoc ((omegaCM+1/2)*n)]
        congr 2
        ring
      rw [e,jac h1, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [f,g,X,Y,C,D]
      rw [← mul_assoc,← mul_assoc]
      congr 1
      · field_simp; ring
      · congr 1; field_simp; ring

private lemma kprod {z : ℂ} (hz : z ≠ 0) :
    K z * K (3*z/4) = (1 / ((3/4:ℂ)^(1/2:ℂ))) / (-I*(2*z)) := by
  let v := -I*(2*z)
  have hv : v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero two_ne_zero hz)
  have hh : v^(1/2:ℂ)*v^(1/2:ℂ) = v := by
    rw [← sq, one_div]
    simp
  have he : ((3/4:ℂ)*v)^(1/2:ℂ) = (3/4:ℂ)^(1/2:ℂ) * v^(1/2:ℂ) := by
    have h : (0:ℝ) < 3/4 := by norm_num
    rw [show (3/4:ℂ) = ((3/4:ℝ):ℂ) by push_cast; rfl,
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr h.ne') hv),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),cpow_def_of_ne_zero hv,
      log_ofReal_mul h hv, ← ofReal_log h.le, add_mul, exp_add]
  unfold K
  rw [show -I*(2*(3*z/4)) = 3/4*v by dsimp [v]; ring, he,div_mul_div_comm,
    mul_left_comm (v^(1/2:ℂ)), hh,one_mul,div_div]

private lemma eperiod (u v : ℂ) (n : ℤ) (e : u = v+n) : E u = E v := by
  rw [e,eadd,eint,mul_one]

private lemma thU {z : ℂ} (hz : 0 < z.im) (A B x y : ℂ) (k : ℤ) :
    Th (z/(3*k*z+1)) A B x y = (3*k*z+1)^2 *
      Th z (A+k*(2*x+y)) (B+k*(x+2*y)) x y := by
  let t := (3*k*z+1:ℂ)
  have h1 : 0 < (-1/z-3*k).im := by simpa using dual_im hz
  have hn := upper_ne hz
  have hn' := upper_ne h1
  have ht : t ≠ 0 := by
    rw [show t = -z*(-1/z-3*k) by dsimp [t]; field_simp; ring]
    exact mul_ne_zero (neg_ne_zero.mpr hn) hn'
  have h2 : 0 < (z/t).im := by
    rw [show z/t = -1/(-1/z-3*k) by rw [div_eq_div_iff ht hn']; unfold t; field_simp; ring]
    exact dual_im h1
  have he : dual (z/t) A B x y = dual z (A+k*(2*x+y)) (B+k*(x+2*y)) x y := by
    refine tsum_congr fun m => tsum_congr fun n => ?_
    congr 1
    apply eperiod _ _ (-k*(m^2+m*n+n^2))
    push_cast
    field_simp
    unfold t
    ring
  rw [transform h2,transform hz,he,kprod (upper_ne h2), kprod hn]
  change _ = t^2 * _
  have hi := I_ne_zero
  field_simp

private lemma thT (z A B x y : ℂ) (k : ℤ) :
    Th (z+k) A B x y = Th z A B (x+k*(2*A-B)) (y+k*(2*B-A)) := by
  refine tsum_congr fun n => tsum_congr fun m => ?_
  congr 1
  apply eperiod _ _ (k*(m^2-m*n+n^2))
  unfold Qf
  push_cast
  ring

private lemma smallrem (x y : ℤ) (hy : y ≠ 0) : ∃ k : ℤ, 2 * |x-y*k| ≤ |y| := by
  have hx := Int.emod_add_mul_ediv x |y|
  have hm := Int.emod_nonneg x (abs_ne_zero.mpr hy)
  have hb := Int.emod_lt_of_pos x (abs_pos.mpr hy)
  have hs : ∃ k : ℤ, 2 * |x - (|y| * k)| ≤ |y| := by
    by_cases h : 2*(x%|y|) ≤ |y|
    · exact ⟨x/|y|, by rw [abs_of_nonneg (show 0 ≤ x - |y| * (x / |y|) by omega)]; omega⟩
    · refine ⟨x/|y| + 1,?_⟩
      rw [mul_add,mul_one,abs_of_nonpos (show x - (|y| * (x / |y|) + |y|) ≤ 0 by omega)]
      omega
  rcases le_total 0 y with h|h
  · simpa [abs_of_nonneg h] using hs
  · obtain ⟨k,hk⟩ := hs
    exact ⟨-k,by simpa [abs_of_nonpos h] using hk⟩

private lemma tri_induct (P : ℤ → ℤ → ℤ → ℤ → Prop)
    (base : ∀ b, P 1 b 0 1)
    (up : ∀ a b c d k, P a b c d → P a (b+a*k) c (d+3*c*k))
    (low : ∀ a b c d k, P a b c d → P (a+3*b*k) b (c+d*k) d)
    (a b c d : ℤ) (det : a*d-3*b*c=1) (hd : d%3=1) : P a b c d := by
  by_cases h : c = 0
  · subst c
    simp only [mul_zero,sub_zero] at det
    rcases Int.eq_one_or_neg_one_of_mul_eq_one det with h|h
    · subst a; simp at det; subst d; exact base b
    · subst a; simp at det; omega
  obtain ⟨i,hi⟩ := smallrem d (3*c) (by omega)
  let e := d-3*c*i
  let f := b-a*i
  have he : e%3=1 := by unfold e; rw [mul_assoc]; omega
  obtain ⟨j,hj⟩ := smallrem c e (by omega)
  have h' : (a-3*f*j)*e-3*f*(c-e*j)=1 := by unfold e f; linear_combination det
  have lt : (c-e*j).natAbs < c.natAbs := by
    rw [abs_mul] at hi
    change 2 * |e| ≤ |(3:ℤ)| * |c| at hi
    have hc := abs_pos.mpr h
    norm_num at hi
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    omega
  have ih := tri_induct P base up low (a-3*f*j) f (c-e*j) e h' he
  have h0 := low _ _ _ _ j ih
  rw [sub_add_cancel,sub_add_cancel] at h0
  have h1 := up _ _ _ _ i h0
  unfold f e at h1
  rwa [sub_add_cancel,sub_add_cancel] at h1
termination_by c.natAbs

private def law (a b c d : ℤ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ∀ A B x y : ℂ,
  Th ((a*z+b)/(3*c*z+d)) A B x y =
  (3*c*z+d)^2 * Th z (a*A+c*(2*x+y)) (a*B+c*(x+2*y))
    (d*x+b*(2*A-B)) (d*y+b*(2*B-A))

private lemma thMod (a b c d : ℤ) (det : a*d-3*b*c=1) (hd : d%3=1) : law a b c d := by
  refine tri_induct law ?_ ?_ ?_ _ _ _ _ det hd
  · intro b z hz A B x y
    simpa using thT z A B x y b
  · intro a b c d k ih z hz A B x y
    have h : 0 < (z+k).im := by simpa
    have e := ih (z+k) h A B x y
    rw [thT] at e
    push_cast
    convert e using 2 <;> ring
  · intro a b c d k ih z hz A B x y
    have hn := upper_ne hz
    have h1 : 0 < (-1/z-3*k).im := by simpa using dual_im hz
    have hn' := upper_ne h1
    have ht : (3*k*z+1:ℂ) ≠ 0 := by
      rw [show (3*k*z+1:ℂ) = -z*(-1/z-3*k) by field_simp; ring]
      exact mul_ne_zero (neg_ne_zero.mpr hn) hn'
    have h2 : 0 < (z/(3*k*z+1)).im := by
      rw [show z/(3*k*z+1) = -1/(-1/z-3*k) by rw [div_eq_div_iff ht hn']; field_simp; ring]
      exact dual_im h1
    have e := ih _ h2 A B x y
    rw [thU hz,← mul_assoc,← mul_pow] at e
    push_cast
    rw [show (((a:ℂ)+3*b*k)*z+b)/(3*(c+d*k)*z+d) =
      (a*(z/(3*k*z+1))+b)/(3*c*(z/(3*k*z+1))+d) by
        symm
        rw [← mul_div_mul_right _ _ ht]
        congr 1 <;> rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht] <;> ring]
    rw [e]
    rw [add_mul _ (d:ℂ) (3*k*z+1),mul_assoc (3*(c:ℂ)), div_mul_cancel₀ _ ht]
    congr 2 <;> ring

private lemma thShift (z x y : ℂ) (m n : ℤ) :
    Th z m n x y = E (-(x*m+y*n)/2) * Th z 0 0 x y := by
  unfold Th
  rw [← tsum_mul_left, ← (Equiv.addRight n).tsum_eq (fun b : ℤ =>
    E (-(x*m+y*n)/2) * ∑' a : ℤ, (a+(0:ℂ)+omegaCM*(b+0)) *
     E (z*Qf (a+0) (b+0)+x*(a+0/2)+y*(b+0/2)))]
  refine tsum_congr fun b => ?_
  rw [← tsum_mul_left, ← (Equiv.addRight m).tsum_eq (fun a : ℤ =>
      E (-(x*m+y*n)/2) * ((a+(0:ℂ)+omegaCM*((Equiv.addRight n b:ℤ)+0)) *
      E (z*Qf (a+0) ((Equiv.addRight n b:ℤ)+0)+x*(a+0/2)+y*((Equiv.addRight n b:ℤ)+0/2))))]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_addRight,Int.cast_add, add_zero,zero_div]
  rw [mul_left_comm, ← eadd]
  congr 2
  ring

private def twist (z x y : ℂ) (v : ℤ × ℤ) :=
  L v * E (Q v*z + x*v.1 + y*v.2)

private lemma stwist {z x y : ℂ} (hz : 0 < z.im) (hx : x.im = 0) (hy : y.im = 0) :
    Summable (twist z x y) := by
  apply (sBnd hz).of_norm_bounded
  intro v
  rw [twist,norm_mul,enorm]
  have h := Nbound hz.le le_rfl v
  rw [enorm] at h
  simpa only [add_im,mul_im _ (Int.cast _),intCast_im,mul_zero,zero_add,hx,hy,zero_mul,add_zero]
    using h

private lemma thtwist {z x y : ℂ} (hz : 0 < z.im) (hx : x.im = 0) (hy : y.im = 0) :
    Th z 0 0 x y = ∑' v, twist z x y v := by
  rw [(stwist hz hx hy).tsum_prod, ← Summable.tsum_comm (f := fun a b => twist z x y (a,b)) (stwist hz hx hy)]
  unfold Th
  refine tsum_congr fun b => tsum_congr fun a => ?_
  simp [twist,L,Q,normIndex,Qf,mul_comm z, mul_comm omegaCM]

private lemma im_mob {a b c d : ℤ} (det : a*d-b*c = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (c*z+d:ℂ) ≠ 0 ∧ 0 < ((a*z+b)/(c*z+d)).im := by
  have hn : (c*z+d:ℂ) ≠ 0 := by
    intro e
    have h := congrArg Complex.im e
    simp [mul_im,hz.ne'] at h
    subst c
    simp at e
    simp [e] at det
  refine ⟨hn,?_⟩
  have e : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
  rw [div_im]
  simp only [add_im, mul_im, intCast_im, intCast_re,add_re,mul_re,zero_mul,add_zero,sub_zero]
  rw [← sub_div]
  apply div_pos _ (normSq_pos.mpr hn)
  have hh := congrArg (· * z.im) e
  linarith

private lemma th_mob {a b c d : ℤ} (det : a*d-3*b*c=1) (hd : d%3=1)
    {x y : ℂ} {u v : ℤ} (hu : (c:ℂ)*(2*x+y) = u) (hv : (c:ℂ)*(x+2*y) = v)
    {z : ℂ} (hz : 0 < z.im) (hx : x.im = 0) (hy : y.im = 0) :
    (∑' t, twist ((a*z+b)/(3*c*z+d)) x y t) =
    (3*c*z+d)^2 * E (-d*c*(x^2+x*y+y^2)) * ∑' t, twist z (d*x) (d*y) t := by
  have hm := (im_mob (a:=a) (b:=b) (c:=3*c) (d:=d) (by linear_combination det) hz).2
  push_cast at hm
  rw [← thtwist hm hx hy, thMod a b c d det hd z hz]
  simp only [mul_zero,zero_add,sub_zero,add_zero,hu,hv]
  rw [thShift,thtwist hz (by simp [mul_im,hx]) (by simp [mul_im,hy]),← mul_assoc,
    ← hu,← hv]
  congr 3
  ring


private def freq (i k : ℤ) (p : ℕ) : ℂ := (i:ℂ)/3 + k/p
private def sig (ρ : ℤ) (v : ℤ × ℤ) := v.1 + ρ*v.2
private def twist3 (z : ℂ) (i j : ℤ) := twist z (i/3) (j/3)
private def CT (p : ℕ) (ρ : ℤ) (z : ℂ) (i j : ℤ) :=
  ∑' v, twist3 z i j v * cubicChar p ρ (sig ρ v)

private lemma sfreq {p : ℕ} (i k : ℤ) : (freq i k p).im = 0 := by
  simp [freq,div_im]
private lemma sCT (p : ℕ) (ρ : ℤ) {z : ℂ} (hz : 0 < z.im) (i j : ℤ) :
    Summable (fun v => twist3 z i j v * cubicChar p ρ (sig ρ v)) := by
  apply Summable.of_norm_bounded (stwist (x:=i/3) (y:=j/3) hz (by simp) (by simp)).norm
  intro v
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (normchar _ _ _)

private lemma delta_char {p : ℕ} {ρ : ℤ} (h : splitData p ρ) (s : ℤ) :
    ∑ a ∈ Finset.range p, cubicChar p ρ a *
      (if (p:ℤ) ∣ s-a then (p:ℂ) else 0) = p*cubicChar p ρ s := by
  have : Fact p.Prime := ⟨h.1⟩
  let a := (s:ZMod p).val
  have ha : (a:ZMod p) = s := ZMod.natCast_zmod_val _
  have hl : a < p := ZMod.val_lt _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr hl)]
  · rw [if_pos, char_congr (x:=(a:ℤ)) (y:=s) (by simpa using ha),mul_comm]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ha]
  · intro b hb hn
    rw [if_neg,mul_zero]
    intro hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hd
    exact hn (by unfold a; rw [hd,ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)])

private lemma expand {p : ℕ} {ρ : ℤ} (h : splitData p ρ)
    {z : ℂ} (hz : 0 < z.im) (i j d : ℤ) :
    ∑ a ∈ Finset.range p, cubicChar p ρ a * ∑ k ∈ Finset.range p,
        E (-((k:ℂ)*a)/p) * (∑' v, twist z (freq i (d*k) p) (freq j (ρ*(d*k)) p) v) =
    p*cubicChar p ρ d * CT p ρ z i j := by
  have e (a k : ℕ) (v : ℤ × ℤ) :
      E (-((k:ℂ)*a)/p) * twist z (freq i (d*k) p) (freq j (ρ*(d*k)) p) v =
      twist3 z i j v * E (((d*sig ρ v-a:ℤ):ℂ)*k/p) := by
    simp only [twist3,twist,freq,sig,Int.cast_mul, Int.cast_sub,Int.cast_natCast,Int.cast_add]
    rw [mul_left_comm,← eadd,mul_assoc,← eadd]
    congr 2
    ring
  simp_rw [← tsum_mul_left]
  have hs (a k : ℕ) : Summable fun v =>
      E (-((k:ℂ)*a)/p) * twist z (freq i (d*k) p) (freq j (ρ*(d*k)) p) v :=
    (stwist hz (sfreq _ _) (sfreq _ _)).mul_left _
  have ht (a : ℕ) : Summable (fun v => cubicChar p ρ a *
      ∑ k ∈ Finset.range p, E (-((k:ℂ)*a)/p) *
        twist z (freq i (d*k) p) (freq j (ρ*(d*k)) p) v) :=
    (summable_sum (fun k _ => hs a k)).mul_left _
  simp_rw [← Summable.tsum_finsetSum (fun k _ => hs _ k),← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ => ht a),CT,← tsum_mul_left]
  apply tsum_congr
  intro v
  simp_rw [e,← Finset.mul_sum, filter_exp h.1.pos,
    mul_left_comm (cubicChar _ _ _) (twist3 _ _ _ _)]
  rw [← Finset.mul_sum,delta_char h, char_mul h]
  ring

private def mode (m i j r : ℤ) :=
  3 ∣ m*(2*i+j) ∧ 3 ∣ m*(i+2*j) ∧ 9 ∣ m*(i^2+i*j+j^2)-3*r

set_option maxHeartbeats 900000 in
private lemma ctrans {p : ℕ} {ρ : ℤ} (h : splitData p ρ)
    {a b m d i j r : ℤ} (det : a*d-3*b*(p*m)=1) (hd : d%3=1)
    (hs : mode m i j r) {z : ℂ} (hz : 0 < z.im) :
    CT p ρ ((a*z+b)/(3*(p*m:ℂ)*z+d)) i j =
    (3*(p*m:ℂ)*z+d)^2 * E (-r/3) * cubicChar p ρ d * CT p ρ z i j := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have hz' := (im_mob (a:=a) (b:=b) (c:=3*(p*m)) (d:=d) (by linear_combination det) hz).2
  push_cast at hz'
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hs
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero h.2.2
  obtain ⟨g,hg⟩ : (3:ℤ) ∣ d*p-1 := by
    have h₁ : d ≡ 1 [ZMOD 3] := hd
    have h₂ : (p:ℤ) ≡ 1 [ZMOD 3] := by have := h.2.1; unfold Int.ModEq; omega
    simpa using Int.modEq_iff_dvd.mp (h₁.mul h₂).symm
  obtain ⟨f,hf⟩ : (3:ℤ) ∣ d-1 := by omega
  have e (k : ℤ) :
      (∑' t, twist ((a*z+b)/(3*(p*m:ℂ)*z+d)) (freq i k p) (freq j (ρ*k) p) t) =
      (3*(p*m:ℂ)*z+d)^2 * E (-r/3) * ∑' t, twist z (freq i (d*k) p) (freq j (ρ*(d*k)) p) t := by
    have hu' : (m:ℂ)*(2*i+j) = 3*u := by exact_mod_cast hu
    have hv' : (m:ℂ)*(i+2*j) = 3*v := by exact_mod_cast hv
    have hw' : (m:ℂ)*((i:ℂ)^2+i*j+j^2)-3*r = 9*w := by exact_mod_cast hw
    have hl' : (ρ:ℂ)^2+ρ+1 = p*l := by exact_mod_cast hl
    have hg' : (d:ℂ)*p-1 = 3*g := by exact_mod_cast hg
    have hf' : (d:ℂ)-1 = 3*f := by exact_mod_cast hf
    have e1 : (((p:ℤ)*m:ℤ):ℂ)*(2*freq i k p+freq j (ρ*k) p) =
        ((p*u+m*k*(2+ρ):ℤ):ℂ) := by
      unfold freq; push_cast; field_simp
      linear_combination (p:ℂ)*hu'
    have e2 : (((p:ℤ)*m:ℤ):ℂ)*(freq i k p+2*freq j (ρ*k) p) =
        ((p*v+m*k*(1+2*ρ):ℤ):ℂ) := by
      unfold freq; push_cast; field_simp
      linear_combination (p:ℂ)*hv'
    have eq := th_mob det hd e1 e2 hz (sfreq _ _) (sfreq _ _)
    push_cast at eq
    rw [eq]
    congr 1
    · congr 1
      apply eperiod _ _ (-d*(p*w+k*(u+ρ*v)+m*k^2*l)-g*r)
      unfold freq; push_cast
      field_simp
      linear_combination -(d:ℂ)*p^2*hw' - 3*(d:ℂ)*p*k*hu' -
        3*(d:ℂ)*p*k*ρ*hv' - 9*(d:ℂ)*m*k^2*hl' - 3*(p:ℂ)*r*hg'
    · refine tsum_congr fun t => ?_
      unfold twist
      congr 1
      apply eperiod _ _ (f*(i*t.1+j*t.2))
      unfold freq; push_cast
      ring_nf
      linear_combination ((i:ℂ)*t.1+j*t.2)/3 * hf'
  have eq := expand h hz' i j 1
  simp only [one_mul,char_one h,mul_one] at eq
  apply mul_left_cancel₀ hp
  rw [← eq]
  simp_rw [e]
  rw [show (p:ℂ)*((3*(p*m:ℂ)*z+d)^2 * E (-r/3) * cubicChar p ρ d * CT p ρ z i j) =
      ((3*(p*m:ℂ)*z+d)^2 * E (-r/3)) * (p*cubicChar p ρ d * CT p ρ z i j) by ring,
      ← expand h hz i j d]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private def R : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (-v.2,v.1-v.2)
  invFun v := (v.2-v.1,-v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

private def raw (p : ℕ) (ρ : ℤ) (z : ℂ) (v : ℤ × ℤ) :=
  L v * cubicChar p ρ (sig ρ v) * E (Q v*z)

private lemma raw_R {p : ℕ} {ρ : ℤ} (h : splitData p ρ) (z : ℂ) (v : ℤ × ℤ) :
    raw p ρ z (R v) = (omegaCM*cubicChar p ρ ρ)*raw p ρ z v := by
  have eq : Q (R v) = Q v := by
    simp only [Q,normIndex,R,Equiv.coe_fn_mk]
    push_cast; ring
  have el : L (R v) = omegaCM*L v := by
    simp only [L,R,Equiv.coe_fn_mk]
    push_cast
    linear_combination -(v.2:ℂ)*quad
  have es : (sig ρ (R v):ZMod p) = ((ρ*sig ρ v:ℤ):ZMod p) := by
    simp only [sig,R,Equiv.coe_fn_mk]
    push_cast
    linear_combination -(v.2:ZMod p)*rootquad h
  rw [raw,raw,eq,el,char_congr es,char_mul h]
  ring

private lemma ee3 (n : ℤ) : E ((n:ℂ)/3) = omegaCM^n := by
  rw [E,omegaCM,← exp_int_mul]
  congr 1; ring

private lemma rot_sum {p : ℕ} {ρ : ℤ} (h : splitData p ρ)
    {r : ℤ} (hr : omegaCM^r = (omegaCM*cubicChar p ρ ρ)^2)
    (hu : (omegaCM*cubicChar p ρ ρ)^3 = 1)
    (z : ℂ) (v : ℤ × ℤ) :
    let f := fun t => primaryCoefficient p ρ t * E (Q t*z)
    f v + f (R v) + f (R (R v)) =
      if (3:ℤ) ∣ v.1+v.2-1 then E ((r:ℂ)*v.2/3)*raw p ρ z v else 0 := by
  have e (t : ℤ × ℤ) : primaryCoefficient p ρ t * E (Q t*z) =
      if t.1%3=1 ∧ t.2%3=0 then raw p ρ z t else 0 := by
    simp [primaryCoefficient,raw,sig,L,ite_mul]
  dsimp only
  rw [e,e,e,raw_R h,raw_R h _ (R v),raw_R h]
  by_cases h0 : (3:ℤ) ∣ v.1+v.2-1
  · rw [if_pos h0]
    have he (k : ℤ) (hk : v.2%3=k) : E ((r:ℂ)*v.2/3) = (omegaCM^r)^k := by
      rw [← zpow_mul,← ee3]
      apply eperiod _ _ (r*(v.2/3))
      have hj : (v.2:ℂ)=3*((v.2/3:ℤ):ℂ)+k := by exact_mod_cast
        (show v.2=3*(v.2/3)+k by omega)
      push_cast
      rw [hj]; ring
    rcases (show v.2%3=0 ∨ v.2%3=1 ∨ v.2%3=2 by omega) with h'|h'|h'
    · rw [he 0 h']
      rw [if_pos (show (v.1%3=1 ∧ v.2%3=0) by omega),
        if_neg (show ¬((R v).1%3=1 ∧ (R v).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega),
        if_neg (show ¬((R (R v)).1%3=1 ∧ (R (R v)).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega)]
      all_goals simp
    · rw [he 1 h',hr,zpow_one]
      rw [if_neg (show ¬(v.1%3=1 ∧ v.2%3=0) by omega),
        if_neg (show ¬((R v).1%3=1 ∧ (R v).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega),
        if_pos (show ((R (R v)).1%3=1 ∧ (R (R v)).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega)]
      all_goals ring
    · rw [he 2 h',hr,show ((omegaCM*cubicChar p ρ ρ)^2)^(2:ℤ) = omegaCM*cubicChar p ρ ρ by
        norm_num; rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,hu,one_mul]]
      rw [if_neg (show ¬(v.1%3=1 ∧ v.2%3=0) by omega),
        if_pos (show ((R v).1%3=1 ∧ (R v).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega),
        if_neg (show ¬((R (R v)).1%3=1 ∧ (R (R v)).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega)]
      all_goals ring
  · rw [if_neg h0]
    rw [if_neg (show ¬(v.1%3=1 ∧ v.2%3=0) by omega),
        if_neg (show ¬((R v).1%3=1 ∧ (R v).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega),
        if_neg (show ¬((R (R v)).1%3=1 ∧ (R (R v)).2%3=0) by simp only [R,Equiv.coe_fn_mk];omega)]
    all_goals simp

private lemma CT_zero {p : ℕ} {ρ : ℤ} (h : splitData p ρ) (z : ℂ) :
    CT p ρ z 0 0 = 0 := by
  let f := fun v => twist3 z 0 0 v * cubicChar p ρ (sig ρ v)
  have e : (∑' v, f v) = -(∑' v, f v) := by
    conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq f]
    rw [← tsum_neg]
    refine tsum_congr fun v => ?_
    have h1 : Q (-v) = Q v := by simp [Q,normIndex]
    have h2 : sig ρ (-v) = -sig ρ v := by simp [sig,add_comm]
    simp [f,twist3,twist,h1,h2,char_neg h,L]; ring
  change (∑' v, f v) = 0
  linear_combination e/2

private lemma decompose {p : ℕ} {ρ : ℤ} (h : splitData p ρ)
    {r : ℤ} (hr : omegaCM^r = (omegaCM*cubicChar p ρ ρ)^2)
    (hu : (omegaCM*cubicChar p ρ ρ)^3 = 1)
    {z : ℂ} (hz : 0 < z.im) :
    ∑ i ∈ Finset.range 3, E (-i/3) * CT p ρ z i (i+r) = 9 * theta p ρ z := by
  let f := fun t => primaryCoefficient p ρ t * E (Q t*z)
  have hs : Summable f := sθ p ρ hz
  have ht : Summable (fun t => f (R t)) := R.summable_iff.mpr hs
  have hh : Summable (fun t => f (R (R t))) := R.summable_iff.mpr ht
  have hsum : (∑' v, (3:ℂ)*(f v + f (R v) + f (R (R v)))) = 9 * theta p ρ z := by
    rw [tsum_mul_left,(hs.add ht).tsum_add hh, hs.tsum_add ht, R.tsum_eq (fun t => f (R t)),
      R.tsum_eq f]
    change 3*((∑' v, f v) + (∑' v, f v) + (∑' v, f v)) = 9 * ∑' v, f v
    ring
  rw [← hsum]
  simp_rw [CT, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun (i : ℕ) _ => (sCT p ρ hz i (i+r)).mul_left (E (-i/3)))]
  apply tsum_congr
  intro v
  have e (i : ℕ) :
      E (-i/3) * (twist3 z i (i+r) v * cubicChar p ρ (sig ρ v)) =
      E ((((v.1+v.2-1:ℤ):ℂ))*i/3) * (E ((r:ℂ)*v.2/3)*raw p ρ z v) := by
    simp only [twist3,twist,raw,Int.cast_natCast,Int.cast_sub,Int.cast_add,Int.cast_one]
    have ee : E (Q v*z+i/3*v.1+((i:ℂ)+r)/3*v.2) =
        E ((v.1+v.2-1:ℂ)*i/3 + ((r:ℂ)*v.2/3 + Q v*z) - (-i/3)) := by
      congr 1; ring
    rw [ee]
    rw [show ∀ a b c d : ℂ, a*(b*c*d) = b*d*(a*c) by intros;ring,← eadd,
      add_sub_cancel, eadd,eadd]
    ring
  simp_rw [e]
  have ee := filter_exp (by decide : 0 < 3) (v.1+v.2-1)
  norm_num only [Nat.cast_ofNat] at ee
  rw [← Finset.sum_mul,ee]
  dsimp [f]
  have he := rot_sum h hr hu z v
  dsimp only at he
  rw [he]
  split <;> norm_num

private lemma modes {p : ℕ} {ρ : ℤ} (h : splitData p ρ) :
    ∃ r t : ℤ, (t = 1 ∨ t = 3) ∧ omegaCM^r = (omegaCM*cubicChar p ρ ρ)^2 ∧
    (omegaCM*cubicChar p ρ ρ)^3 = 1 ∧
    ∀ i : ℕ, i ∈ Finset.range 3 → (i = 0 ∧ r = 0) ∨ mode t i (i+r) 1 := by
  have : Fact p.Prime := ⟨h.1⟩
  have hn : (ρ:ZMod p) ≠ 0 := by
    intro e; have := rootquad h; simp [e] at this
  have hu : (omegaCM*cubicChar p ρ ρ)^3 = 1 := by rw [mul_pow,cube,char_cube hn,one_mul]
  have ht : ((omegaCM*cubicChar p ρ ρ)^2)^3=1 := by
    rw [← pow_mul,mul_comm (2:ℕ),pow_mul,hu,one_pow]
  rcases choices ht with e|e|e
  · refine ⟨0,1,.inl rfl,by simpa using e.symm,hu,?_⟩
    intro i hi; rw [Finset.mem_range] at hi; interval_cases i <;> norm_num [mode]
  · refine ⟨1,3,.inr rfl,by simpa using e.symm,hu,?_⟩
    intro i hi; rw [Finset.mem_range] at hi; interval_cases i <;> norm_num [mode]
  · refine ⟨2,3,.inr rfl,by simpa using e.symm,hu,?_⟩
    intro i hi; rw [Finset.mem_range] at hi; interval_cases i <;> norm_num [mode]

private lemma thetaMod {p : ℕ} {ρ : ℤ} (h : splitData p ρ) :
    ∃ t : ℤ, (t = 1 ∨ t = 3) ∧
    ∀ (a b k d : ℤ), a*d-b*(3*p*t*k)=1 → d%3=1 →
    ∀ z : ℂ, 0 < z.im →
    theta p ρ ((a*z+b)/(3*p*t*k*z+d)) =
      (3*p*t*k*z+d)^2 * (E (-k/3)*cubicChar p ρ d) * theta p ρ z := by
  obtain ⟨r,t,ht,hr,hu,hmo⟩ := modes h
  refine ⟨t,ht,?_⟩
  intro a b k d hd hd' z hz
  have he : a*d-3*b*(p*(t*k))=1 := by linear_combination hd
  have hz' := (im_mob hd hz).2
  push_cast at hz'
  apply mul_left_cancel₀ (by norm_num : (9:ℂ) ≠ 0)
  rw [← decompose h hr hu hz',mul_left_comm (9:ℂ) _ (theta p ρ z),← decompose h hr hu hz,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases hmo i hi with ⟨e,e'⟩|em
  · subst i r; simp [CT_zero h]
  have hm : mode (t*k) i (i+r) k := by
    obtain ⟨⟨u,eu⟩,⟨v,ev⟩,⟨w,ew⟩⟩ := em
    exact ⟨⟨k*u,by linear_combination k*eu⟩,⟨k*v,by linear_combination k*ev⟩,
      ⟨k*w,by linear_combination k*ew⟩⟩
  have ee := ctrans h he hd' hm hz
  push_cast at ee
  rw [show (3:ℂ)*p*t*k=3*(p*(t*k)) by ring,ee]
  ring

private lemma Fshift (p : ℕ) (ρ : ℤ) (z : ℂ) (j : ℤ) :
    F p ρ (z+j/3) = E (j/3)*F p ρ z := by
  rw [F,F,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  by_cases e : v.1%3=1 ∧ v.2%3=0
  · obtain ⟨a,ha⟩ : (3:ℤ) ∣ v.1-1 := by omega
    obtain ⟨b,hb⟩ : (3:ℤ) ∣ v.2 := by omega
    have h : (3:ℤ) ∣ normIndex v - 1 := by
      unfold normIndex
      rw [show v.1=3*a+1 by omega,hb]
      exact ⟨3*a^2+2*a-3*a*b-b+3*b^2,by ring⟩
    obtain ⟨n,hn⟩ := h
    have he : E (Q v*(z+j/3)) = E (j/3)*E (Q v*z) := by
      rw [← eadd]
      apply eperiod _ _ (j*n)
      unfold Q
      have h' : (normIndex v:ℂ)-1=3*n := by exact_mod_cast hn
      push_cast
      linear_combination (j:ℂ)/3*h'
    rw [term,term,he]
    ring
  · have hh : primaryCoefficient p ρ v = 0 := by rw [primaryCoefficient,if_neg e]
    simp [term,hh]

private def mob (a b c d : ℤ) (z : ℂ) : ℂ := (a*z+b)/(c*z+d)
private def Rel (f : ℂ → ℂ) (a b c d : ℤ) (u w : ℂ) : Prop :=
  a*d-b*c=1 ∧ ∀ z : ℂ, 0 < z.im → f (mob a b c d z) = u*f z+w

private lemma aff {p : ℕ} {ρ a b c d : ℤ} {u : ℂ} (hd : a*d-b*c=1)
    (he : ∀ z : ℂ, 0 < z.im → theta p ρ (mob a b c d z) = (c*z+d)^2*u*theta p ρ z) :
    ∃ w, Rel (F p ρ) a b c d u w := by
  let g := fun z => F p ρ (mob a b c d z) - u*F p ρ z
  have hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g 0 z := by
    intro z hz
    obtain ⟨hn,hm⟩ := im_mob hd hz
    have hder : HasDerivAt (mob a b c d) (1/(c*z+d)^2) z := by
      have hc : (a:ℂ)*d-b*c=1 := by exact_mod_cast hd
      convert! ((((hasDerivAt_id' z).const_mul (a:ℂ)).add_const (b:ℂ)).div
        (((hasDerivAt_id' z).const_mul (c:ℂ)).add_const (d:ℂ)) hn) using 1
      congr 1
      linear_combination -hc
    convert! ((dF p ρ hm).comp z hder).sub ((dF p ρ hz).const_mul u) using 1
    change 0 = (2 * (Real.pi:ℂ) * I)*theta p ρ (mob a b c d z)*(1/(c*z+d)^2)-u*((2 * (Real.pi:ℂ) * I)*theta p ρ z)
    rw [he z hz]
    field_simp
    ring
  refine ⟨g I,hd,fun z hz => sub_eq_iff_eq_add'.mp ?_⟩
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  exact ho.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (f := g) (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun {_} hz => (hg _ hz).deriv) hz (by simp)

section Relations
variable {f : ℂ → ℂ} {a b c d A B C D : ℤ} {u w t v : ℂ}

private lemma mob_mul (det : A*D-B*C=1) {z : ℂ} (hz : 0 < z.im) :
    mob (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D) z =
      mob a b c d (mob A B C D z) := by
  have hn := (im_mob det hz).1
  unfold mob
  push_cast
  symm
  rw [← mul_div_mul_right _ _ hn]
  congr 1 <;> rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn] <;> ring

private lemma Rel.mul (h : Rel f a b c d u w) (k : Rel f A B C D t v) :
    Rel f (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D) (u*t) (w+u*v) := by
  refine ⟨?_,fun z hz => ?_⟩
  · linear_combination (A*D-B*C)*h.1 + k.1
  rw [mob_mul k.1 hz, h.2 (mob A B C D z) (im_mob k.1 hz).2, k.2 z hz]
  ring

private lemma Rel.flip (h : Rel f a b c d u w) : Rel f (-a) (-b) (-c) (-d) u w := by
  refine ⟨by simpa using h.1,fun z hz => ?_⟩
  rw [show mob (-a) (-b) (-c) (-d) z = mob a b c d z by
    unfold mob; push_cast; rw [neg_mul, neg_mul,← neg_add, ← neg_add,neg_div_neg_eq]]
  exact h.2 z hz

private lemma Rel.inv (h : Rel f a b c d u w) (hu : u*t=1) :
    Rel f d (-b) (-c) a t (-t*w) := by
  have hd : d*a-(-b)*(-c)=1 := by linear_combination h.1
  refine ⟨hd,fun z hz => ?_⟩
  have he := h.2 (mob d (-b) (-c) a z) (im_mob hd hz).2
  rw [← mob_mul hd hz,show a*d+b*(-c)=1 by linear_combination h.1,
    show a*(-b)+b*a=0 by ring, show c*d+d*(-c)=0 by ring,
    show c*(-b)+d*a=1 by linear_combination h.1] at he
  rw [show mob 1 0 0 1 z = z by simp [mob]] at he
  linear_combination -t*he - f (mob d (-b) (-c) a z)*hu

private lemma Rel.diff (h : Rel f a b c d u w) (k : Rel f A B C D u v)
    (hu : u^3=1) :
    Rel f (a*D+b*(-C)) (a*(-B)+b*A) (c*D+d*(-C)) (c*(-B)+d*A) 1 (w-v) := by
  have he : u*u^2=1 := by linear_combination hu
  have e := h.mul (k.inv he)
  rw [he,show w+u*(-(u^2)*v)=w-v by linear_combination -v*hu] at e
  exact e

private def periods (f : ℂ → ℂ) (s : ℤ) : AddSubgroup ℂ where
  carrier := {w | ∃ a b c d : ℤ, 3*s ∣ c ∧ s ∣ d-1 ∧ Rel f a b c d 1 w}
  zero_mem' := ⟨1,0,0,1,dvd_zero _,by simp,by norm_num [Rel,mob]⟩
  add_mem' := by
    rintro w v ⟨a,b,c,d,hc,hd,h⟩ ⟨A,B,C,D,hC,hD,k⟩
    refine ⟨a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,dvd_add (dvd_mul_of_dvd_left hc A) (dvd_mul_of_dvd_right hC d),?_,?_⟩
    · rw [show c*B+d*D-1=c*B+(d-1)*D+(D-1) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) hc) B)
        (dvd_mul_of_dvd_left hd D)) hD
    · simpa only [one_mul] using h.mul k
  neg_mem' := by
    rintro w ⟨a,b,c,d,hc,hd,h⟩
    refine ⟨d,-b,-c,a,dvd_neg.mpr hc,?_,?_⟩
    · rw [show a-1=b*c-a*(d-1) by linear_combination h.1]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hc) b)
        (dvd_mul_of_dvd_right hd a)
    · simpa only [neg_mul,one_mul] using h.inv (t:=1) (by simp)

private lemma rel_diff {s : ℤ} (h : Rel f a b c d u w) (k : Rel f A B C D u v)
    (hu : u^3=1) (hc : 3*s ∣ c) (hC : 3*s ∣ C) (hd : s ∣ d-D) :
    w-v ∈ periods f s := by
  refine ⟨_,_,_,_,dvd_add (dvd_mul_of_dvd_left hc D)
    (dvd_mul_of_dvd_right (dvd_neg.mpr hC) d),?_,h.diff k hu⟩
  rw [show c*(-B)+d*A-1=c*(-B)+(d-D)*A+B*C by linear_combination k.1]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) hc) _)
    (dvd_mul_of_dvd_left hd _)) (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hC) _)

end Relations

private lemma e3m : E (-1/3) = omegaCM^2 := by
  have e : E (-1/3) = E ((2:ℤ)/3) := by apply eperiod _ _ (-1); norm_num
  rw [e,ee3]; norm_num

private lemma w2ne : omegaCM^2 ≠ 1 := by
  intro e; have := cube; rw [pow_succ,e,one_mul] at this; exact wne this

private structure Data (p : ℕ) (ρ : ℤ) where
  h : splitData p ρ
  s : ℤ
  j : ℤ
  sj : s = p*j
  j3 : 3 ∣ j
  small : 3*s ∣ (level p:ℤ)
  big : (level p:ℤ) ∣ 9*s
  normal : ∀ a b c d : ℤ, a*d-b*c=1 → 3*s ∣ c →
    ∃ w, Rel (F p ρ) a b c d (cubicChar p ρ d) w
  C : ℂ
  P : ℂ
  at0 : Rel (F p ρ) 1 0 s 1 (omegaCM^2) ((1-omegaCM^2)*C)
  atp : Rel (F p ρ) (1+s) (-j) (p*s) (1-s) (omegaCM^2) ((1-omegaCM^2)*P)

private lemma regular_d {a b c d : ℤ} (he : a*d-b*c=1) (hc : (3:ℤ) ∣ c) :
    d%3=1 ∨ (-d)%3=1 := by
  have h : ¬ (3:ℤ) ∣ d := by
    intro hd
    have := dvd_sub (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_right hc b)
    omega
  omega

private lemma getData {p : ℕ} {ρ : ℤ} (h : splitData p ρ) : Nonempty (Data p ρ) := by
  obtain ⟨t,ht,hm⟩ := thetaMod h
  let s := 3*(p:ℤ)*t
  have hs : (3:ℤ) ∣ s := ⟨p*t,by unfold s; ring⟩
  have hr (a b c d k : ℤ) (he : a*d-b*c=1) (hc : c=s*k) (hd : d%3=1) :
      ∃ w, Rel (F p ρ) a b c d (E (-k/3)*cubicChar p ρ d) w := by
    subst c
    apply aff he
    intro z hz
    unfold mob s
    push_cast
    exact hm a b k d he hd z hz
  have hn (a b c d : ℤ) (he : a*d-b*c=1) (hc : 3*s ∣ c) (hd : d%3=1) :
      ∃ w, Rel (F p ρ) a b c d (cubicChar p ρ d) w := by
    obtain ⟨k,hk⟩ := hc
    have aux := hr a b c d (3*k) he (by rw [hk]; ring) hd
    rw [show -((3*k:ℤ):ℂ)/3 = ((-k:ℤ):ℂ) by push_cast; ring, eint,one_mul] at aux
    exact aux
  have n (a b c d : ℤ) (he : a*d-b*c=1) (hc : 3*s ∣ c) :
      ∃ w, Rel (F p ρ) a b c d (cubicChar p ρ d) w := by
    rcases regular_d he (dvd_trans (dvd_mul_right _ _) hc) with hd|hd
    · exact hn a b c d he hc hd
    obtain ⟨w,hw⟩ := hn (-a) (-b) (-c) (-d) (by simpa using he) (dvd_neg.mpr hc) hd
    exact ⟨w,by simpa only [neg_neg,char_neg h] using hw.flip⟩
  obtain ⟨u,hu⟩ := hr 1 0 s 1 1 (by ring) (by ring) (by decide)
  rw [Int.cast_one,e3m,char_one h,mul_one] at hu
  have ej : (3*t:ℤ)*p=s := by unfold s; ring
  obtain ⟨v,hv⟩ := hr (1+s) (-(3*t)) (p*s) (1-s) p
    (by linear_combination s*ej) (by ring) (by omega)
  have hc : cubicChar p ρ (1-s) = 1 := by
    rw [char_congr (y:=1) (by simp [s]),char_one h]
  have ep : E (-((p:ℤ):ℂ)/3) = omegaCM^2 := by
    rw [← e3m]
    apply eperiod _ _ (-((p:ℤ)/3))
    have e : (p:ℂ) = 3*(((p:ℤ)/3:ℤ):ℂ)+1 := by
      exact_mod_cast (show (p:ℤ) = 3*((p:ℤ)/3)+1 by have := h.2.1; omega)
    push_cast
    linear_combination -e/3
  rw [ep,hc,mul_one] at hv
  have hne := sub_ne_zero.mpr (Ne.symm w2ne)
  refine ⟨⟨h,s,3*t,by rw [mul_comm]; exact ej.symm,dvd_mul_right _ _,?_,?_,n,
    u/(1-omegaCM^2),v/(1-omegaCM^2),?_,?_⟩⟩
  · unfold level s
    push_cast
    rcases ht with rfl|rfl
    · exact ⟨3,by ring⟩
    · exact ⟨1,by ring⟩
  · unfold level s
    push_cast
    exact ⟨t,by ring⟩
  · rwa [mul_div_cancel₀ _ hne]
  · rwa [mul_div_cancel₀ _ hne]

namespace Data

variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)

private lemma s3 : 3 ∣ D.s := D.sj.symm ▸ dvd_mul_of_dvd_right D.j3 _
private lemma sp : (p:ℤ) ∣ D.s := ⟨_,D.sj⟩
private lemma s27 : D.s ∣ (level p:ℤ) := dvd_trans (dvd_mul_left _ _) D.small

private lemma rcube {a b c d : ℤ} (he : a*d-b*c=1) (hc : 3*D.s ∣ c) :
    cubicChar p ρ d ^ 3 = 1 := by
  apply char_cube
  intro e
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  have h1 := dvd_sub (dvd_mul_of_dvd_right e a)
    (dvd_mul_of_dvd_right (dvd_trans D.sp (dvd_trans (dvd_mul_left _ _) hc)) b)
  rw [he] at h1
  have h2 : p ∣ 1 := by exact_mod_cast h1
  exact D.h.1.not_dvd_one h2

private lemma same {d e : ℤ} (h : D.s ∣ d-e) :
    cubicChar p ρ d = cubicChar p ρ e := by
  apply char_congr
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_trans D.sp h

private lemma third {a b c d : ℤ} {u w : ℂ} (hc : 3*D.s ∣ c) (h : Rel (F p ρ) a b c d u w) :
    ∃ A B C E' : ℤ, 3*D.s ∣ C ∧ D.s ∣ E'-d ∧ C=c ∧ 3*(d-E')=c ∧ Rel (F p ρ) A B C E' u (omegaCM*w) := by
  obtain ⟨r,hr⟩ := hc
  let k := D.s*r
  have hck : c=3*k := by rw [hr]; unfold k;ring
  have hk : 3 ∣ k := dvd_mul_of_dvd_left D.s3 _
  have ha : 3 ∣ d-a := by
    have he : 3 ∣ a*d-1 := by
      rw [show a*d-1=b*c by linear_combination h.1,hck]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hd : 3 ∣ d*d-1 := by
      rcases regular_d h.1 (dvd_trans (dvd_mul_right _ _) ⟨r,hr⟩) with e|e
      · exact (show 3 ∣ d-1 by omega).trans (show d-1 ∣ d*d-1 by exact ⟨d+1,by ring⟩)
      · exact (show 3 ∣ d+1 by omega).trans (show d+1 ∣ d*d-1 by exact ⟨d-1,by ring⟩)
    rw [show d-a=a*(d*d-1)-d*(a*d-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right he _)
  obtain ⟨j,hj⟩ := dvd_sub ha hk
  refine ⟨a+k,b+j,c,d-k,⟨r,hr⟩,?_,rfl,by linear_combination -hck,?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · have := h.1
    rw [hck] at this ⊢
    linear_combination this + k*hj
  · intro z hz
    have h1 : 0 < (z-1/3).im := by simpa
    have hn := (im_mob h.1 h1).1
    have ec : mob (a+k) (b+j) c (d-k) z = mob a b c d (z-1/3)+1/3 := by
      have ha' : (c:ℂ) = 3*k := by exact_mod_cast hck
      have hj' : (d:ℂ)-a-k=3*j := by exact_mod_cast hj
      unfold mob
      push_cast
      rw [show (c:ℂ)*z+(d-k) = c*(z-1/3)+d by linear_combination ha'/3]
      rw [div_eq_iff hn,add_mul _ (1/3:ℂ),div_mul_cancel₀ _ hn]
      linear_combination -(z-1/3)/3*ha' - hj'/3
    have es (x : ℂ) : F p ρ (x+1/3) = omegaCM*F p ρ x := by
      simpa [E,omegaCM,div_eq_mul_inv] using Fshift p ρ x 1
    rw [ec,es,h.2 _ h1]
    have ez := es (z-1/3)
    rw [sub_add_cancel] at ez
    rw [ez]; ring

private lemma stable : ∀ w ∈ periods (F p ρ) D.s, omegaCM*w ∈ periods (F p ρ) D.s := by
  rintro w ⟨a,b,c,d,hc,hd,hw⟩
  obtain ⟨A,B,C,e,hC,he,_,_,h⟩ := D.third hc hw
  exact ⟨A,B,C,e,hC,by simpa using dvd_add he hd,h⟩

private lemma torsion {a b c d : ℤ} {w : ℂ} (hc : 3*D.s ∣ c)
    (h : Rel (F p ρ) a b c d (cubicChar p ρ d) w) :
    (1-omegaCM)*w ∈ periods (F p ρ) D.s := by
  obtain ⟨A,B,C,e,hC,he,_,_,h'⟩ := D.third hc h
  rw [sub_mul,one_mul]
  exact rel_diff h h' (D.rcube h.1 hc) hc hC (by simpa using dvd_neg.mpr he)

private lemma align : (1-omegaCM)*(D.P-D.C) ∈ periods (F p ρ) D.s := by
  have hp : 3 ∣ (p:ℤ)-1 := by have := D.h.2.1; omega
  have hr := D.atp.diff D.at0 (by rw [← pow_mul,mul_comm (2:ℕ), pow_mul,cube,one_pow])
  have he : ((1-omegaCM^2)*D.P - (1-omegaCM^2)*D.C) ∈ periods (F p ρ) D.s := by
    refine ⟨_,_,_,_,?_,?_,hr⟩
    · rw [show (p:ℤ)*D.s*1+(1-D.s)*(-D.s)=(p-1+D.s)*D.s by ring]
      exact mul_dvd_mul (dvd_add hp D.s3) dvd_rfl
    · simp
  convert (periods (F p ρ) D.s).neg_mem (D.stable _ he) using 1
  linear_combination -(D.P-D.C)*cube

end Data

private def ax (m n : ℤ) (z : ℂ) := ((n:ℂ) + -1/z)/m
private lemma ax_pos {m : ℤ} (hm : 0 < m) (n : ℤ) {z : ℂ} (hz : 0 < z.im) :
    0 < (ax m n z).im := by
  unfold ax
  rw [← ofReal_intCast m,div_ofReal_im,add_im,intCast_im,zero_add]
  exact div_pos (dual_im hz) (by exact_mod_cast hm)

private lemma ax_map {m k n a b u : ℤ} (hm : 0 < m) (hk : 0 < k)
    (ha : a+b*m=n) (he : a*k-n*u=1)
    {z : ℂ} (hz : 0 < z.im) :
    mob a b (m*u) (k-u) (ax m 1 z) = ax (m*k) n (k*z-u) := by
  have hd : a*(k-u)-b*(m*u)=1 := by linear_combination he-u*ha
  have hn := (im_mob hd (ax_pos hm 1 hz)).1
  have hn' : (k:ℂ)*z-u ≠ 0 := upper_ne (by
    simp only [sub_im,mul_im,intCast_im,intCast_re,zero_mul,add_zero,sub_zero]
    exact mul_pos (by exact_mod_cast hk) hz)
  have h1 : (a:ℂ)+b*m=n := by exact_mod_cast ha
  have h2 : (a:ℂ)*k-n*u=1 := by exact_mod_cast he
  have h3 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h4 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h5 := upper_ne hz
  unfold mob
  rw [div_eq_iff hn]
  unfold ax
  push_cast
  field_simp
  linear_combination z*(k:ℂ)*h1 - h2 + mul_inv_cancel₀ hn'

private def Step (f : ℂ → ℂ) (x y C : ℂ) : Prop :=
  f y = omegaCM^2*f x + (1-omegaCM^2)*C

private def Frame (f : ℂ → ℂ) (m H : ℤ) (C : ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → Step f (ax m 1 z) (ax m 1 (z+H)) C

private lemma frame_iter {f : ℂ → ℂ} {m H : ℤ} {C : ℂ} (e : Frame f m H C)
    {z : ℂ} (hz : 0 < z.im) (l : ℕ) (hl : l%3=2) :
    Step f (ax m 1 z) (ax m 1 (z+(l:ℂ)^2*H)) C := by
  have aux (n : ℕ) : f (ax m 1 (z+n*H)) = (omegaCM^2)^n * (f (ax m 1 z)-C)+C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show z+((n:ℂ)+1)*H=z+n*H+H by ring,
        show f (ax m 1 (z+n*H+H)) = _ from e (z+n*H) (by simpa using hz), ih,pow_succ]
      ring
  have he : l^2%3=1 := by rw [Nat.pow_mod,hl]
  have et : (omegaCM^2)^3=1 := by rw [← pow_mul,mul_comm (2:ℕ),pow_mul,cube,one_pow]
  have eu : (omegaCM^2)^(l^2)=omegaCM^2 := by
    conv_lhs => rw [← Nat.mod_add_div (l^2) 3,he,pow_add,pow_mul,et,one_pow,mul_one,pow_one]
  have eq := aux (l^2)
  rw [eu,Nat.cast_pow] at eq
  unfold Step
  rw [eq]; ring

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)
private lemma frame0 : Frame (F p ρ) 1 (-D.s) D.C := by
  intro z hz
  have ep (x : ℂ) : F p ρ (ax 1 1 x) = F p ρ (-1/x) := by
    have e := Fshift p ρ (-1/x) 3
    rw [show ((3:ℤ):ℂ)/3=((1:ℤ):ℂ) by norm_num,eint,one_mul] at e
    simpa [ax, add_comm] using e
  unfold Step
  rw [ep,ep,← D.at0.2 _ (dual_im hz)]
  have hn := upper_ne hz
  have hn' : z-D.s ≠ 0 := upper_ne (by simpa using hz)
  rw [Int.cast_neg,← sub_eq_add_neg]
  congr 1
  unfold mob
  push_cast
  rw [show (D.s:ℂ)*(-1/z)+1 = (z-D.s)/z by field_simp;ring]
  field_simp
  ring

private lemma frameP : Frame (F p ρ) p (-D.s) D.P := by
  intro z hz
  have h : (0:ℤ) < p := by exact_mod_cast D.h.1.pos
  have e := ax_map (u:= D.s) (a:=1+D.s) (b:= -D.j) (n:=1) h (show (0:ℤ)<1 by decide)
    (by linear_combination D.sj) (by ring) hz
  simp only [mul_one,Int.cast_one,one_mul] at e
  have q := D.atp.2 _ (ax_pos h 1 hz)
  rw [e] at q
  simpa only [Step,Int.cast_neg,sub_eq_add_neg] using q
end Data

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)

private def Dia (d : ℤ) (w : ℂ) : Prop :=
  ∃ a b c e : ℤ, 3*D.s ∣ c ∧ D.s ∣ e-d ∧ Rel (F p ρ) a b c e (cubicChar p ρ d) w

private lemma dia_diff {d : ℤ} {v w : ℂ} (h : D.Dia d v) (h' : D.Dia d w) :
    v-w ∈ periods (F p ρ) D.s := by
  obtain ⟨a,b,c,e,hc,he,h⟩ := h
  obtain ⟨A,B,C,E',hC,hE,h'⟩ := h'
  have hu := D.rcube h.1 hc
  rw [D.same he] at hu
  exact rel_diff h h' hu hc hC (by simpa using dvd_sub he hE)

private lemma dia_mul {d e : ℤ} {v w : ℂ} (h : D.Dia d v) (h' : D.Dia e w)
    (he : D.s ∣ d*e-1) : v+cubicChar p ρ d*w ∈ periods (F p ρ) D.s := by
  obtain ⟨a,b,c,r,hc,hr,h⟩ := h
  obtain ⟨A,B,C,t,hC,ht,h'⟩ := h'
  have hr' := h.mul h'
  rw [← char_mul D.h,D.same he,char_one D.h] at hr'
  refine ⟨_,_,_,_,dvd_add (dvd_mul_of_dvd_left hc A) (dvd_mul_of_dvd_right hC r),?_,hr'⟩
  rw [show c*B+r*t-1 = c*B+(r-d)*t+d*(t-e)+(d*e-1) by ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) hc) _)
    (dvd_mul_of_dvd_left hr _)) (dvd_mul_of_dvd_right ht _)) he

private lemma dia_tor {d : ℤ} {v : ℂ} (h : D.Dia d v) : (1-omegaCM)*v ∈ periods (F p ρ) D.s := by
  obtain ⟨a,b,c,r,hc,hr,h⟩ := h
  rw [← D.same hr] at h
  exact D.torsion hc h

private lemma dia_congr {d e : ℤ} {v : ℂ} (h : D.Dia d v) (he : D.s ∣ d-e) : D.Dia e v := by
  obtain ⟨a,b,c,r,hc,hr,h⟩ := h
  rw [D.same he] at h
  exact ⟨a,b,c,r,hc,by simpa using dvd_add hr he,h⟩

private lemma dia_one : D.Dia 1 0 := by
  refine ⟨1,0,0,1,dvd_zero _,by simp,?_⟩
  simp [Rel,mob,char_one D.h]

private lemma transport {m H k n : ℤ} {C : ℂ} (hm : 0 < m) (hk : 0 < k)
    (hs : D.s=m*H)
    (cop : IsCoprime (k*m) (n*(3*H))) :
    ∃ d : ℤ, ∃ w : ℂ, D.Dia d w ∧ H ∣ d-k ∧ m ∣ n*d-1 ∧
    ∀ z : ℂ, 0 < z.im → ∀ R : ℂ, R.im = 0 →
      (∀ x : ℂ, 0 < x.im → Step (F p ρ) (ax m 1 x) (ax m 1 (x+R)) C) →
      Step (F p ρ) (ax (m*k) n z) (ax (m*k) n (z+k*R)) (cubicChar p ρ d*C+w) := by
  obtain ⟨x,y,hxy⟩ := cop
  let b := x*(n*k-1)
  let a := n-b*m
  let u := (3*H)*y*(n*k-1)
  have ha : a+b*m=n := sub_add_cancel _ _
  have he : a*k-n*u=1 := by
    unfold a b u
    linear_combination -(n*k-1)*hxy
  have hd : a*(k-u)-b*(m*u)=1 := by linear_combination he-u*ha
  have hc : 3*D.s ∣ m*u := ⟨y*(n*k-1),by rw [hs]; unfold u; ring⟩
  obtain ⟨w,hw⟩ := D.normal _ _ _ _ hd hc
  refine ⟨k-u,w,⟨a,b,m*u,k-u,hc,by simp,hw⟩,⟨-3*y*(n*k-1),by unfold u; ring⟩,
    ⟨b*k,by linear_combination he-k*ha⟩,?_⟩
  intro z hz R hR hstep
  let t := (z+u)/k
  have ht : 0 < t.im := by
    unfold t
    rw [← ofReal_intCast k,div_ofReal_im,add_im,intCast_im,add_zero]
    exact div_pos hz (by exact_mod_cast hk)
  have ht' : 0 < (t+R).im := by simpa [hR]
  have h1 := hw.2 _ (ax_pos hm 1 ht)
  have h2 := hw.2 _ (ax_pos hm 1 ht')
  have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ax_map hm hk ha he ht,show (k:ℂ)*t-u=z by unfold t;field_simp;ring] at h1
  rw [ax_map hm hk ha he ht',show (k:ℂ)*(t+R)-u=z+k*R by unfold t;field_simp;ring] at h2
  have h3 := hstep t ht
  unfold Step at h3 ⊢
  rw [h1,h2,h3]; ring
end Data

private lemma sum_step {p l : ℕ} {ρ : ℤ} {X Y U V R : ℂ} {M : AddSubgroup ℂ}
    (h : splitData p ρ) (hl : l.Prime) (hm : l%3=2)
    (hX : 0 < X.im) (hY : 0 < Y.im)
    (hu : Step (F p ρ) (X/l) (Y/l) U)
    (hv : Step (F p ρ) (l*X) (l*Y) V)
    (hr : ∀ i ∈ (Finset.range l).erase 0, ∃ W : ℂ, W-R ∈ M ∧
      Step (F p ρ) ((X+i)/l) ((Y+i)/l) W) :
    U+cubicChar p ρ l*V+((l:ℂ)-1)*R ∈ M := by
  let S := (Finset.range l).erase 0
  choose! W hW eW using hr
  have eq (Z : ℂ) (hz : 0 < Z.im) :
      (∑ i ∈ S, F p ρ ((Z+i)/l))+F p ρ (Z/l) = -cubicChar p ρ l*F p ρ (l*Z) := by
    have he := hecke h hl hm hz
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hl.pos)] at he
    simpa [S] using he
  have hs : (∑ i ∈ S, F p ρ ((Y+i)/l)) =
      omegaCM^2*(∑ i ∈ S, F p ρ ((X+i)/l))+(1-omegaCM^2)*(∑ i ∈ S, W i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl eW
  have he := eq Y hY
  unfold Step at hu hv
  rw [hs,hu,hv] at he
  have heq : U+cubicChar p ρ l*V+(∑ i ∈ S, W i) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm w2ne))
    linear_combination he - omegaCM^2*eq X hX
  have hc : (S.card:ℂ) = (l:ℂ)-1 := by
    rw [show S.card=l-1 by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hl.pos),Finset.card_range],
      Nat.cast_sub hl.pos,Nat.cast_one]
  have hh : (∑ i ∈ S, (W i-R)) ∈ M := by apply M.sum_mem; exact hW
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,hc] at hh
  convert M.neg_mem hh using 1
  linear_combination heq

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)
private lemma record_hecke {m H : ℤ} {C R : ℂ} {l : ℕ}
    (hm : 0 < m) (hH : IsCoprime m (3*H))
    (hs : D.s=m*H) (fr : Frame (F p ρ) m (-D.s) C)
    (hl : l.Prime) (hl2 : l%3=2) (hcop : IsCoprime (l:ℤ) (3*D.s))
    (reg : ∀ d w, D.Dia d w → H ∣ d-l → m ∣ d-1 →
      cubicChar p ρ d*C+w-R ∈ periods (F p ρ) D.s) :
    ∃ u v : ℤ, ∃ x y : ℂ, D.Dia u x ∧ D.Dia v y ∧ H ∣ u-1 ∧ H ∣ v-1 ∧
      m ∣ u-l ∧ m ∣ (l:ℤ)*v-1 ∧
      cubicChar p ρ u*C+x+cubicChar p ρ l*(cubicChar p ρ v*C+y)+((l:ℂ)-1)*R ∈
        periods (F p ρ) D.s := by
  rw [hs,show 3*(m*H)=m*(3*H) by ring] at hcop
  have hLm := hcop.of_mul_right_left
  have hLH := hcop.of_mul_right_right
  obtain ⟨n,t,hnt⟩ := hcop.of_mul_right_left
  have hn : IsCoprime m n := ⟨t,l,by linear_combination hnt⟩
  let Z := I+(l:ℂ)*((-D.s:ℤ):ℂ)
  let X := ax m ((l:ℤ)*n) I
  let Y := ax m ((l:ℤ)*n) Z
  have hZ : 0 < Z.im := by simp [Z]
  have hX : 0 < X.im := ax_pos hm _ (by simp)
  have hY : 0 < Y.im := ax_pos hm _ hZ
  have nl : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have nm : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ip := I_ne_zero
  have zp := upper_ne hZ
  obtain ⟨u,x,hu,huH,hum,tu⟩ := D.transport (C:=C) hm (show (0:ℤ)<1 by decide) hs
    (isCoprime_one_left.mul_left (hn.mul_right hH))
  obtain ⟨v,y,hv,hvH,hvm,tv⟩ := D.transport (C:=C) hm (show (0:ℤ)<1 by decide) hs
    (isCoprime_one_left.mul_left ((hLm.symm.mul_right (hLm.symm.mul_right hn)).mul_right hH))
  have hu' : m ∣ u-l := by
    rw [show u-l=(l:ℤ)*(n*u-1)+u*t*m by linear_combination -u*hnt]
    exact dvd_add (dvd_mul_of_dvd_right hum _) (dvd_mul_left _ _)
  have hv' : m ∣ (l:ℤ)*v-1 := by
    rw [show (l:ℤ)*v-1=l*(l*n)*v-1+l*t*v*m by linear_combination -(l:ℤ)*v*hnt]
    exact dvd_add hvm (dvd_mul_left _ _)
  refine ⟨u,v,x,y,hu,hv,huH,hvH,hu',hv',sum_step D.h hl hl2 hX hY ?_ ?_ ?_⟩
  · have hh := tu ((l:ℂ)*I) (by simpa using (Nat.cast_pos.mpr hl.pos : (0:ℝ)<l))
      ((l:ℂ)^2*((-D.s:ℤ):ℂ)) (by simp [sq]) (fun _ hz => frame_iter fr hz l hl2)
    rw [show X/l=ax (m*1) n (l*I) by unfold X ax;push_cast;field_simp,
      show Y/l=ax (m*1) n (l*I+((1:ℤ):ℂ)*((l:ℂ)^2*((-D.s:ℤ):ℂ))) by
        rw [show (l:ℂ)*I+((1:ℤ):ℂ)*((l:ℂ)^2*((-D.s:ℤ):ℂ))=l*Z by unfold Z;push_cast;ring]
        unfold Y ax;push_cast;field_simp]
    exact hh
  · have hlp : (0:ℝ)<l := by exact_mod_cast hl.pos
    have hpos : 0 < (I/l).im := by rw [← ofReal_natCast,div_ofReal_im];simpa using hl.pos
    have hh := tv (I/l) hpos ((-D.s:ℤ):ℂ) (by simp) fr
    rw [show (l:ℂ)*X=ax (m*1) (l*(l*n)) (I/l) by unfold X ax;push_cast;field_simp,
      show (l:ℂ)*Y=ax (m*1) (l*(l*n)) (I/l+((1:ℤ):ℂ)*((-D.s:ℤ):ℂ)) by
        rw [show I/l+((1:ℤ):ℂ)*((-D.s:ℤ):ℂ)=Z/l by unfold Z;push_cast;field_simp]
        unfold Y ax;push_cast;field_simp]
    exact hh
  · intro i hi
    obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
    have hi' := Finset.mem_range.mp hi
    have hli : IsCoprime (l:ℤ) (i:ℤ) := Nat.isCoprime_iff_coprime.mpr
      (hl.coprime_iff_not_dvd.mpr (fun e => hi'.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) e)))
    let N : ℤ := l*n+m*i
    have hLN : IsCoprime (l:ℤ) N := by
      obtain ⟨a,b,hab⟩ := hLm.mul_right hli
      exact ⟨a-b*n,b,by unfold N;linear_combination hab⟩
    have hmN : IsCoprime m N := ⟨t-i,1,by unfold N;linear_combination hnt⟩
    obtain ⟨d,w,hw,hdH,hdm,tw⟩ := D.transport (C:=C) hm
      (show (0:ℤ)<l by exact_mod_cast hl.pos) hs
      ((hLN.mul_right hLH).mul_left (hmN.mul_right hH))
    have hd' : m ∣ d-1 := by
      rw [show d-1=N*d-1+(t-i)*d*m by unfold N; linear_combination -d*hnt]
      exact dvd_add hdm (dvd_mul_left _ _)
    refine ⟨_,reg d w hw hdH hd',?_⟩
    have hh := tw I (by simp) ((-D.s:ℤ):ℂ) (by simp) fr
    rw [show (X+i)/l=ax (m*l) N I by unfold X ax N;push_cast;field_simp;ring,
      show (Y+i)/l=ax (m*l) N Z by unfold Y ax N;push_cast;field_simp;ring]
    simpa only [Int.cast_natCast,Z] using hh
end Data

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)
include D in
private lemma cop27 : IsCoprime (p:ℤ) 27 := by
  have hc : p.Coprime 3 := Nat.coprime_comm.mp
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by have := D.h.2.1; omega))
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr
    (show p.Coprime 27 from (Nat.coprime_pow_right_iff (by decide : 0<3) p 3).mpr hc)

private lemma j27 : 3*D.j ∣ 27 := by
  have h := D.small
  unfold level at h
  rw [D.sj] at h
  push_cast at h
  rw [show 3*((p:ℤ)*D.j)=(3*D.j)*p by ring] at h
  exact (mul_dvd_mul_iff_right (by exact_mod_cast D.h.1.ne_zero : (p:ℤ) ≠ 0)).mp h

private lemma select_prime {a : ℤ} (ha : a%3=2) (hc : IsCoprime a (level p:ℤ)) :
    ∃ l : ℕ, l.Prime ∧ l%3=2 ∧ IsCoprime (l:ℤ) (3*D.s) ∧ (level p:ℤ) ∣ (l:ℤ)-a := by
  have hn : level p ≠ 0 := mul_ne_zero (by decide) D.h.1.ne_zero
  obtain ⟨l,hgt,hl,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq (level p) hn hc
  have he := Int.modEq_iff_dvd.mp e.symm
  have hd : (3:ℤ) ∣ (l:ℤ)-a := (dvd_trans D.s3 D.s27).trans he
  have hcop := Nat.isCoprime_iff_coprime.mpr (hl.coprime_iff_not_dvd.mpr
    (show ¬ l ∣ level p from fun h => hgt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)))
  exact ⟨l,hl,by omega,hcop.of_isCoprime_of_dvd_right D.small,he⟩

private lemma special : ∃ l : ℕ, l.Prime ∧ l%3=2 ∧ IsCoprime (l:ℤ) (3*D.s) ∧
    (27:ℤ) ∣ (l:ℤ)+1 ∧ cubicChar p ρ l ≠ 1 := by
  have : Fact p.Prime := ⟨D.h.1⟩
  obtain ⟨r,hr,hr'⟩ := char_nontrivial D.h
  obtain ⟨x,y,hxy⟩ := D.cop27
  let a := r-(r+1)*x*p
  have ha : (27:ℤ) ∣ a+1 := ⟨(r+1)*y,by unfold a; linear_combination -(r+1)*hxy⟩
  have hc : IsCoprime a 27 := by
    obtain ⟨b,hb⟩ := ha
    exact ⟨-1,b,by linear_combination -hb⟩
  have hc' : IsCoprime a (p:ℤ) := by
    apply IsCoprime.symm
    rw [← ZMod.coe_int_isUnit_iff_isCoprime]
    simpa [a] using (isUnit_iff_ne_zero.mpr hr)
  have hca : IsCoprime a (level p:ℤ) := by simpa [level] using hc.mul_right hc'
  obtain ⟨l,hl,hm,hcop,he⟩ := D.select_prime (by omega : a%3=2) hca
  have he' : (p:ℤ) ∣ (l:ℤ)-a := dvd_trans (dvd_trans D.sp D.s27) he
  have ha' : ((l:ℤ):ZMod p)=a := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact he'
  refine ⟨l,hl,hm,hcop,?_,?_⟩
  · have hd : (27:ℤ) ∣ (level p:ℤ) := by simp [level]
    rw [show (l:ℤ)+1=(l-a)+(a+1) by ring]
    exact dvd_add (dvd_trans hd he) ha
  · rw [char_congr ha',char_congr (y:=r) (by simp [a])]
    exact hr'
end Data

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)

private lemma chi_mod {d e : ℤ} (h : (p:ℤ) ∣ d-e) :
    cubicChar p ρ d = cubicChar p ρ e := by
  apply char_congr
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

private lemma atP_relation {l : ℕ} (hl : l.Prime) (hl2 : l%3=2) (hcop : IsCoprime (l:ℤ) (3*D.s))
    (hl27 : (27:ℤ) ∣ (l:ℤ)+1) :
    ((l:ℂ)+cubicChar p ρ l)*D.P ∈ periods (F p ρ) D.s := by
  have hp : (0:ℤ)<p := by exact_mod_cast D.h.1.pos
  have hc := D.cop27.of_isCoprime_of_dvd_right D.j27
  have cj := hc.of_mul_right_right
  have hr (d : ℤ) (w : ℂ) (hw : D.Dia d w) (hj : D.j ∣ d-l) (hd : (p:ℤ) ∣ d-1) :
      cubicChar p ρ d*D.P+w-D.P ∈ periods (F p ρ) D.s := by
    have hχ : cubicChar p ρ d=1 := (chi_mod hd).trans (char_one D.h)
    have hj' : D.j ∣ d+1 := by
      rw [show d+1=d-l+((l:ℤ)+1) by ring]
      exact dvd_add hj (dvd_trans (dvd_trans (dvd_mul_left _ _) D.j27) hl27)
    have h2 : D.s ∣ d*d-1 := by
      rw [D.sj,show d*d-1=(d-1)*(d+1) by ring]
      exact cj.mul_dvd (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hj' _)
    have h3 := kill D.stable (D.dia_tor hw)
    have h4 := D.dia_mul hw hw h2
    rw [hχ] at h4 ⊢
    convert (periods (F p ρ) D.s).sub_mem h3 h4 using 1
    ring
  obtain ⟨u,v,x,y,hu,hv,hu1,hv1,hul,hlv,he⟩ :=
    D.record_hecke hp hc D.sj D.frameP hl hl2 hcop hr
  have he' : D.s ∣ u*v-1 := by
    rw [D.sj]
    apply cj.mul_dvd
    · rw [show u*v-1=(u-l)*v+((l:ℤ)*v-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hul _) hlv
    rw [show u*v-1=(u-1)*v+(v-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu1 _) hv1
  have hh := D.dia_mul hu hv he'
  have hu' := chi_mod (ρ:=ρ) hul
  have hm : cubicChar p ρ l*cubicChar p ρ v=1 := by
    rw [← hu',← char_mul D.h,D.same he',char_one D.h]
  rw [hu'] at hh he
  convert (periods (F p ρ) D.s).sub_mem he hh using 1
  linear_combination -D.P*hm

private lemma atC_relation {l : ℕ} (hl : l.Prime) (hl2 : l%3=2) (hcop : IsCoprime (l:ℤ) (3*D.s))
    {w : ℂ} (hw : D.Dia l w) :
    (1+(l:ℂ)*cubicChar p ρ l)*D.C+((l:ℂ)-1)*w ∈ periods (F p ρ) D.s := by
  have hr (d : ℤ) (z : ℂ) (hz : D.Dia d z) (hd : D.s ∣ d-l) (_ : (1:ℤ) ∣ d-1) :
      cubicChar p ρ d*D.C+z-(cubicChar p ρ l*D.C+w) ∈ periods (F p ρ) D.s := by
    rw [D.same hd,add_sub_add_left_eq_sub]
    exact D.dia_diff (D.dia_congr hz hd) hw
  obtain ⟨u,v,x,y,hu,hv,hu1,hv1,_,_,he⟩ :=
    D.record_hecke (by decide : (0:ℤ)<1) isCoprime_one_left (one_mul D.s).symm
      D.frame0 hl hl2 hcop hr
  have hx := D.dia_diff (D.dia_congr hu hu1) D.dia_one
  have hy := D.dia_diff (D.dia_congr hv hv1) D.dia_one
  have h3 : cubicChar p ρ l ^ 3 = 1 := by
    obtain ⟨a,b,c,d,hc,hd,h⟩ := hw
    rw [← D.same hd]
    exact D.rcube h.1 hc
  rw [D.same hu1,D.same hv1,char_one D.h] at he
  convert (periods (F p ρ) D.s).sub_mem ((periods (F p ρ) D.s).sub_mem he hx)
    (rot D.stable hy h3) using 1
  ring

private lemma dia_inert {d : ℤ} {w : ℂ} (hd : d%3=2) (hc : IsCoprime d (level p:ℤ))
    (hw : D.Dia d w) : w ∈ periods (F p ρ) D.s := by
  obtain ⟨q,hq,hq2,cq,hq27,hn⟩ := D.special
  have h3 : cubicChar p ρ q ^ 3 = 1 := by
    apply char_cube
    intro he
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
    obtain ⟨x,y,h⟩ := cq
    have he' : (p:ℤ) ∣ 1 := by
      rw [← h]
      exact dvd_add (dvd_mul_of_dvd_right he _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right D.sp _) _)
    exact D.h.1.not_dvd_one (by exact_mod_cast he')
  have hp := D.atP_relation hq hq2 cq hq27
  rw [← Int.cast_natCast] at hp
  obtain ⟨k,hk,hk1,hk3⟩ := eliminate D.stable (by omega : (q:ℤ)%3=2) h3 hn hp D.align
  obtain ⟨l,hl,hl2,cl,he⟩ := D.select_prime hd hc
  have hw' := D.dia_congr hw (dvd_trans D.s27 (show (level p:ℤ) ∣ d-l by simpa using dvd_neg.mpr he))
  have hχ : cubicChar p ρ l ^ 3 = 1 := by
    obtain ⟨a,b,c,r,hc,hr,h⟩ := hw'
    rw [← D.same hr]
    exact D.rcube h.1 hc
  have h0 := D.atC_relation hl hl2 cl hw'
  rw [← Int.cast_natCast] at h0
  exact at_zero D.stable (by omega : (l:ℤ)%3=2) hχ (D.dia_tor hw) h0 hk hk1 hk3

private lemma full {a b c d : ℤ} {w : ℂ} (hc : (level p:ℤ) ∣ c)
    (h : Rel (F p ρ) a b c d (cubicChar p ρ d) w) :
    w ∈ periods (F p ρ) D.s := by
  obtain ⟨k,hk⟩ := hc
  have hcop : IsCoprime d (level p:ℤ) := ⟨a,-b*k,by rw [hk] at h; linear_combination h.1⟩
  have hc' := dvd_trans D.small (show (level p:ℤ) ∣ c from ⟨k,hk⟩)
  rcases regular_d h.1 (dvd_trans (dvd_mul_right _ _) hc') with hd|hd
  · have h' := h.flip
    rw [← char_neg D.h] at h'
    exact D.dia_inert (d:= -d) (by omega) (by obtain ⟨x,y,hxy⟩ := hcop; exact ⟨-x,y,by simpa⟩)
      ⟨-a,-b,-c,-d,dvd_neg.mpr hc',by simp,h'⟩
  · exact D.dia_inert (d:=d) (by omega) hcop ⟨a,b,c,d,hc',by simp,h⟩
end Data

namespace Data
variable {p : ℕ} {ρ : ℤ} (D : Data p ρ)
private lemma lower (k : ℤ) : Rel (F p ρ) 1 0 (3*D.s*k) 1 1 0 := by
  have unit : Rel (F p ρ) 1 0 (3*D.s) 1 1 0 := by
    have h := (D.at0.mul D.at0).mul D.at0
    have h1 : omegaCM^2*omegaCM^2*omegaCM^2=1 := by linear_combination (omegaCM^3+1)*cube
    have h2 : (1-omegaCM^2)*D.C+omegaCM^2*((1-omegaCM^2)*D.C)+omegaCM^2*omegaCM^2*((1-omegaCM^2)*D.C)=0 := by
      linear_combination -D.C*h1
    rw [h1,h2] at h
    simpa only [one_mul,zero_mul,mul_zero,add_zero,zero_add,mul_one,
      show D.s+D.s+D.s=3*D.s by ring] using h
  have hu (n : ℕ) : Rel (F p ρ) 1 0 (3*D.s*n) 1 1 0 := by
    induction n with
    | zero => simp [Rel,mob]
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      simpa using ih.mul unit
  cases k with
  | ofNat n => exact hu n
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ) = -((n+1:ℕ):ℤ) by omega,mul_neg]
    simpa only [neg_zero, mul_zero] using (hu (n+1)).inv (t:=1) (by simp)

private lemma lift_period {w : ℂ} (h : w ∈ periods (F p ρ) D.s) :
    ∃ a b c d : ℤ, (level p:ℤ) ∣ c ∧ (level p:ℤ) ∣ d-1 ∧ Rel (F p ρ) a b c d 1 w := by
  obtain ⟨a,b,c,d,⟨r,hr⟩,⟨x,hx⟩,hw⟩ := D.stable _ (D.stable _ h)
  let k := a*(x-r)
  let L := c+d*(3*D.s*k)
  have h1 : Rel (F p ρ) (a+b*(3*D.s*k)) b L d 1 (omegaCM*(omegaCM*w)) := by
    simpa [L] using hw.mul (D.lower k)
  have hL : 3*D.s ∣ L := ⟨r+d*k, by unfold L; rw [hr]; ring⟩
  obtain ⟨A,B,C,e,hC,_,eC,he,h2⟩ := D.third hL h1
  rw [show omegaCM*(omegaCM*(omegaCM*w))=w by linear_combination w*cube] at h2
  have hd : (level p:ℤ) ∣ e-1 := by
    apply dvd_trans D.big
    obtain ⟨t,ht⟩ : (9:ℤ) ∣ c := by
      have h9 : 9 ∣ 3*D.s := by obtain ⟨u,hu⟩ := D.s3; exact ⟨u,by rw [hu]; ring⟩
      exact dvd_trans h9 ⟨r,hr⟩
    refine ⟨-b*t*(x-r),?_⟩
    unfold L k at he
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination 3*hx - he - hr - 3*D.s*(x-r)*hw.1 - 3*D.s*b*(x-r)*ht
  obtain ⟨q,hq⟩ := hC
  have h3 := h2.mul (D.lower (-q))
  refine ⟨A*1+B*(3*D.s*(-q)),A*0+B*1,C*1+e*(3*D.s*(-q)),C*0+e*1,?_,?_,?_⟩
  · exact (show (level p:ℤ) ∣ C*1+e*(3*D.s*(-q)) by
      rw [show C*1+e*(3*D.s*(-q))= -(e-1)*C by rw [hq];ring]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hd) _)
  · exact (show (level p:ℤ) ∣ C*0+e*1-1 by simpa)
  · rw [one_mul (1:ℂ),mul_zero (1:ℂ),add_zero w] at h3
    exact h3
end Data

private lemma vertical {p : ℕ} {ρ a b c d : ℤ} {u w : ℂ}
    (h : Rel (F p ρ) a b c d u w) (hc : c ≠ 0) :
    Tendsto (fun y : ℝ => (2 * (Real.pi:ℂ) * I) * radial p ρ ((a:ℚ)/(c:ℚ)) y)
      (𝓝[>] (0:ℝ)) (𝓝 w) := by
  let z (y : ℝ) : ℂ := -(d:ℂ)/c + I * (((c:ℝ)^2)⁻¹*y⁻¹ : ℝ)
  have he (y : ℝ) : (z y).im = ((c:ℝ)^2)⁻¹*y⁻¹ := by
    simp only [z,add_im,div_im,neg_im,neg_re,intCast_im,intCast_re,mul_im,I_re,I_im,
      ofReal_re,ofReal_im,neg_zero,mul_zero,zero_mul,zero_div,sub_zero,zero_add,one_mul]
  have hpos : 0 < ((c:ℝ)^2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero (by exact_mod_cast hc))
  have ht : Tendsto (fun y => (z y).im) (𝓝[>] (0:ℝ)) atTop := by
    simp_rw [he]
    exact (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop hpos
  have hv := ((vanish p ρ ht).const_mul u).add_const w
  rw [mul_zero,zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  have hz : 0 < (z y).im := (he y).symm ▸ mul_pos hpos (inv_pos.mpr hy')
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have hny : (y:ℂ) ≠ 0 := by exact_mod_cast hy'.ne'
  have hd : (a:ℂ)*d-b*c=1 := by exact_mod_cast h.1
  have hmob : mob a b c d (z y) = (a:ℂ)/c+I*y := by
    unfold mob
    rw [div_eq_iff (im_mob h.1 hz).1]
    unfold z
    push_cast
    field_simp
    linear_combination -(c:ℂ)*y*hd - (c:ℂ)*y*I_sq
  change u*F p ρ (z y)+w=(2 * (Real.pi:ℂ) * I)*primitive p ρ (((((a:ℚ)/(c:ℚ)):ℚ):ℂ)+I*y)
  rw [normalized,← h.2 _ hz,hmob]
  push_cast
  rfl

private lemma flat {p : ℕ} {ρ a b d : ℤ} {w : ℂ}
    (h : Rel (F p ρ) a b 0 d 1 w) : w=0 := by
  have hd : a*d=1 := by simpa using h.1
  have ht := Fshift p ρ I (3*(a*b))
  rw [show ((3*(a*b):ℤ):ℂ)/3=((a*b:ℤ):ℂ) by push_cast;ring, eint, one_mul] at ht
  have hm : mob a b 0 d I = I + ((a*b:ℤ):ℂ) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [mob] <;> ring
  have e := h.2 I (by simp)
  rw [hm,ht,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private lemma make_period {p : ℕ} {ρ a b c d : ℤ} {w : ℂ} (hc : (level p:ℤ) ∣ c)
    (hd : (level p:ℤ) ∣ d-1) (h : Rel (F p ρ) a b c d 1 w) :
    ∃ g : Gamma0 (level p), g ∈ Gamma1' (level p) ∧ hasPeriod p ρ g w := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;c,d]
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨M,by simpa [M,Matrix.det_fin_two] using h.1⟩
  have hg : A ∈ Gamma0 (level p) := Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd c (level p)).mpr hc)
  refine ⟨⟨A,hg⟩,?_,?_⟩
  · change (d:ZMod (level p))=1
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (d-1) (level p)).mpr hd
    simpa [sub_eq_zero] using e
  · change if c=0 then w=0 else Tendsto (fun y : ℝ => (2 * (Real.pi:ℂ) * I)*radial p ρ ((a:ℚ)/(c:ℚ)) y)
      (𝓝[>] (0:ℝ)) (𝓝 w)
    split
    · subst c; exact flat h
    · exact vertical h ‹c ≠ 0›

private lemma conclude {p : ℕ} {ρ : ℤ} (D : Data p ρ) (g : Gamma0 (level p)) (w : ℂ)
    (hw : hasPeriod p ρ g w) :
    ∃ k : Gamma0 (level p), k ∈ Gamma1' (level p) ∧ hasPeriod p ρ k w := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have he : a*d-b*c=1 := by
    change g.val.val 0 0 * g.val.val 1 1 - g.val.val 0 1 * g.val.val 1 0 = 1
    rw [← Matrix.det_fin_two]
    exact g.val.property
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd c (level p)).mp (Gamma0_mem.mp g.property)
  change (if c=0 then w=0 else Tendsto (fun y : ℝ => (2 * (Real.pi:ℂ) * I)*radial p ρ ((a:ℚ)/(c:ℚ)) y)
    (𝓝[>] (0:ℝ)) (𝓝 w)) at hw
  by_cases hn : c=0
  · rw [if_pos hn] at hw
    subst w
    exact make_period (a:=1) (b:=0) (c:=0) (d:=1) (dvd_zero _) (by simp) (by simp [Rel,mob])
  rw [if_neg hn] at hw
  obtain ⟨v,hv⟩ := D.normal _ _ _ _ he (dvd_trans D.small hc)
  have ew := tendsto_nhds_unique hw (vertical hv hn)
  subst w
  obtain ⟨A,B,C,E',hC,hE,h⟩ := D.lift_period (D.full hc hv)
  exact make_period hC hE h
end CubicPeriods

open CubicPeriods
theorem OMA.solution : type_of% @OMA.S_mo_489001.main := by
  intro p ρ h
  obtain ⟨D⟩ := getData h
  ext w
  constructor
  · rintro ⟨g,_,hw⟩
    exact ⟨g,hw⟩
  · rintro ⟨g,hw⟩
    exact conclude D g w hw
