import OMAStatements.S_mo_214693

noncomputable section
namespace Trinadic

open Polynomial IntermediateField IsUltrametricDist
open scoped commutatorElement

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[2] K] [Algebra.IsAlgebraic ℚ_[2] K]
  [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]


lemma iso (s : (K ≃ₐ[ℚ_[2]] K)) (x : K) : ‖s x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[2], NormedAlgebra.norm_eq_spectralNorm ℚ_[2]]
  exact (spectralNorm_eq_of_equiv s x).symm

lemma two : ‖(2 : K)‖ = 1/2 := by
  simpa only [map_ofNat] using (norm_algebraMap' K (2 : ℚ_[2])).trans (by simpa using Padic.norm_p (p := 2) : ‖(2 : ℚ_[2])‖ = 1/2)

lemma ult (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := norm_add_le_max _ _

lemma add_dom {x y : K} (h : ‖x‖ < ‖y‖) : ‖x+y‖ = ‖y‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

lemma sub_dom {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel] using add_dom h

lemma unit_of_near {x : K} (h : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using sub_dom (x := x) (y := 1) (by simpa)

lemma tri (x y z : K) : ‖x-z‖ ≤ max ‖x-y‖ ‖y-z‖ := by
  simpa only [sub_add_sub_cancel] using ult (x-y) (y-z)

lemma down {i j : ℕ} {s : (K ≃ₐ[ℚ_[2]] K)} (h : i ≤ j) (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) j) : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i :=
  derivedSeries_antitone (K ≃ₐ[ℚ_[2]] K) h hs

lemma comm_apply (s t : (K ≃ₐ[ℚ_[2]] K)) (x : K) :
    t (s (⁅s⁻¹,t⁻¹⁆ x)) = s (t x) := by
  simp [commutatorElement_def, AlgEquiv.mul_apply]

lemma fix_step {i : ℕ} {x : K}
    (h : ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ∀ t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, s (t x) = t (s x)) :
    ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1), s x = x := by
  suffices derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1) ≤ MulAction.stabilizer (K ≃ₐ[ℚ_[2]] K) x from fun s hs => this hs
  rw [derivedSeries_succ, Subgroup.commutator_le]
  intro s hs t ht
  change ⁅s,t⁆ x = x
  apply (s⁻¹).injective
  apply (t⁻¹).injective
  simpa only [inv_inv] using (comm_apply s⁻¹ t⁻¹ x).trans
    (h _ ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem hs) _ ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem ht))

def ballSub (x : K) (r : ℝ) (hr : 0 < r) : Subgroup (K ≃ₐ[ℚ_[2]] K) where
  carrier := {s | ‖s x-x‖ < r}
  one_mem' := by simpa
  mul_mem' := by
    intro s t hs ht
    apply (tri (s (t x)) (s x) x).trans_lt
    rw [← map_sub, iso]
    exact max_lt ht hs
  inv_mem' := by
    intro s hs
    change ‖s⁻¹ x - x‖ < r
    rw [← iso s, map_sub, show s (s⁻¹ x) = x by simp, norm_sub_rev]
    exact hs

lemma ball_step {i : ℕ} {x : K} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ∀ t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ‖s (t x) - t (s x)‖ < r) :
    ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1), ‖s x-x‖ < r := by
  suffices derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1) ≤ ballSub x r hr from fun s hs => this hs
  rw [derivedSeries_succ, Subgroup.commutator_le]
  intro s hs t ht
  change ‖⁅s,t⁆ x - x‖ < r
  rw [← iso s⁻¹, ← iso t⁻¹, map_sub, map_sub]
  rw [show t⁻¹ (s⁻¹ (⁅s,t⁆ x)) = s⁻¹ (t⁻¹ x) by
    simpa only [inv_inv] using comm_apply s⁻¹ t⁻¹ x]
  exact h _ ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem hs) _ ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem ht)

lemma mu_fix {n : ℕ} (hn : 0 < n) {x : K} (hx : x^n = 1) :
    ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 1, s x = x := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  apply fix_step (i := 0)
  intro s _ t _
  obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one (ξ := s z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one (ξ := t z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  simp only [map_pow, ← hj, ← hk, ← pow_mul, Nat.mul_left_comm j k]

lemma lift_fix {n i : ℕ} (hi : 1 ≤ i) (hn : 0 < n) {x : K}
    (hx : ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, s (x^n) = x^n) : ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1), s x = x := by
  by_cases h0 : x = 0
  · simp [h0]
  have aux (s : (K ≃ₐ[ℚ_[2]] K)) (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i) (t : (K ≃ₐ[ℚ_[2]] K)) (ht : t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i) :
      s (t x) / s x = t x / x := by
    rw [← map_div₀]
    exact mu_fix hn (by rw [div_pow, ← map_pow, hx t ht, div_self (pow_ne_zero _ h0)]) s (down hi hs)
  apply fix_step
  intro s hs t ht
  have a := (div_eq_div_iff (show s x ≠ 0 by simpa using h0) h0).mp (aux s hs t ht)
  have b := (div_eq_div_iff (show t x ≠ 0 by simpa using h0) h0).mp (aux t ht s hs)
  exact mul_right_cancel₀ h0 (a.trans ((mul_comm _ _).trans b.symm))


lemma close_pair (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E]
    (f : ℕ → K) (hf : ∀ n, f n ∈ E) (hu : ∀ n, ‖f n‖ = 1)
    {r : ℝ} (hr : 0 < r) : ∃ i j : ℕ, i < j ∧ ‖f j - f i‖ < r := by
  let := FiniteDimensional.proper ℚ_[2] E
  let g : ℕ → E := fun i => ⟨f i, hf i⟩
  have hb (i : ℕ) : g i ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hu i).le
  obtain ⟨z,_,φ,hφ,h⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq hb
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp h.cauchySeq r hr
  refine ⟨φ n, φ (n+1), hφ (Nat.lt_succ_self n), ?_⟩
  have h' := hn (n+1) (by omega) n le_rfl
  rw [dist_eq_norm_sub] at h'
  exact h'

lemma near_rad {u : K} {n : ℕ} (hn : 0 < n) (hu : ‖u^n-1‖ < 1) :
    ∃ z : K, z^n = 1 ∧ ‖u-z‖ < 1 := by
  let p : K[X] := X^n - 1
  have hp : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : K) hn.ne'
  by_contra! h
  have h1 : 1 ≤ ‖p.eval u‖ := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
    change 1 ≤ (NormedField.toMulRingNorm K) _
    rw [← p.roots.prod_hom' (NormedField.toMulRingNorm K) (fun z : K => u-z)]
    apply Multiset.one_le_prod
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
    apply h
    have e := (mem_roots hp.ne_zero).mp hz
    simpa [p, IsRoot,sub_eq_zero] using e
  exact hu.not_ge (by simpa [p] using h1)

lemma unit_fix {u : K} (hu : ‖u‖ = 1) {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 1) :
    ‖s u-u‖ < 1 := by
  let E := adjoin ℚ_[2] ({u} : Set K)
  have : FiniteDimensional ℚ_[2] E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
  obtain ⟨i,j,hij,h⟩ := close_pair E (fun n => u^n)
    (fun n => pow_mem (mem_adjoin_simple_self ℚ_[2] u) n) (by simp [norm_pow,hu]) zero_lt_one
  have h' : ‖u^(j-i)-1‖ < 1 := by
    rw [show u^j-u^i = (u^(j-i)-1)*u^i by
      rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hij.le], norm_mul, norm_pow, hu,
      one_pow, mul_one] at h
    exact h
  obtain ⟨z,hz,huz⟩ := near_rad (Nat.sub_pos_of_lt hij) h'
  apply (tri (s u) z u).trans_lt
  rw [norm_sub_rev z, ← mu_fix (Nat.sub_pos_of_lt hij) hz s hs, ← map_sub, iso,
      mu_fix (Nat.sub_pos_of_lt hij) hz s hs]
  exact max_lt huz huz

lemma wild {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) {x : K} (hx : x ≠ 0) : ‖s x-x‖ < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have aux (a : (K ≃ₐ[ℚ_[2]] K)) (ha : a ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 1) (b : (K ≃ₐ[ℚ_[2]] K)) :
      ‖a (b x) - (b x / x) * a x‖ < ‖x‖ := by
    rw [show a (b x) - (b x / x)*a x = (a (b x/x)-b x/x)*a x by
      rw [map_div₀, sub_mul, div_mul_cancel₀ _ (by simpa using hx)]]
    rw [norm_mul, iso]
    exact (mul_lt_of_lt_one_left hp (unit_fix (by rw [norm_div, iso, div_self hp.ne']) ha))
  apply ball_step (i := 1) hp _ s hs
  intro a ha b hb
  apply (tri _ (b x/x*a x) _).trans_lt
  rw [norm_sub_rev (b x/x*a x), show b x/x*a x = a x/x*b x by ring]
  exact max_lt (by rw [show a x/x*b x = b x/x*a x by ring]; exact aux a ha b) (aux b hb a)

lemma shrink {i : ℕ} (hi : 2 ≤ i) {x : K} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ‖s x-x‖ ≤ r) :
    ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1), ‖s x-x‖ < r := by
  have aux (a : (K ≃ₐ[ℚ_[2]] K)) (ha : a ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i) (b : (K ≃ₐ[ℚ_[2]] K)) (hb : b ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i) :
      ‖a (b x) - (a x+b x-x)‖ < r := by
    rw [show a (b x) - (a x+b x-x) = a (b x-x) - (b x-x) by rw [map_sub]; ring]
    by_cases hz : b x-x = 0
    · simpa [hz]
    exact (wild (down hi ha) hz).trans_le (h b hb)
  apply ball_step hr
  intro a ha b hb
  apply (tri _ (a x+b x-x) _).trans_lt
  exact max_lt (aux a ha b hb) (by rw [norm_sub_rev, add_comm]; exact aux b hb a ha)


lemma odd_norm {n : ℕ} (hn : Odd n) : ‖(n : K)‖ = 1 := by
  obtain ⟨m,rfl⟩ := hn
  push_cast
  rw [add_dom, norm_one]
  rw [norm_mul, two, norm_one]
  linarith [IsUltrametricDist.norm_natCast_le_one K m]

lemma pow_bound {u : K} (hu : ‖u‖ = 1) (n : ℕ) : ‖u^n-1‖ ≤ ‖u-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show u^n*u-1 = u^n*(u-1)+(u^n-1) by ring]
    apply (ult _ _).trans
    rw [norm_mul,norm_pow,hu,one_pow,one_mul]
    exact max_le le_rfl ih

lemma pow_error {u : K} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖u^n-1-n*(u-1)‖ ≤ ‖u-1‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, show u^n*u-1-((n:K)+1)*(u-1) =
      (u^n-1)*(u-1)+(u^n-1-n*(u-1)) by ring]
    apply (ult _ _).trans
    rw [norm_mul]
    exact max_le (by rw [sq]; exact mul_le_mul_of_nonneg_right (pow_bound hu _) (norm_nonneg _)) ih

lemma odd_dist {u : K} (hu : ‖u-1‖ < 1) {n : ℕ} (hn : Odd n) :
    ‖u^n-1‖ = ‖u-1‖ := by
  by_cases h : u = 1
  · simp [h]
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he := pow_error (unit_of_near hu) n
  have e : ‖(n:K)*(u-1)‖ = ‖u-1‖ := by rw [norm_mul, odd_norm hn, one_mul]
  exact (sub_dom (he.trans_lt (by rw [e, sq]; exact mul_lt_of_lt_one_left hpos hu))).trans e

lemma sq_dist (u : K) : ‖u^2-1‖ = ‖u-1‖*‖u+1‖ := by
  rw [← norm_mul, show (u-1)*(u+1) = u^2-1 by ring]

lemma plus_bound (u : K) : ‖u+1‖ ≤ max ‖u-1‖ (1/2) := by
  simpa only [show u-1+2=u+1 by ring, two] using ult (u-1) 2

lemma plus_exact {u : K} (h : ‖u-1‖ ≠ 1/2) : ‖u+1‖ = max ‖u-1‖ (1/2) := by
  rw [show u+1=u-1+2 by ring, norm_add_eq_max_of_norm_ne_norm (by rwa [two]), two]

lemma small_sq {u : K} (h : ‖u-1‖ < 1/2) : ‖u^2-1‖ = ‖u-1‖*(1/2) := by
  rw [sq_dist, plus_exact h.ne, max_eq_right h.le]

lemma sq_lt {u : K} (h : ‖u-1‖ < 1) (hp : 0 < ‖u-1‖) : ‖u^2-1‖ < ‖u-1‖ := by
  rw [sq_dist]
  exact mul_lt_of_lt_one_right hp ((plus_bound u).trans_lt (max_lt h (by norm_num)))

set_option maxHeartbeats 800000 in
lemma pow_small {u : K} (h : ‖u-1‖ < 1/2) (n : ℕ) (hn : 0 < n) :
    ‖u^n-1‖ = ‖(n:K)‖ * ‖u-1‖ ∧
    (Even n → ‖u^n-1-n*(u-1)‖ = 2 * ‖(n:K)‖ * ‖u-1‖^2) := by
  have hu : ‖u-1‖ < 1 := by linarith
  have hnrm := unit_of_near hu
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ho
    · rw [← two_mul] at hm
      subst n
      have hm : 0 < m := by omega
      obtain ⟨e,f⟩ := ih m (by omega) hm
      rw [mul_comm 2 m, pow_mul, Nat.cast_mul, Nat.cast_ofNat, norm_mul, two]
      constructor
      · rw [small_sq ((pow_bound hnrm _).trans_lt h),e]; ring
      intro _
      by_cases h1 : u = 1
      · simp [h1]
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
      have hmp : 0 < ‖(m:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hm.ne')
      rw [show (u^m)^2-1-((m:K)*2)*(u-1) =
          2*(u^m-1-m*(u-1))+(u^m-1)^2 by ring]
      rcases Nat.even_or_odd m with he | ho
      · have hb : ‖(m:K)‖ < 1 := by
          obtain ⟨a,ha⟩ := he
          rw [← two_mul] at ha
          rw [ha, Nat.cast_mul, Nat.cast_ofNat, norm_mul, two]
          linarith [IsUltrametricDist.norm_natCast_le_one K a]
        rw [add_comm, add_dom, norm_mul, two, f he]
        · ring
        rw [norm_pow,e,norm_mul,two,f he]
        nlinarith [mul_pos (mul_pos hmp (sub_pos.mpr hb)) (sq_pos_of_pos hp)]
      · rw [add_dom, norm_pow,e,odd_norm ho]
        · ring
        rw [norm_mul,two,norm_pow,e,odd_norm ho]
        nlinarith [pow_error hnrm m, sq_pos_of_pos hp]
    · rw [odd_dist hu ho, odd_norm ho, one_mul]
      exact ⟨rfl,fun h => ((Nat.not_even_iff_odd.mpr ho) h).elim⟩

lemma gap {u : K} (hu : ‖u-1‖ < 1) {i k : ℕ} (hi : ‖(k:K)-i‖ = 1) :
    ‖u^k-u^i‖ = ‖u-1‖ ∧ ‖(u^k-u^i)-((k:K)-i)*(u-1)‖ ≤ ‖u-1‖^2 := by
  have e : ‖(u^k-u^i)-((k:K)-i)*(u-1)‖ ≤ ‖u-1‖^2 := by
    rw [show (u^k-u^i)-((k:K)-i)*(u-1) =
        (u^k-1-k*(u-1)) - (u^i-1-i*(u-1)) by ring, sub_eq_add_neg]
    apply (ult _ _).trans
    rw [norm_neg]
    exact max_le (pow_error (unit_of_near hu) k) (pow_error (unit_of_near hu) i)
  refine ⟨?_,e⟩
  by_cases h : u = 1
  · simp [h]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have d : ‖((k:K)-i)*(u-1)‖ = ‖u-1‖ := by rw [norm_mul,hi,one_mul]
  exact (sub_dom (e.trans_lt (by rw [d,sq]; exact mul_lt_of_lt_one_right hp hu))).trans d


set_option maxHeartbeats 800000 in
lemma small_unique {u c : K} {n i k : ℕ} (hn : 0 < n) (he : Even n)
    (hi : ‖(k:K)-i‖ = 1) (hp : 0 < ‖u-1‖) (h : ‖u-1‖ < 1/2)
    (eq : (u^n-1)*u^i = c*(u^k-u^i)) :
    ‖(n:K)-c*((k:K)-i)‖ = 2 * ‖(n:K)‖ * ‖u-1‖ := by
  have hu : ‖u-1‖ < 1 := by linarith
  have h1 := unit_of_near hu
  obtain ⟨g,g'⟩ := gap hu hi
  obtain ⟨p,p'⟩ := pow_small h n hn
  have hn' := norm_pos_iff.mpr (show (n:K) ≠ 0 by exact_mod_cast hn.ne')
  have hc : ‖c‖ = ‖(n:K)‖ := by
    have m := congrArg norm eq.symm
    rwa [norm_mul,norm_mul,g,p,norm_pow,h1,one_pow,mul_one,mul_left_inj' hp.ne'] at m
  let a := (u^n-1)*(u^i-1)-c*((u^k-u^i)-((k:K)-i)*(u-1))
  have ha : ‖a‖ ≤ ‖(n:K)‖ * ‖u-1‖^2 := by
    unfold a
    rw [sub_eq_add_neg]
    apply (ult _ _).trans
    rw [norm_neg,norm_mul,norm_mul,p,hc]
    apply max_le
    · rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_bound h1 i) (by positivity)
    exact mul_le_mul_of_nonneg_left g' hn'.le
  apply mul_right_cancel₀ hp.ne'
  rw [← norm_mul, show ((n:K)-c*((k:K)-i))*(u-1) = -a + -(u^n-1-n*(u-1)) by
    unfold a; linear_combination eq]
  rw [add_dom, norm_neg,p' he]
  · ring
  rw [norm_neg,norm_neg,p' he]
  exact ha.trans_lt (by nlinarith [mul_pos hn' (sq_pos_of_pos hp)])

lemma big_pow {u : K} (hu : ‖u-1‖ < 1) {q : ℕ} (hq : Odd q) (j : ℕ)
    (h : 1/4 < ‖u^(2^j*q)-1‖) :
    ‖u^(2^j*q)-1‖ = ‖u-1‖^(2^j) := by
  induction j with
  | zero => simpa using odd_dist hu hq
  | succ j ih =>
    rw [pow_succ, mul_right_comm, pow_mul, sq_dist] at h ⊢
    have hg : 1/2 < ‖u^(2^j*q)-1‖ := by
      by_contra! he
      have h' := (plus_bound (u^(2^j*q))).trans (max_le he le_rfl)
      nlinarith [mul_le_mul he h' (norm_nonneg _) (by norm_num)]
    rw [plus_exact hg.ne', max_eq_left hg.le, ih (by linarith), pow_mul, sq]

set_option maxHeartbeats 800000 in
lemma reg_dist {u : K} {b : ℝ} (hb : 1/4 < b) {q : ℕ} (hq : Odd q) (j : ℕ)
    (hu : ‖u-1‖ < 1) (hp : 1/2 ≤ ‖u-1‖)
    (h : ‖u^(2^j*q*2)-1‖ = b*‖u-1‖) :
    ‖u-1‖^(2^j) = 1/2 ∨
    (1/2 < ‖u-1‖ ∧ b = ‖u-1‖^(2^j-1)*max (‖u-1‖^(2^j)) (1/2)) := by
  rw [pow_mul, sq_dist] at h
  have ht : 1/4 < ‖u^(2^j*q)-1‖ := by
    by_contra! he
    have h' := (plus_bound (u^(2^j*q))).trans (max_le (by linarith) le_rfl)
    nlinarith [mul_le_mul he h' (norm_nonneg _) (by norm_num)]
  have e := big_pow hu hq j ht
  by_cases h' : ‖u^(2^j*q)-1‖ = 1/2
  · exact Or.inl (e.symm.trans h')
  right
  rw [plus_exact h',e] at h
  constructor
  · rcases hp.eq_or_lt with h0 | h0
    · exfalso
      rcases j with _ | j
      · exact h' (by simpa only [pow_zero,pow_one,← h0] using e)
      rw [e, pow_succ,pow_mul] at ht
      have ha : ‖u-1‖^(2^j) ≤ 1/2 := by
        rw [h0]; exact pow_le_of_le_one (norm_nonneg _) hu.le (by positivity)
      nlinarith [pow_nonneg (norm_nonneg (u-1)) (2^j)]
    exact h0
  · apply mul_right_cancel₀ (show ‖u-1‖ ≠ 0 by linarith)
    rw [← h, mul_right_comm (‖u-1‖^(2^j-1)), ← pow_succ, Nat.sub_add_cancel (by exact Nat.one_le_two_pow)]

lemma reg_lt {s t : ℝ} (hs : 1/2 < s) (ht : s < t) (j : ℕ) :
    s^(2^j-1)*max (s^(2^j)) (1/2) < t^(2^j-1)*max (t^(2^j)) (1/2) := by
  cases j with
  | zero => simp only [pow_zero, Nat.sub_self, pow_one, one_mul, max_eq_left hs.le,max_eq_left (hs.trans ht).le]; exact ht
  | succ j =>
    have hs0 : 0 < s := by linarith
    have ht0 := hs0.trans ht
    have hn : 1 < 2^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
      (pow_lt_pow_left₀ ht hs0.le (by omega))
      (max_le_max (pow_le_pow_left₀ hs0.le ht.le _) le_rfl) (by positivity) (by positivity)


def rot (s : (K ≃ₐ[ℚ_[2]] K)) (x : K) := s x / x

lemma rot_norm (s : (K ≃ₐ[ℚ_[2]] K)) {x : K} (hx : x ≠ 0) :
    ‖rot s x-1‖ = ‖s x-x‖/‖x‖ := by
  rw [rot,div_sub_one hx,norm_div]

lemma rot_lt {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) {x : K} (hx : x ≠ 0) :
    ‖rot s x-1‖ < 1 := by
  rw [rot_norm s hx]
  exact (div_lt_one (norm_pos_iff.mpr hx)).mpr (wild hs hx)

lemma bigger {i : ℕ} (hi : 2 ≤ i) {x : K} (hx : x ≠ 0)
    {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) (i+1)) (hp : 0 < ‖rot s x-1‖) :
    ∃ t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ‖rot s x-1‖ < ‖rot t x-1‖ := by
  simp only [rot_norm _ hx,div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hx)]
  rw [rot_norm _ hx] at hp
  by_contra! h
  exact (lt_irrefl _ (shrink hi ((div_pos_iff_of_pos_right (norm_pos_iff.mpr hx)).mp hp) h s hs))

lemma sqrt_close {z : K} (h : ‖z-1‖ ≤ 1/4) :
    ∃ w : K, w^2 = z ∧ ‖w-1‖ = 2*‖z-1‖ := by
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  have aux (v : K) (he : v^2=u^2) (hv : ‖v-1‖ ≤ ‖v+1‖) :
      ∃ w : K, w^2 = u^2 ∧ ‖w-1‖ = 2*‖u^2-1‖ := by
    refine ⟨v, he, ?_⟩
    rw [← he,sq_dist] at h ⊢
    have hl : 1/2 ≤ ‖v+1‖ := by
      have hb := ult (v+1) (-(v-1))
      rwa [show v+1+ -(v-1)=2 by ring,two,norm_neg,max_eq_left hv] at hb
    have hu : ‖v-1‖ ≤ 1/2 := by nlinarith [norm_nonneg (v-1)]
    rw [le_antisymm ((plus_bound v).trans (max_le hu le_rfl)) hl]
    ring
  rcases le_total ‖u-1‖ ‖u+1‖ with h1 | h1
  · exact aux u rfl h1
  · apply aux (-u) (by ring)
    rwa [show -u-1= -(u+1) by ring, show -u+1= -(u-1) by ring,norm_neg,norm_neg]

lemma root_move {x a : K} {m l : ℕ} (hl : 0 < l)
    (ha : ∀ s : (K ≃ₐ[ℚ_[2]] K), s (a^l) = a^l) (h : ‖x^m/a-1‖ ≤ 1/2)
    {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) : ‖rot s x ^ m - 1‖ < 1/2 := by
  have hf := lift_fix (i := 1) le_rfl hl (x := a) (fun t _ => ha t) s hs
  let w := x^m/a
  have hw : ‖w‖ = 1 := unit_of_near (by change ‖x^m/a-1‖ < 1; linarith)
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have e : rot s x ^ m = s w / w := by
    have ha' : a ≠ 0 := fun h0 => hw' (by simp [w,h0])
    rw [rot,div_pow,show s w = s x^m/a by simp [w,hf],show w=x^m/a from rfl,div_div_div_cancel_right₀ ha']
  rw [e,div_sub_one hw',norm_div,hw,div_one]
  by_cases he : w-1=0
  · rw [sub_eq_zero.mp he]; norm_num
  have hv := (wild hs he).trans_le h
  simpa only [map_sub,map_one,sub_sub_sub_cancel_right] using hv

set_option maxHeartbeats 800000 in
lemma no_three {x : K} (hx : x ≠ 0) (s t v : (K ≃ₐ[ℚ_[2]] K)) (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) (ht : t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2)
    (hv : v ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) (hp : 1/2 ≤ ‖rot s x-1‖)
    (hst : ‖rot s x-1‖ < ‖rot t x-1‖) (htv : ‖rot t x-1‖ < ‖rot v x-1‖)
    (n : ℕ) (hn : 0 < n) {l : ℕ} (hl : 0 < l) (a : K)
    (ha : ∀ g : (K ≃ₐ[ℚ_[2]] K), g (a^l) = a^l) (h : ‖x^n/a-1‖ < 1)
    (rel : ∀ g ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2, ‖rot g x ^ n - 1‖ = ‖x^n/a-1‖*‖rot g x-1‖) : False := by
  induction n using Nat.strong_induction_on generalizing l a with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m,hm⟩ | ho
    · rw [← mul_two] at hm
      subst n
      have hm : 0 < m := by omega
      by_cases hb : ‖x^(m*2)/a-1‖ ≤ 1/4
      · obtain ⟨r,hr,he⟩ := sqrt_close hb
        have hr' : ‖r-1‖ ≤ 1/2 := by linarith
        have hr0 : r ≠ 0 := by intro e; rw [e] at hr'; norm_num at hr'
        let b := x^m/r
        have hb2 : b^2 = a := by
          have ha0 : a ≠ 0 := by intro e; rw [e] at h; norm_num at h
          rw [show b=x^m/r from rfl,div_pow,hr,← pow_mul,div_div_cancel₀ (pow_ne_zero _ hx)]
        have hb' (g : (K ≃ₐ[ℚ_[2]] K)) : g (b^(2*l)) = b^(2*l) := by rw [pow_mul,hb2,ha]
        have he' : x^m/b=r := div_div_cancel₀ (pow_ne_zero _ hx)
        refine ih m (by omega) hm (l := 2*l) (by omega) b hb' (by rw [he']; linarith) ?_
        intro g hg
        have hrm := root_move (x := x) (m := m) (by omega : 0 < 2*l) hb'
          (by rwa [he']) hg
        have hh := rel g hg
        rw [pow_mul,small_sq hrm] at hh
        rw [he',he]; linarith
      obtain ⟨j,q,hq,hm'⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
      subst m
      have hr (g : (K ≃ₐ[ℚ_[2]] K)) (hg : g ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) (hpg : 1/2 ≤ ‖rot g x-1‖) :=
        reg_dist (lt_of_not_ge hb) hq j (rot_lt hg hx) hpg (rel g hg)
      have e1 := pow_lt_pow_left₀ hst (norm_nonneg _) (by positivity : 2^j ≠ 0)
      have e2 := pow_lt_pow_left₀ htv (norm_nonneg _) (by positivity : 2^j ≠ 0)
      rcases hr s hs hp with h1 | ⟨h1,e⟩
      · obtain ⟨h2,e'⟩ := (hr t ht (hp.trans hst.le)).resolve_left (by linarith)
        obtain ⟨_,e''⟩ := (hr v hv (hp.trans (hst.trans htv).le)).resolve_left (by linarith)
        exact (reg_lt h2 htv j).ne (e'.symm.trans e'')
      rcases hr t ht (hp.trans hst.le) with h2 | ⟨_,e'⟩
      · obtain ⟨_,e''⟩ := (hr v hv (hp.trans (hst.trans htv).le)).resolve_left (by linarith)
        exact (reg_lt h1 (hst.trans htv) j).ne (e.symm.trans e'')
      exact (reg_lt h1 hst j).ne (e.symm.trans e')
    · have e := rel s hs
      rw [odd_dist (rot_lt hs hx) ho] at e
      exact (mul_lt_of_lt_one_left (by linarith : 0 < ‖rot s x-1‖) h).ne e.symm


set_option maxHeartbeats 800000 in
lemma few_moves {x a : K} (hx : x ≠ 0) (ha : ∀ g : (K ≃ₐ[ℚ_[2]] K), g a = a)
    {n i k : ℕ} (hn : 0 < n) (he : Even n) (hi : ‖(k:K)-i‖ = 1)
    (eq : ∀ g ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2, (rot g x^n-1)*rot g x^i = (1-a/x^n)*(rot g x^k-rot g x^i)) :
    ∀ g ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 5, g x = x := by
  intro g hg
  by_contra hne
  have hgp : 0 < ‖rot g x-1‖ := by
    rw [rot_norm _ hx]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (norm_pos_iff.mpr hx)
  obtain ⟨s,hs,hgs⟩ := bigger (i := 4) (by decide) hx hg hgp
  obtain ⟨t,ht,hst⟩ := bigger (i := 3) (by decide) hx hs (hgp.trans hgs)
  obtain ⟨v,hv,htv⟩ := bigger (i := 2) (by decide) hx ht (hgp.trans (hgs.trans hst))
  have hg2 := down (by decide : 2 ≤ 5) hg
  have hs2 := down (by decide : 2 ≤ 4) hs
  have hp : 1/2 ≤ ‖rot s x-1‖ := by
    by_contra! h
    have a1 := small_unique hn he hi hgp (hgs.trans h) (eq g hg2)
    have a2 := small_unique hn he hi (hgp.trans hgs) h (eq s hs2)
    have pn : 0 < ‖(n:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hn.ne')
    exact hgs.ne (mul_left_cancel₀ (by positivity : (2:ℝ)*‖(n:K)‖ ≠ 0) (a1.symm.trans a2))
  have hrel (u : (K ≃ₐ[ℚ_[2]] K)) (hu : u ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 2) :
      ‖rot u x^n-1‖ = ‖1-a/x^n‖ * ‖rot u x-1‖ := by
    have h := congrArg norm (eq u hu)
    rwa [norm_mul,norm_mul,norm_pow,unit_of_near (rot_lt hu hx),one_pow,mul_one,
      (gap (rot_lt hu hx) hi).1] at h
  have hlt : ‖1-a/x^n‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ hgp.le
    rw [← hrel g hg2,one_mul]
    obtain ⟨m,hm⟩ := he
    rw [← two_mul] at hm
    rw [hm,pow_mul]
    exact (pow_bound (by rw [norm_pow,unit_of_near (rot_lt hg2 hx),one_pow]) _).trans_lt
      (sq_lt (rot_lt hg2 hx) hgp)
  have hu : ‖a/x^n‖ = 1 := unit_of_near (by rwa [norm_sub_rev])
  have ea : a ≠ 0 := by intro ha0; simp [ha0] at hu
  have e : ‖x^n/a-1‖ = ‖1-a/x^n‖ := by
    rw [show x^n/a-1=(1-a/x^n)/(a/x^n) by field_simp, norm_div,hu,div_one]
  exact no_three hx s t v hs2 (down (by decide : 2 ≤ 3) ht) hv hp hst htv n hn
    (by decide : 0 < 1) a (by simpa) (e.trans_lt hlt) (by rw [e]; exact hrel)

set_option maxHeartbeats 800000 in
lemma primitive_case {x A B C y : K} (hx : x ≠ 0) {n i k : ℕ}
    (he : Even n) (hi : ‖(k:K)-i‖ = 1)
    (ha : ∀ g : (K ≃ₐ[ℚ_[2]] K), g A = A) (hb : ∀ g : (K ≃ₐ[ℚ_[2]] K), g B = B) (hc : ∀ g : (K ≃ₐ[ℚ_[2]] K), g C = C)
    (eq : A*x^(n+i)+B*x^i+C*x^k=0) (hy : A*y^(n+i)+B*y^i+C*y^k≠0) :
    ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 5, s x = x := by
  have rel (g : (K ≃ₐ[ℚ_[2]] K)) :
      (A*x^(n+i))*((rot g x^n-1)*rot g x^i) = -C*x^k*(rot g x^k-rot g x^i) := by
    have e := congrArg g eq
    simp only [map_add,map_mul,map_zero,map_pow,ha,hb,hc] at e
    rw [show g x = rot g x*x by rw [rot,div_mul_cancel₀ _ hx],mul_pow,mul_pow,mul_pow,
      pow_add (rot g x)] at e
    linear_combination e - rot g x^i * eq
  by_cases bad : n=0 ∨ A=0
  · intro s hs
    by_contra hne
    have hs' := down (by decide : 2 ≤ 5) hs
    have p : 0 < ‖rot s x^k-rot s x^i‖ := by
      rw [(gap (rot_lt hs' hx) hi).1,rot_norm s hx]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (norm_pos_iff.mpr hx)
    have hC : C = 0 := by
      have e := rel s
      have hz : -C*x^k*(rot s x^k-rot s x^i)=0 := e.symm.trans (by
        rcases bad with h|h <;> simp [h])
      simpa [hx,norm_pos_iff.mp p] using hz
    subst C
    simp only [zero_mul,add_zero] at eq hy
    rcases bad with h|h
    · subst n
      rw [zero_add,← add_mul] at eq hy
      exact hy (by rw [(mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ hx),zero_mul])
    · subst A
      simp [hx] at eq
      simp [eq] at hy
  push Not at bad
  obtain ⟨hn,hA⟩ := bad
  refine few_moves (a := -B/A) hx (by intro g; rw [map_div₀,map_neg,ha,hb])
    (Nat.pos_of_ne_zero hn) he hi ?_
  intro g _
  apply mul_left_cancel₀ (mul_ne_zero hA (pow_ne_zero (n+i) hx))
  rw [rel, ← mul_assoc (A*x^(n+i))]
  congr 1
  rw [show -C*x^k=A*x^(n+i)+B*x^i by linear_combination -eq, pow_add]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma strip {x A B C y : K} (hx : x ≠ 0)
    (ha : ∀ g : (K ≃ₐ[ℚ_[2]] K), g A = A) (hb : ∀ g : (K ≃ₐ[ℚ_[2]] K), g B = B) (hc : ∀ g : (K ≃ₐ[ℚ_[2]] K), g C = C)
    (n m : ℕ) (hm : m ≤ n)
    (eq : A*x^n+B*x^m+C=0) (hy : A*y^n+B*y^m+C≠0) :
    ∃ d : ℕ, 0 < d ∧ ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 5, s (x^d) = x^d := by
  induction n using Nat.strong_induction_on generalizing m x y with
  | h n ih =>
    rcases Nat.even_or_odd n with en | on'
    · rcases Nat.even_or_odd m with em | om
      · obtain ⟨i,rfl⟩ := en
        obtain ⟨j,rfl⟩ := em
        by_cases hi : i = 0
        · have : j=0 := by omega
          subst i j
          simp at eq hy
          exact (hy eq).elim
        rw [← two_mul,← two_mul j,pow_mul,pow_mul] at eq hy
        obtain ⟨d,hd,h⟩ := ih i (by omega) (pow_ne_zero _ hx) j (by omega) eq hy
        exact ⟨2*d,by omega,by rwa [pow_mul]⟩
      refine ⟨1,one_pos,?_⟩
      rw [pow_one]
      apply primitive_case (y := y) (i := 0) (k := m) hx en (by simpa using odd_norm (K := K) om) ha hc hb
      · simpa [add_right_comm] using eq
      · simpa [add_right_comm] using hy
    rcases Nat.even_or_odd m with em | om
    · refine ⟨1,one_pos,?_⟩
      rw [pow_one]
      apply primitive_case (y := y) (i := 0) (k := n) hx em (by simpa using odd_norm (K := K) on') hb hc ha
      · simpa [add_comm,add_assoc,add_left_comm] using eq
      · simpa [add_comm,add_assoc,add_left_comm] using hy
    have he : Even (n-m) := by
      obtain ⟨a,ea⟩ := on'
      obtain ⟨b,eb⟩ := om
      exact ⟨a-b,by omega⟩
    refine ⟨1,one_pos,?_⟩
    rw [pow_one]
    apply primitive_case (y := y) (i := m) (k := 0) hx he (by simpa using odd_norm (K := K) om) ha hb hc
    · simpa [Nat.sub_add_cancel hm] using eq
    · simpa [Nat.sub_add_cancel hm] using hy


set_option maxHeartbeats 800000 in
lemma not_divisible (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E] {x : K}
    (hx : ‖x-1‖ < 1) (hne : x ≠ 1)
    (h : ∀ n : ℕ, ∃ z ∈ E, z^(2^n) = x) : False := by
  choose f hf he using h
  have hu (i : ℕ) : ‖f i‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (by positivity : 2^i ≠ 0) |>.mp
    rw [← norm_pow,he,unit_of_near hx,one_pow]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i,j,hij,hij'⟩ := close_pair E f hf hu hp
  have h0 : f i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h1 : ‖f j/f i-1‖ < ‖x-1‖ := by rwa [div_sub_one h0,norm_div,hu,div_one]
  have h2 := (pow_bound (unit_of_near (h1.trans hx)) (2^i)).trans_lt h1
  rw [div_pow,he,div_sub_one (by intro e; rw [e] at hx; simp at hx),
    norm_div,unit_of_near hx,div_one] at h2
  have h3 : ‖f j^(2^i)-1‖ = ‖x-1‖ :=
    sub_dom (by rwa [sub_sub_sub_cancel_right])
  have h4 := sq_lt (h3.trans_lt hx) (h3.symm ▸ hp)
  have h5 := (pow_bound (u := (f j^(2^i))^2) (by rw [norm_pow,norm_pow,hu,one_pow,one_pow])
    (2^(j-(i+1)))).trans_lt (h4.trans_eq h3)
  rw [← pow_mul (f j) (2^i) 2,← pow_succ,← pow_mul,← pow_add,Nat.add_sub_of_le hij,he] at h5
  exact (lt_irrefl _ h5)

def allFixed (K : Type) [NormedField K] [NormedAlgebra ℚ_[2] K] [CharZero K] (i : ℕ) :=
  ∀ s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, ∀ x : K, IsAlgebraic ℚ x → s x = x

set_option maxHeartbeats 800000 in
lemma moved_ratio (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E] [Normal ℚ_[2] E]
    {x : K} (hx : x ∈ E) (h : ‖x-1‖ < 1/2) (s : (K ≃ₐ[ℚ_[2]] K)) (hs : s x ≠ x) :
    rot s x ∈ E ∧ ‖rot s x-1‖ < 1/2 ∧ s (rot s x) ≠ rot s x := by
  have hn := unit_of_near (x := x) (by linarith)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have h1 : ‖rot s x-1‖ < 1/2 := by
    rw [rot_norm _ hx0,hn,div_one]
    apply (tri _ 1 _).trans_lt
    rw [norm_sub_rev 1,← map_one s,← map_sub,iso,map_one]
    exact max_lt h h
  have hxs : s x ∈ E := by
    rw [← AlgEquiv.restrictNormal_apply E s (⟨x,hx⟩ : E)]
    exact Subtype.property _
  refine ⟨E.div_mem hxs hx,h1,?_⟩
  intro he
  have aux (n : ℕ) : (s^n) x = rot s x ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,he,pow_succ,mul_assoc,
        show rot s x * x = s x from div_mul_cancel₀ _ hx0]
  let t := s.restrictNormal E
  have ht : 0 < orderOf t := orderOf_pos t
  have hfix : (s^orderOf t) x = x := by
    have hh := AlgEquiv.restrictNormalHom_apply E (s^orderOf t) (⟨x,hx⟩ : E)
    rw [map_pow,show AlgEquiv.restrictNormalHom E s = t from rfl,pow_orderOf_eq_one] at hh
    exact hh.symm
  have hpow : rot s x ^ orderOf t = 1 :=
    mul_right_cancel₀ hx0 ((aux _).symm.trans (hfix.trans (one_mul x).symm))
  have e := (pow_small h1 _ ht).1
  have e1 : 0 < ‖rot s x-1‖ := by
    rw [rot_norm _ hx0]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs)) (norm_pos_iff.mpr hx0)
  have e2 : 0 < ‖(orderOf t : K)‖ := norm_pos_iff.mpr (by exact_mod_cast ht.ne')
  rw [hpow,sub_self,norm_zero] at e
  exact (mul_pos e2 e1).ne e


set_option maxHeartbeats 800000 in
lemma descend_roots (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E] [Normal ℚ_[2] E]
    {s : (K ≃ₐ[ℚ_[2]] K)} (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 1) (i : ℕ) (hsi : ∀ j : ℕ, j < i → s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) j)
    {x : K} (hx : x ∈ E) (h : ‖x-1‖ < 1/2) (hne : s x ≠ x)
    (roots : ∀ n : ℕ, ∃ z : K, z^(2^n) = x ∧
      ∀ t ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) i, t ∈ E.fixingSubgroup → t z = z) : False := by
  have : IsAlgClosure ℚ_[2] K := ⟨inferInstance,inferInstance⟩
  have : IsGalois ℚ_[2] E := ⟨⟩
  induction i generalizing x with
  | zero =>
    apply not_divisible E (x := x) (by linarith) (by intro e; simp [e] at hne)
    intro n
    obtain ⟨z,hz,hf⟩ := roots n
    refine ⟨z,?_,hz⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
    exact fun t ht => hf t (by simp) ht
  | succ i ih =>
    obtain ⟨h1,h2,h3⟩ := moved_ratio E hx h s hne
    refine ih (fun j hj => hsi j (by omega)) h1 h2 h3 ?_
    intro n
    obtain ⟨z,hz,hf⟩ := roots n
    refine ⟨rot s z,by rw [rot,div_pow,← map_pow,hz]; rfl,?_⟩
    intro t ht hte
    have hcomm : ⁅s⁻¹,t⁻¹⁆ z = z := by
      apply hf
      · rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem (hsi i (by omega))) ((derivedSeries (K ≃ₐ[ℚ_[2]] K) i).inv_mem ht)
      · have hnorm : E.fixingSubgroup.Normal := inferInstance
        rw [commutatorElement_def]
        exact E.fixingSubgroup.mul_mem (hnorm.conj_mem _ (E.fixingSubgroup.inv_mem hte) _) (by simpa only [inv_inv] using hte)
    have hst := comm_apply s t z
    rw [hcomm] at hst
    have hx0 : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
    have hz0 : z ≠ 0 := by intro e; simp [e] at hz; exact hx0 hz.symm
    have hmu : s (t z / z) = t z / z := by
      apply mu_fix (show 0 < 2^n by positivity) _ s hs
      rw [div_pow,← map_pow,hz,(mem_fixingSubgroup_iff _ _).mp hte x hx,div_self hx0]
    rw [map_div₀,← hst] at hmu
    rw [rot,map_div₀,div_eq_div_iff (by simpa using hz0) hz0]
    rw [div_eq_div_iff (by simpa using hz0) hz0] at hmu
    exact hmu.trans (mul_comm _ _)

set_option maxHeartbeats 800000 in
lemma descent {i : ℕ} (hi : 1 ≤ i) (h : allFixed K (i+1)) : allFixed K i := by
  intro s hs x hx
  by_contra hne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1/2:ℝ)/(‖x‖+1))
    (by norm_num : (1/2:ℝ)<1)
  let y := 1+(2:K)^n*x
  have hy : ‖y-1‖ < 1/2 := by
    simp only [y,add_sub_cancel_left,norm_mul,norm_pow,two]
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖x‖+1)).mp hn
    linarith [show 0 < (1/2:ℝ)^n by positivity]
  have hy' : s y ≠ y := by
    unfold y
    rw [map_add,map_one,map_mul,map_pow,map_ofNat]
    exact fun he => hne (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:K) ≠ 0)) (add_left_cancel he))
  have hya : IsAlgebraic ℚ y := by
    have t : IsAlgebraic ℚ (2:K) := by
      simpa only [one_add_one_eq_two] using
        (isAlgebraic_one.add isAlgebraic_one : IsAlgebraic ℚ ((1:K)+1))
    exact isAlgebraic_one.add ((t.pow n).mul hx)
  have : IsAlgClosure ℚ_[2] K := ⟨inferInstance,inferInstance⟩
  let E := normalClosure ℚ_[2] (adjoin ℚ_[2] ({y} : Set K)) K
  have : FiniteDimensional ℚ_[2] (adjoin ℚ_[2] ({y} : Set K)) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have : FiniteDimensional ℚ_[2] E := normalClosure.is_finiteDimensional _ _ _
  have : Normal ℚ_[2] E := normalClosure.normal _ _ _
  have hyE : y ∈ E := le_normalClosure (adjoin ℚ_[2] ({y} : Set K)) (mem_adjoin_simple_self _ _)
  apply descend_roots E (down hi hs) (i+1) (fun j hj => down (by omega) hs) hyE hy hy'
  intro n
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by positivity : 0 < 2^n)
  exact ⟨z,hz,fun t ht _ => h t ht z (IsAlgebraic.of_pow (by positivity : 0 < 2^n) (hz.symm ▸ hya))⟩


lemma no_cube (x : ℚ_[2]) (h : x^3=2) : False := by
  have e := Padic.valuation_pow x 3
  rw [h, show (2 : ℚ_[2]).valuation = 1 by simp] at e
  norm_num at e
  omega

lemma residue_two (x : ℚ_[2]) (h : ‖x‖ = 1) : ‖x-1‖ < 1 := by
  let a : ℤ_[2] := ⟨x,h.le⟩
  have ha : ‖a‖ = 1 := h
  have hn := (PadicInt.norm_natCast_zmodRepr_eq_one_iff_ne a).mp
    (PadicInt.norm_natCast_zmodRepr_eq_one_iff.mpr ha)
  have hl := a.zmodRepr_lt_p
  have he : a.zmodRepr = 1 := by omega
  have e := a.norm_sub_zmodRepr_lt_one
  rw [he,Nat.cast_one] at e
  exact e

lemma cube_action (K : Type) [NormedField K] [NormedAlgebra ℚ_[2] K] [Algebra.IsAlgebraic ℚ_[2] K]
    [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] :
    ∃ s : (K ≃ₐ[ℚ_[2]] K), ∀ z : K, z^3=1 → s z = z^2 := by
  have : IsAlgClosure ℚ_[2] K := ⟨inferInstance,inferInstance⟩
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 3
  have h1 := hu.ne_one (by decide)
  have hmo : ∃ s : (K ≃ₐ[ℚ_[2]] K), s u ≠ u := by
    by_contra! H
    obtain ⟨x,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed u).mpr H
    have hx : ‖x‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
      rw [← norm_algebraMap' K x,← norm_pow,hu.pow_eq_one,norm_one,one_pow]
    have he : ‖algebraMap ℚ_[2] K x-1‖ < 1 := by
      rw [← map_one (algebraMap ℚ_[2] K), ← map_sub, norm_algebraMap']
      exact residue_two x hx
    have ho := odd_dist he (by decide : Odd 3)
    rw [hu.pow_eq_one,sub_self,norm_zero] at ho
    exact h1 (sub_eq_zero.mp (norm_eq_zero.mp ho.symm))
  obtain ⟨s,hs⟩ := hmo
  obtain ⟨i,hi,hei⟩ := hu.eq_pow_of_pow_eq_one (ξ := s u) (by rw [← map_pow,hu.pow_eq_one,map_one])
  have he : s u=u^2 := by
    interval_cases i
    · rw [pow_zero] at hei
      exact (h1 (s.injective (hei.symm.trans (map_one s).symm))).elim
    · rw [pow_one] at hei
      exact (hs hei.symm).elim
    · exact hei.symm
  refine ⟨s,?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := hu.eq_pow_of_pow_eq_one hz
  rw [map_pow,he,← pow_mul,← pow_mul,mul_comm]

set_option maxHeartbeats 800000 in
lemma nonabelian (h : allFixed K 1) : False := by
  have : IsAlgClosure ℚ_[2] K := ⟨inferInstance,inferInstance⟩
  obtain ⟨s,hs⟩ := cube_action K
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (by decide : 0 < 3)
  have hx0 : x ≠ 0 := by intro e; norm_num [e] at hx
  let u := rot s x
  have hu : u^3 = 1 := by
    rw [show u = s x/x from rfl,div_pow,← map_pow,hx,map_ofNat,div_self (by norm_num)]
  let y := x/u
  have hy : y^3 = 2 := by rw [show y=x/u from rfl,div_pow,hx,hu,div_one]
  have hy0 : y ≠ 0 := by intro e; norm_num [e] at hy
  have hsy : s y = y := by
    have u0 : u ≠ 0 := by intro e; simp [e] at hu
    rw [show y = x/u from rfl,map_div₀,hs u hu,show s x=u*x from (div_mul_cancel₀ _ hx0).symm]
    field_simp
  have hall (t : (K ≃ₐ[ℚ_[2]] K)) : t y = y := by
    have hya : IsAlgebraic ℚ y := IsAlgebraic.of_pow (by decide : 0 < 3)
      (by rw [hy]; simpa using (isAlgebraic_natCast (R := ℚ) (A := K) 2))
    have he := comm_apply s t y
    rw [h _ (Subgroup.commutator_mem_commutator (H₁ := derivedSeries (K ≃ₐ[ℚ_[2]] K) 0) (H₂ := derivedSeries (K ≃ₐ[ℚ_[2]] K) 0) (by simp) (by simp)) y hya,
      hsy] at he
    have e := hs (t y/y) (by rw [div_pow,← map_pow,hy,map_ofNat,div_self (by norm_num)])
    rw [map_div₀,hsy,← he,sq] at e
    have ht : t y/y ≠ 0 := div_ne_zero (by simpa using hy0) hy0
    exact (div_eq_one_iff_eq hy0).mp (mul_left_cancel₀ ht (e.symm.trans (mul_one _).symm))
  obtain ⟨z,hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hall
  exact no_cube z ((algebraMap ℚ_[2] K).injective (by rw [map_pow,hz,hy,map_ofNat]))


open OMA.S_mo_214693

set_option maxHeartbeats 800000 in
lemma generator {L : IntermediateField ℚ ℂ} (e : L →ₐ[ℚ] K)
    (x : L) (hx : (x : ℂ) ∈ trinomialRoots) (s : (K ≃ₐ[ℚ_[2]] K)) (hs : s ∈ derivedSeries (K ≃ₐ[ℚ_[2]] K) 6) :
    s (e x) = e x := by
  obtain ⟨A,B,C,n,m,hm,hp,hx⟩ := hx
  have he : (A:K)*e x^n+(B:K)*e x^m+(C:K)=0 := by
    have ex : (A:L)*x^n+(B:L)*x^m+(C:L)=0 := by
      apply Subtype.ext
      simpa [Polynomial.aeval_def] using hx
    simpa using congrArg e ex
  have hw : ∃ y : ℚ, A*y^n+B*y^m+C ≠ 0 := by
    by_contra! h
    apply hp
    apply Polynomial.funext
    intro y
    simpa using h y
  obtain ⟨y,hy⟩ := hw
  by_cases h0 : e x = 0
  · simp [h0]
  have hy' : (A:K)*(y:K)^n+(B:K)*(y:K)^m+(C:K)≠0 := by exact_mod_cast hy
  obtain ⟨d,hd,h⟩ := strip h0 (fun g => map_ratCast g A) (fun g => map_ratCast g B)
    (fun g => map_ratCast g C) n m hm he hy'
  exact lift_fix (i := 5) (by decide) hd h s hs

set_option maxHeartbeats 800000 in
lemma impossible (K : Type) [NormedField K] [NormedAlgebra ℚ_[2] K] [Algebra.IsAlgebraic ℚ_[2] K]
    [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    (h : IsAlgClosed (adjoin ℚ trinomialRoots)) : False := by
  let L := adjoin ℚ trinomialRoots
  have halg : L ≤ algebraicClosure ℚ ℂ := by
    apply adjoin_le_iff.mpr
    rintro x ⟨a,b,c,n,m,_,hp,hx⟩
    exact mem_algebraicClosure_iff.mpr ⟨_,hp,hx⟩
  have : IsAlgClosure ℚ L :=
    ⟨h, ⟨fun x => IntermediateField.isAlgebraic_iff.mpr
      (mem_algebraicClosure_iff.mp (halg x.property))⟩⟩
  let T := algebraicClosure ℚ K
  have : IsAlgClosure ℚ T := algebraicClosure.isAlgClosure ℚ K
  let f := IsAlgClosure.equiv ℚ L T
  let e := T.val.comp f.toAlgHom
  have H : allFixed K 6 := by
    intro s hs x hx
    obtain ⟨z,hz⟩ := f.surjective (⟨x,mem_algebraicClosure_iff.mpr hx⟩ : T)
    have he : e z = x := congrArg Subtype.val hz
    rw [← he]
    suffices h' : ∀ (y : ℂ) (hy : y ∈ L), s (e ⟨y,hy⟩) = e ⟨y,hy⟩ from h' z z.property
    intro y hy
    unfold L at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => exact generator e _ hx s hs
    | algebraMap a =>
      change s (e (algebraMap ℚ L a)) = e (algebraMap ℚ L a)
      simp
    | add x y hx hy h1 h2 =>
      change s (e ((⟨x,hx⟩ : L) + ⟨y,hy⟩)) = e ((⟨x,hx⟩ : L) + ⟨y,hy⟩)
      rw [map_add,map_add,h1,h2]
    | inv x hx h1 =>
      change s (e ((⟨x,hx⟩ : L)⁻¹)) = e ((⟨x,hx⟩ : L)⁻¹)
      rw [map_inv₀,map_inv₀,h1]
    | mul x y hx hy h1 h2 =>
      change s (e ((⟨x,hx⟩ : L) * ⟨y,hy⟩)) = e ((⟨x,hx⟩ : L) * ⟨y,hy⟩)
      rw [map_mul,map_mul,h1,h2]
  apply nonabelian (K := K)
  exact descent (i := 1) (by decide) (descent (i := 2) (by decide)
    (descent (i := 3) (by decide) (descent (i := 4) (by decide) (descent (i := 5) (by decide) H))))

end Trinadic
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214693.main) :=
  Trinadic.impossible (PadicAlgCl 2)

