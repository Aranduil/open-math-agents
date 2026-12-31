import OMAStatements.S_mo_158629
import Mathlib
-- Credit: @pankajarm

section

open PowerSeries OMA.S_mo_158629

variable {R : Type} [CommRing R]

theorem ops_ext {A B : OnePlusSeries R} (h : ∀ n, coeff n A.1 = coeff n B.1) : A = B :=
  Subtype.ext (PowerSeries.ext h)

theorem ops_coeff0 (A : OnePlusSeries R) : coeff 0 A.1 = 1 :=
  (coeff_zero_eq_constantCoeff_apply _).trans A.2

theorem agree_iff (N : ℕ) (F G : R⟦X⟧) : X ^ N ∣ F - G ↔ ∀ j < N, coeff j F = coeff j G := by
  simp [X_pow_dvd_iff, sub_eq_zero]

theorem diff {k : ℕ} {F G : R⟦X⟧} (h : ∀ j < k, coeff j F = coeff j G) (D : R⟦X⟧) :
    coeff k (F * D) = coeff k (G * D) + (coeff k F - coeff k G) * constantCoeff D := by
  obtain ⟨H, hH⟩ := (agree_iff _ _ _).2 h
  rw [← sub_eq_iff_eq_add', ← map_sub, ← sub_mul, ← map_sub, hH]
  simp [mul_assoc, coeff_X_pow_mul']

noncomputable abbrev E (P : PowerStructure R) (k : ℕ) (c : R) : OnePlusSeries R :=
  P.pow (substPow k (oneSubX R)) (-c)

theorem E_eq (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) :
    E P k c = substPow k (P.pow (oneSubX R) (-c)) :=
  P.pow_substPow k hk _ _

theorem E_coeff (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) :
    (∀ i < k, coeff i (E P k c).1 = coeff i 1) ∧ coeff k (E P k c).1 = c := by
  have hY : ∀ i, coeff i (E P k c).1 =
      if k ∣ i then coeff (i / k) (P.pow (oneSubX R) (-c)).1 else 0 := fun i => by
    rw [E_eq P k hk]; simp [substPow, substPowRaw]
  refine ⟨fun i hi => ?_, by rw [hY, if_pos dvd_rfl, Nat.div_self hk, P.oneSubX_neg_coeff1]⟩
  rcases eq_or_ne i 0 with rfl | h
  · rw [ops_coeff0, coeff_zero_one]
  · rw [hY, if_neg (mt (Nat.eq_zero_of_dvd_of_lt · hi) h), coeff_one, if_neg h]

theorem mul_E (P : PowerStructure R) (k : ℕ) (hk : 1 ≤ k) (c : R) (F : OnePlusSeries R) :
    (∀ j < k, coeff j (F.1 * (E P k c).1) = coeff j F.1) ∧
      coeff k (F.1 * (E P k c).1) = coeff k F.1 + c := by
  obtain ⟨hY, hc⟩ := E_coeff P k hk c
  have h : ∀ j ≤ k, coeff j (F.1 * (E P k c).1) = coeff j F.1 + (coeff j (E P k c).1 - coeff j 1) :=
    fun j hj => by
      rw [mul_comm, diff (fun i hi => hY i (by omega) : ∀ i < j, _) F.1, F.2, mul_one, one_mul]
  refine ⟨fun j hj => by rw [h j hj.le, hY j hj, sub_self, add_zero], ?_⟩
  rw [h k le_rfl, hc, coeff_one, if_neg (by omega), sub_zero]

theorem prodSeries_succ (N : ℕ) (f : ℕ → OnePlusSeries R) :
    (prodSeries (N + 1) f).1 = (prodSeries N f).1 * (f (N + 1)).1 := rfl

theorem prodSeries_congr {f g : ℕ → OnePlusSeries R} :
    ∀ N, (∀ k ≥ 1, k ≤ N → f k = g k) → prodSeries N f = prodSeries N g
  | 0, _ => rfl
  | n + 1, h => congrArg₂ mulSeries (prodSeries_congr n fun k h1 h2 => h k h1 (by omega))
      (h _ (by omega) le_rfl)

noncomputable def Q (P : PowerStructure R) (A : OnePlusSeries R) : ℕ → OnePlusSeries R
  | 0 => oneSeries R
  | n + 1 => mulSeries (Q P A n) (E P (n + 1) (coeff (n + 1) A.1 - coeff (n + 1) (Q P A n).1))

theorem Q_coeff (P : PowerStructure R) (A : OnePlusSeries R) :
    ∀ N, ∀ j ≤ N, coeff j (Q P A N).1 = coeff j A.1
  | 0, j, hj => by rw [Nat.le_zero.mp hj, ops_coeff0, ops_coeff0]
  | n + 1, j, hj => by
    obtain ⟨h1, h2⟩ := mul_E P (n + 1) (by omega)
      (coeff (n + 1) A.1 - coeff (n + 1) (Q P A n).1) (Q P A n)
    rcases Nat.of_le_succ hj with h | rfl
    · exact (h1 j (by omega)).trans (Q_coeff P A n j h)
    · exact h2.trans (add_sub_cancel _ _)

theorem Q_eq (P : PowerStructure R) (A : OnePlusSeries R) :
    ∀ N, prodSeries N (fun k => E P k (coeff k A.1 - coeff k (Q P A (k - 1)).1)) = Q P A N
  | 0 => rfl
  | n + 1 => congrArg (mulSeries · _) (Q_eq P A n)

theorem euler_exists (P : PowerStructure R) (A : OnePlusSeries R) :
    ∃ b : ℕ → R, ∀ N, ∀ j ≤ N, coeff j (prodSeries N fun k => E P k (b k)).1 = coeff j A.1 :=
  ⟨fun k => coeff k A.1 - coeff k (Q P A (k - 1)).1,
    fun N j hj => (congrArg (coeff j ·.1) (Q_eq P A N)).trans (Q_coeff P A N j hj)⟩

theorem pow_oneSeries (P : PowerStructure R) (m : R) : P.pow (oneSeries R) m = oneSeries R := by
  rw [← P.pow_zero (oneSeries R), ← P.pow_mul, zero_mul]

theorem pow_prod (P : PowerStructure R) (f : ℕ → OnePlusSeries R) (m : R) :
    ∀ N, P.pow (prodSeries N f) m = prodSeries N (fun k => P.pow (f k) m)
  | 0 => pow_oneSeries P m
  | n + 1 => (P.mul_pow _ _ _).trans (congrArg (mulSeries · _) (pow_prod P f m n))

theorem pow_E (P : PowerStructure R) (k : ℕ) (c m : R) : P.pow (E P k c) m = E P k (c * m) := by
  rw [← P.pow_mul, neg_mul]

theorem pow_coeff_eq (P : PowerStructure R) (A : OnePlusSeries R) (b : ℕ → R)
    (hb : ∀ N, ∀ j ≤ N, coeff j (prodSeries N fun k => E P k (b k)).1 = coeff j A.1)
    (m : R) (n : ℕ) :
    coeff n (P.pow A m).1 = coeff n (prodSeries n fun k => E P k (b k * m)).1 := by
  rw [P.pow_congr (n + 1) A _ m (fun j hj => (hb n j (by omega)).symm) n (by omega), pow_prod]
  simp only [pow_E]

theorem core (P : PowerStructure R) (B : OnePlusSeries R) (k : ℕ) (hk : 1 ≤ k) (m : R) :
    coeff k ((P.pow B m).1 * (P.pow (truncSeries k fun n => coeff n B.1) (-m)).1) =
      m * coeff k B.1 := by
  set T := truncSeries k fun n => coeff n B.1 with hTdef
  have hT : ∀ j, coeff j T.1 = if j = 0 then 1 else if j < k then coeff j B.1 else 0 :=
    fun j => by simp [hTdef, truncSeries]
  have hp := P.pow_congr (k + 1) B (mulSeries T (E P k (coeff k B.1))) m fun j hj => by
    obtain ⟨h1, h2⟩ := mul_E P k hk (coeff k B.1) T
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · refine Eq.trans ?_ (h1 j h).symm
      rw [hT]
      split_ifs with h0 <;> simp [h0, B.2]
    · refine Eq.trans ?_ h2.symm
      simp [hT, show j ≠ 0 by omega]
  have hinv : mulSeries (P.pow T m) (P.pow T (-m)) = oneSeries R := by
    rw [← P.pow_add, add_neg_cancel, P.pow_zero]
  rw [diff (k := k) (fun j hj => hp j (by omega)), hp k (by omega), sub_self, zero_mul, add_zero,
    P.mul_pow, pow_E]
  show coeff k ((P.pow T m).1 * (E P k (coeff k B.1 * m)).1 * (P.pow T (-m)).1) = _
  rw [mul_right_comm, show (P.pow T m).1 * (P.pow T (-m)).1 = 1 from congrArg Subtype.val hinv,
    one_mul, (E_coeff P k hk _).2, mul_comm]

theorem bij (P : PowerStructure R) {m : R} (hm : IsUnit m) :
    Function.Bijective fun B => P.pow B m := by
  obtain ⟨u, rfl⟩ := hm
  exact Function.bijective_iff_has_inverse.2 ⟨fun B => P.pow B ↑u⁻¹,
    fun B => by simp [← P.pow_mul, P.pow_one], fun B => by simp [← P.pow_mul, P.pow_one]⟩

noncomputable def uu (A : OnePlusSeries ℤ) : (ℤ⟦X⟧)ˣ :=
  Units.mkOfMulEqOne A.1 _ (mul_invOfUnit A.1 1 A.2)

theorem const_units (A : OnePlusSeries ℤ) (m : ℤ) :
    constantCoeff ((uu A ^ m : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = 1 :=
  congrArg Units.val (show Units.map (constantCoeff (R := ℤ)).toMonoidHom (uu A ^ m) = 1 by
    rw [map_zpow, show Units.map (constantCoeff (R := ℤ)).toMonoidHom (uu A) = 1 from Units.ext A.2, one_zpow])

noncomputable def zp (A : OnePlusSeries ℤ) (m : ℤ) : OnePlusSeries ℤ := ⟨_, const_units A m⟩

theorem c1 (A : OnePlusSeries ℤ) (m : ℤ) : coeff 1 (zp A m).1 = m * coeff 1 A.1 := by
  let f : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => coeff 1 (zp A n).1) fun a b => by
    simp only [zp, zpow_add, Units.val_mul, coeff_one_mul, const_units, mul_one]
  simpa [f, zp, uu] using f.apply_int ℤ m

noncomputable def Pz : PowerStructure ℤ where
  pow := zp
  pow_zero A := Subtype.ext (congrArg Units.val (zpow_zero (uu A)))
  pow_one A := Subtype.ext (congrArg Units.val (zpow_one (uu A)))
  mul_pow A B m := Subtype.ext <| congrArg Units.val <|
    (congrArg (· ^ m) (Units.ext rfl : uu (mulSeries A B) = uu A * uu B)).trans (mul_zpow _ _ m)
  pow_add A m n := Subtype.ext (congrArg Units.val (zpow_add (uu A) m n))
  pow_mul A m n := Subtype.ext <| congrArg Units.val <|
    (zpow_mul (uu A) m n).trans (congrArg (· ^ n) (Units.ext rfl : uu A ^ m = uu (zp A m)))
  oneSubX_neg_coeff1 m := (c1 _ _).trans (by simp [oneSubX, coeff_one])
  pow_substPow k hk A m := by
    have h : ∀ F : ℤ⟦X⟧, substPowRaw k F = expand k (by omega) F := fun F =>
      PowerSeries.ext fun n => by simp [substPowRaw, coeff_expand]
    apply Subtype.ext
    show ((uu (substPow k A) ^ m : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) = substPowRaw k ↑(uu A ^ m)
    rw [show uu (substPow k A) = Units.map (expand k (by omega : k ≠ 0)).toRingHom.toMonoidHom (uu A) from
      Units.ext (h _), ← map_zpow, h]
    rfl
  pow_congr N A B m h := by
    let q := Units.map (Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ N})).toMonoidHom
    have h1 : q (uu A) = q (uu B) := Units.ext <| Ideal.Quotient.eq.2 <|
      Ideal.mem_span_singleton.2 <| (agree_iff _ _ _).2 h
    exact (agree_iff _ _ _).1 <| Ideal.mem_span_singleton.1 <| Ideal.Quotient.eq.1 <|
      congrArg Units.val (show q (uu A ^ m) = q (uu B ^ m) by rw [map_zpow, map_zpow, h1])

theorem OMA.solution : type_of% @OMA.S_mo_158629.main := by
  refine ⟨fun R _ P A => ?_, fun R _ P₁ P₂ h A m => ?_, fun R _ P m hm => bij P hm,
    fun R _ P m hm => ?_, Pz, fun m hm ⟨B, hB⟩ => ?_, (bij Pz isUnit_one).existsUnique,
    (bij Pz isUnit_one.neg).existsUnique⟩
  · obtain ⟨b, hb⟩ := euler_exists P A
    refine ⟨b, hb, fun b' hb' k => ?_⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have e := (hb' _ _ le_rfl).trans (hb (n + 1) _ le_rfl).symm
      rw [prodSeries_succ, prodSeries_succ, (mul_E P (n + 1) hk _ _).2, (mul_E P (n + 1) hk _ _).2,
        prodSeries_congr n fun k h1 h2 => congrArg (E P k) (ih k (by omega) h1)] at e
      exact add_left_cancel e
  · have hE : ∀ c k, 1 ≤ k → E P₁ k c = E P₂ k c := fun c k hk => by
      rw [E_eq P₁ k hk, E_eq P₂ k hk, h]
    obtain ⟨b, hb⟩ := euler_exists P₁ A
    have hb2 := fun N j (hj : j ≤ N) =>
      prodSeries_congr N (fun k h1 _ => hE (b k) k h1) ▸ hb N j hj
    exact ops_ext fun n => by
      rw [pow_coeff_eq P₁ A b hb, pow_coeff_eq P₂ A b hb2,
        prodSeries_congr n fun k h1 _ => hE (b k * m) k h1]
  · have hinj : Function.Injective fun B => P.pow B m := fun B C h => ops_ext fun n => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | n
        · rw [ops_coeff0, ops_coeff0]
        have hT : truncSeries (n + 1) (fun i => coeff i B.1) =
            truncSeries (n + 1) (fun i => coeff i C.1) := by
          simp +contextual [truncSeries, ih]
        have e := core P B (n + 1) (by omega) m
        rw [show P.pow B m = P.pow C m from h, hT, core P C (n + 1) (by omega) m] at e
        exact (sub_eq_zero.1 (hm _ (by rw [mul_sub, e, sub_self]))).symm
    refine ⟨hinj, fun A => ⟨fun ⟨B, h⟩ => ?_,
      fun ⟨B, h⟩ => h ▸ ⟨_, ops_coeff0 B, fun k hk => core P B k hk m⟩, fun ⟨b, hb0, hb⟩ => ?_⟩⟩
    · subst h
      have e := core P B 1 le_rfl m
      rw [show truncSeries 1 (fun n => coeff n B.1) = oneSeries R from ops_ext fun i => by
        simp +contextual [truncSeries, oneSeries, coeff_one], pow_oneSeries] at e
      exact ⟨_, by simpa [oneSeries] using e⟩
    · let B : OnePlusSeries R := ⟨mk b, by simp [hb0]⟩
      refine ⟨B, ops_ext fun n => ?_⟩
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | n
        · rw [ops_coeff0, ops_coeff0]
        have e := core P B (n + 1) (by omega) m
        simp only [B, coeff_mk] at e
        have := diff ih (P.pow (truncSeries (n + 1) b) (-m)).1
        rw [e.trans (hb (n + 1) (by omega)).symm, (P.pow _ _).2, mul_one] at this
        exact sub_eq_zero.1 (left_eq_add.1 this)
  · have h : m * coeff 1 B.1 = 1 := (c1 B m).symm.trans
      ((congrArg (coeff 1 ·.1) hB).trans (by simp [oneAddX, coeff_one]))
    linarith [Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one _ h)]

end
