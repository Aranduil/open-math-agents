import OMAStatements.S_mo_196251

namespace SeriesGroup
open PowerSeries OMA.S_mo_196251
open scoped PowerSeries.WithPiTopology
abbrev F := ZMod 2
abbrev R := PowerSeries F
abbrev T := {a : R // constantCoeff a = 1}
abbrev Law [Group T] := ∀ a b : T, (a*b).val = a.val * subst (X*a.val^2) b.val
abbrev Near (n : ℕ) (a b : R) := X^n ∣ a-b
def Lead (n : ℕ) (a : R) := ∃ d : R, constantCoeff d = 1 ∧ a = X^n*d
abbrev AtD (n : ℕ) (a : T) := Lead n (a.val-1)
abbrev DepthSet [Group T] (H : Subgroup T) (n : ℕ) := ∃ x ∈ H, AtD n x
abbrev matchTo (a b : T) (n : ℕ) := ∀ m < n, coeff m a.val = coeff m b.val
abbrev dy (k u : ℕ) := (2*u+1)*2^k
abbrev Witness [Group T] (H : Subgroup T) (x : T) (n : ℕ) := ∃ y ∈ H, Lead n ((x*y).val-(y*x).val)
structure Facts [Group T] : Prop where
  ident : (1:T).val = 1
  hasDepth : ∀ x : T, x ≠ 1 → ∃ n, AtD n x
  notZero : ∀ x : T, ¬ AtD 0 x
  diff : ∀ {a b : T} {n}, Lead n (b.val-a.val) ↔ matchTo a b n ∧ coeff n a.val ≠ coeff n b.val
  mulD : ∀ (a b : T) {n}, AtD n b → Lead n ((a*b).val-a.val)
  move : ∀ a b : T, ∀ n, AtD n (a⁻¹*b) ↔ Lead n (b.val-a.val)
  replaceD : ∀ x y z : T, ∀ n, matchTo z y n → Lead n ((x*y).val-(y*x).val) → Lead n ((x*z).val-(z*x).val)
  squareD : ∀ (a : T) {n}, AtD n a → AtD (2*n) (a*a)
  commD : ∀ x y : T, ∀ {i k u}, AtD i x → i ≤ u → AtD (dy k u) y → ∃ j v, coeff (dy j v) y.val ≠ 0 ∧ dy j (v+i) ≤ dy k (u+i) ∧ Lead (dy j (v+i)) ((x*y).val-(y*x).val)

lemma hasIns (a : R) : HasSubst (X*a^2) := by
  apply HasSubst.of_constantCoeff_zero
  change constantCoeff (X*a^2) = 0
  simp
lemma constSub {v : R} (h : constantCoeff v = 0) (b : R) : constantCoeff (subst v b) = constantCoeff b := by
  have hv := HasSubst.of_constantCoeff_zero (show MvPowerSeries.constantCoeff v = 0 from h)
  conv_lhs => rw [eq_X_mul_shift_add_const b, subst_add hv, subst_mul hv, subst_X hv, subst_C]
  simp only [map_add, map_mul, h, zero_mul, zero_add]
  exact constantCoeff_C _
lemma twistedAssoc (a b c : R) : (a * subst (X*a^2) b) * subst (X*(a * subst (X*a^2) b)^2) c = a * subst (X*a^2) (b * subst (X*b^2) c) := by
  rw [subst_mul (hasIns a) b _, subst_comp_subst_apply (hasIns b) (hasIns a), subst_mul (hasIns a) X, subst_X (hasIns a), subst_pow (hasIns a), mul_pow, ← mul_assoc X, mul_assoc a]
lemma twistedInverse (a : T) : ∃ b : T, b.val * subst (X*b.val^2) a.val = 1 := by
  let v : R := X*a.val^2
  have h0 : constantCoeff v = 0 := by simp [v]
  have h1 : IsUnit (coeff 1 v) := by simp [v, coeff_zero_eq_constantCoeff, a.property]
  let w := v.substInvOfIsUnit h1
  have hw : HasSubst w := HasSubst.substInvOfIsUnit v h1
  have hw0 : constantCoeff w = 0 := constantCoeff_substInvOfIsUnit v h1
  have hcomp : subst w v = X := subst_substInvOfIsUnit_right v h0 h1
  let d : R := subst w a.val
  have hd : constantCoeff d = 1 := (constSub hw0 _).trans a.property
  obtain ⟨b, hb⟩ := (isUnit_iff_constantCoeff.mpr (hd ▸ isUnit_one) : IsUnit d)
  have hbi : (↑(b⁻¹) : R)*d = 1 := hb ▸ b.inv_val
  have hc : constantCoeff (↑(b⁻¹) : R) = 1 := by simpa [map_mul, hd] using congrArg constantCoeff hbi
  refine ⟨⟨_,hc⟩,?_⟩
  change (↑(b⁻¹) : R)*subst (X*(↑(b⁻¹) : R)^2) a.val = 1
  convert hbi using 2
  apply congrArg (fun v : R => subst v a.val)
  rw [show X = w*d^2 by simpa [v, d, subst_mul hw, subst_X hw, subst_pow hw] using hcomp.symm]
  rw [mul_assoc, ← mul_pow, mul_comm d, hbi, one_pow, mul_one]
lemma coordGroup : ∃ (_ : Group T), (1 : T).val = 1 ∧ Law := by
  let _ : Mul T := ⟨fun a b => ⟨a.val * subst (X*a.val^2) b.val, by rw [map_mul, constSub (by simp), a.property, b.property, one_mul]⟩⟩
  let _ : One T := ⟨⟨1, map_one _⟩⟩
  let _ : Inv T := ⟨fun a => (twistedInverse a).choose⟩
  have hA (a b c : T) : a*b*c = a*(b*c) := Subtype.ext (twistedAssoc a.val b.val c.val)
  have hO (a : T) : 1*a = a := by apply Subtype.ext; change 1*subst (X * (1:R)^2) a.val = a.val; simp
  have hI (a : T) : a⁻¹*a = 1 := Subtype.ext (twistedInverse a).choose_spec
  exact ⟨Group.ofLeftAxioms hA hO hI, rfl, fun _ _ => rfl⟩

instance tmul : ContinuousMul F := ⟨continuous_of_discreteTopology⟩
instance tring : IsTopologicalRing F where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
lemma powCont (n : ℕ) : Continuous (fun p : R × R => (X*p.1^2)^n) := by fun_prop
lemma subCoeffSum (a b : R) (n : ℕ) : coeff n (subst (X*a^2) b) = ∑ m ∈ Finset.range (n+1), coeff m b * coeff n ((X*a^2)^m) := by
  rw [coeff_subst' (hasIns a)]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hbad
  have hlt : ¬m ≤ n := by simpa using hbad
  exact hm (by simp [mul_pow, coeff_X_pow_mul', hlt])
lemma contSub : Continuous (fun p : R × R => subst (X*p.1^2) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (WithPiTopology.tendsto_iff_coeff_tendsto F _ _ _).mpr
  intro n
  simp only [subCoeffSum]
  apply Continuous.continuousAt
  apply continuous_finsetSum
  intro i hi
  exact ((WithPiTopology.continuous_coeff F i).comp continuous_snd).mul ((WithPiTopology.continuous_coeff F n).comp (powCont i))
lemma spaceCompact : CompactSpace T := by
  have : CompactSpace R := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → F))
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq (WithPiTopology.continuous_constantCoeff F) continuous_const).isCompact
lemma spaceTD : TotallyDisconnectedSpace T := by
  let _ : TotallyDisconnectedSpace R := inferInstanceAs (TotallyDisconnectedSpace ((Unit →₀ ℕ) → F))
  infer_instance
lemma automaticInv {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] (hm : Continuous fun p : G × G => p.1*p.2) : IsTopologicalGroup G := by
  refine { continuous_mul := hm, continuous_inv := continuous_iff_isClosed.mpr ?_ }
  intro s hs
  have hclosed : IsClosed {p : G × G | p.1*p.2=1 ∧ p.2 ∈ s} := (isClosed_eq hm continuous_const).inter (hs.preimage continuous_snd)
  have hc := (hclosed.isCompact.image continuous_fst).isClosed
  convert hc using 1
  ext x
  constructor
  · intro hx; exact ⟨(x,x⁻¹), ⟨mul_inv_cancel x, hx⟩, rfl⟩
  · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩,rfl⟩
    change a*b=1 at hab
    change a⁻¹ ∈ s
    rwa [mul_eq_one_iff_inv_eq.mp hab]
lemma topGroup [Group T] [CompactSpace T] (hm : Law) : IsTopologicalGroup T := by
  apply automaticInv
  apply continuous_induced_rng.mpr
  change Continuous fun p : T × T => (p.1*p.2).val
  simp_rw [hm]
  have ha : Continuous (fun p : T × T => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hb : Continuous (fun p : T × T => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hpair : Continuous (fun p : T × T => (p.1.val,p.2.val)) := ha.prodMk hb
  have h := contSub.comp hpair
  have hh := ha.mul h
  exact hh

instance charTwo : CharP R 2 := charP_of_injective_ringHom (f := (C : F →+* R)) MvPowerSeries.C_injective 2
lemma substNear {a b : R} (ha : HasSubst a) (hb : HasSubst b) {n : ℕ} (hab : Near n a b) (v : R) : Near n (subst a v) (subst b v) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub, sub_eq_zero, coeff_subst' ha, coeff_subst' hb]
  congr 1
  ext m
  have hd : X^n ∣ a^m-b^m := hab.trans (sub_dvd_pow_sub_pow _ _ _)
  have he := X_pow_dvd_iff.mp hd k hk
  rw [map_sub, sub_eq_zero] at he
  rw [he]
lemma twistSmall {a : R} {n : ℕ} (h : Near n a 1) (v : R) : Near (2*n+1) (subst (X*a^2) v) v := by
  conv_rhs => rw [← X_subst v]
  apply substNear (hasIns a) (HasSubst.of_constantCoeff_zero (by change constantCoeff X = 0; simp))
  obtain ⟨u,hu⟩ := h
  have he : a^2 - 1 = (X^n*u)^2 := by rw [← hu, sub_pow_char_of_commute 2 (Commute.one_right a), one_pow]
  refine ⟨u^2,?_⟩
  calc X*a^2-X = X*(a^2-1) := by ring
       _ = X^(2*n+1)*u^2 := by rw [he, mul_pow, ← pow_mul]; ring
lemma approxProd {a b : R} {n : ℕ} (ha : Near n a 1) (hb : Near n b 1) : Near (2*n) (a*subst (X*a^2) b) (a+b-1) := by
  have hd := twistSmall ha b
  have hd' := (pow_dvd_pow X (by omega : 2*n ≤ 2*n+1)).trans hd
  have he : X^(2*n) ∣ (a-1)*(b-1) := by rw [two_mul, pow_add]; exact mul_dvd_mul ha hb
  have h := dvd_add (dvd_mul_of_dvd_right hd' a) he
  convert h using 1; ring
lemma staysNear {a : R} {n : ℕ} (ha : Near n a 1) (b : R) : Near n (a*subst (X*a^2) b) b := by
  have hd := (pow_dvd_pow X (by omega : n ≤ 2*n+1)).trans (twistSmall ha b)
  have h := dvd_add (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_left ha b)
  convert h using 1; ring
lemma leadIff {a : R} {n : ℕ} : Lead n a ↔ X^n ∣ a ∧ coeff n a ≠ 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨dvd_mul_right _ _,by simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff, hu]⟩
  · rintro ⟨⟨u,rfl⟩,h⟩
    have bit_one : ∀ a : F, a ≠ 0 → a = 1 := by decide
    exact ⟨u,bit_one _ (by simpa [coeff_X_pow_mul',coeff_zero_eq_constantCoeff] using h),rfl⟩
lemma lead_transfer {a b : R} {n : ℕ} (h : Near (n+1) a b) : Lead n a ↔ Lead n b := by
  have hf (k : ℕ) (hk : k ≤ n) : coeff k a = coeff k b := by
    exact sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp h k (by omega))
  simp only [leadIff, X_pow_dvd_iff, hf n le_rfl]
  exact and_congr_left fun _ => forall_congr' fun k => forall_congr' fun hk => by rw [hf k (by omega)]
lemma existsLead {a : R} (h : a ≠ 0) : ∃ n, Lead n a := by
  classical
  have hex : ∃ n, coeff n a ≠ 0 := exists_coeff_ne_zero_iff_ne_zero.mpr h
  exact ⟨Nat.find hex,leadIff.mpr ⟨X_pow_dvd_iff.mpr fun m hm => not_not.mp (Nat.find_min hex hm), Nat.find_spec hex⟩⟩
lemma lead_unique {n m : ℕ} {a : R} (h : Lead n a) (h' : Lead m a) : n=m := by
  have s := leadIff.mp h
  have t := leadIff.mp h'
  rcases lt_trichotomy n m with h | h | h
  · exact (s.2 (X_pow_dvd_iff.mp t.1 n h)).elim
  · exact h
  · exact (t.2 (X_pow_dvd_iff.mp s.1 m h)).elim
lemma diffIff {a b : T} {n : ℕ} : Lead n (b.val-a.val) ↔ matchTo a b n ∧ coeff n a.val ≠ coeff n b.val := by
  simp only [leadIff, X_pow_dvd_iff, map_sub, sub_eq_zero, sub_ne_zero, matchTo, eq_comm (a := coeff _ b.val), ne_comm (a := coeff _ b.val)]
lemma mulDepth [Group T] (hm : Law) (a b : T) {n : ℕ} : AtD n b → Lead n ((a*b).val-a.val) := by
  rintro ⟨d,hd,he⟩
  let v : R := X*a.val^2
  have hv0 : constantCoeff v = 0 := by simp [v]
  have hv : HasSubst v := HasSubst.of_constantCoeff_zero hv0
  have hone : subst v (1:R) = 1 := by change subst v (C 1) = _; rw [subst_C, map_one]
  refine ⟨a.val * ((a.val^2)^n) * subst v d, by simp [constSub hv0 d, a.property,hd],?_⟩
  rw [hm, sub_eq_iff_eq_add.mp he]
  change a.val * subst v (X^n*d + 1) - a.val = _
  rw [subst_add hv, hone, subst_mul hv, subst_pow hv, subst_X hv]
  simp only [v,mul_pow]; ring
lemma moveLead [Group T] (h1 : (1:T).val = 1) (hm : Law) (a b : T) (n : ℕ) : AtD n (a⁻¹*b) ↔ Lead n (b.val-a.val) := by
  constructor
  · intro h; simpa using mulDepth hm a _ h
  · intro h
    have hne : (a⁻¹*b).val-1 ≠ 0 := by
      intro hz
      have hh : a⁻¹*b = 1 := Subtype.ext ((sub_eq_zero.mp hz).trans h1.symm)
      have hba : b=a := by simpa using congrArg (a * ·) hh
      simpa [hba] using (leadIff.mp h).2
    obtain ⟨m,hb⟩ := existsLead hne
    have h' : Lead m (b.val-a.val) := by simpa using mulDepth hm a _ hb
    exact lead_unique h' h ▸ hb
lemma commNear [Group T] (hm : Law) (x z y : T) {n : ℕ} (h : Near n z.val y.val) : Near (n+1) ((x*z).val-(z*x).val) ((x*y).val-(y*x).val) := by
  let v (t : T) : R := X*t.val^2
  have h0 t : constantCoeff (v t) = 0 := by simp [v]
  have hv t : HasSubst (v t) := HasSubst.of_constantCoeff_zero (h0 t)
  obtain ⟨d,hd⟩ := h
  have hA : X^(n+1) ∣ ((x*z).val-(x*y).val)-(z.val-y.val) := by
    have h0' : X ∣ x.val*(x.val^2)^n*subst (v x) d-d := X_dvd_iff.mpr (by simp [constSub (h0 x) d,x.property])
    have hA := mul_dvd_mul_left (X^n) h0'
    rw [hm,hm,← mul_sub,← subst_sub (hv x),hd,subst_mul (hv x),subst_pow (hv x),subst_X (hv x),pow_succ]
    convert hA using 1; simp only [v,mul_pow]; ring
  have hB : X^(n+1) ∣ ((z*x).val-(y*x).val)-(z.val-y.val) := by
    have hdiff : Near (n+1) (v z) (v y) := by
      refine ⟨d*(z.val+y.val),?_⟩
      change X*z.val^2-X*y.val^2 = _
      rw [pow_succ]; linear_combination X*(z.val+y.val)*hd
    have hs := substNear (hv z) (hv y) hdiff x.val
    have h2 : X ∣ subst (v y) x.val-1 := X_dvd_iff.mpr (by simp [constSub (h0 y),x.property])
    have hb := dvd_add (dvd_mul_of_dvd_right hs z.val) (mul_dvd_mul (show X^n ∣ z.val-y.val from ⟨d,hd⟩) h2)
    rw [hm,hm,pow_succ]
    convert hb using 1 <;> first | rfl | unfold v; ring
  obtain ⟨e,he⟩ := dvd_sub hA hB
  exact ⟨e,by rw [← he]; ring⟩
lemma squareDepth [Group T] (hm : Law) (a : T) {n : ℕ} (h : AtD n a) : AtD (2*n) (a*a) := by
  obtain ⟨d,hd,he⟩ := h
  apply (lead_transfer (b := a.val^2-1) ?_).mpr
  · refine ⟨d^2,by simp [hd],?_⟩
    rw [show a.val^2-1 = (a.val-1)^2 by rw [sub_pow_char_of_commute 2 (Commute.one_right a.val),one_pow],he,mul_pow,← pow_mul, Nat.mul_comm n 2]
  · have h' := dvd_mul_of_dvd_right (twistSmall (n := n) ⟨d,he⟩ a.val) a.val
    change X^(2*n+1) ∣ (a*a).val-1-(a.val^2-1)
    rw [hm]
    convert h' using 1; ring

lemma dyDecomp (m : ℕ) (hm : 0 < m) : ∃ k u, m = dy k u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m%2=0
    · obtain ⟨k,u,h⟩ := ih (m/2) (by omega) (by omega)
      exact ⟨k+1,u, by change m = (2*u+1)*2^(k+1); rw [pow_succ, ← mul_assoc]; change m = dy k u * 2; omega⟩
    · exact ⟨0,m/2,by simp [dy]; omega⟩
lemma dyInj {k v j u : ℕ} (h : dy k v = dy j u) : k=j ∧ v=u := by
  induction k generalizing j with
  | zero => cases j with
    | zero => simpa [dy] using h
    | succ j => simp only [dy,pow_zero,mul_one,pow_succ,← mul_assoc] at h; omega
  | succ k ih => cases j with
    | zero => simp only [dy,pow_zero,mul_one,pow_succ,← mul_assoc] at h; omega
    | succ j =>
      have e : dy k v * 2 = dy j u * 2 := by simpa only [dy,pow_succ,mul_assoc] using h
      have ⟨h1,h2⟩ := ih (by omega : dy k v = dy j u)
      exact ⟨by omega,h2⟩
lemma minimumWeights {k u j v i : ℕ} (hd : dy k u < dy j v) (hw : dy j (v+i) < dy k (u+i)) : j < k ∧ u < v := by
  have hdiff (k u : ℕ) : dy k (u+i) = dy k u + 2*i*2^k := by unfold dy; ring
  simp only [hdiff] at hw
  have hj : j < k := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*i) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  refine ⟨hj,?_⟩
  by_contra! h
  exact hd.not_ge (Nat.mul_le_mul (by omega : 2*v+1 ≤ 2*u+1) (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le))
lemma oddPower (a : R) (v : ℕ) : ∃ c : R, (1+a)^(2*v+1) = 1+a+a^2*c := by
  induction v with
  | zero => exact ⟨0, by simp⟩
  | succ v ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+(1+a+a^2*c),?_⟩
    rw [show 2*(v+1)+1 = (2*v+1)+2 by omega, pow_add, hc, add_pow_char_of_commute 2 (Commute.one_left a)]
    ring
lemma initialTerm (a : R) (v k : ℕ) : ∃ c : R, (1+a)^((2*v+1)*2^k) - 1 = a^(2^k)*(1+a*c) := by
  obtain ⟨b,hb⟩ := oddPower a v
  have he : (1+a)^(2*v+1) = 1 + a*(1+a*b) := hb.trans (by ring)
  rw [pow_mul, he, add_pow_char_pow_of_commute 2 k (Commute.one_left _), one_pow, mul_pow, add_pow_char_pow_of_commute 2 k (Commute.one_left _), one_pow]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^k ≠ 0 by positivity)
  refine ⟨a^j*b^(2^k),?_⟩
  rw [mul_pow, hj, pow_succ]; ring
lemma subDeltaCoeff (a b : R) (s : ℕ) : coeff s (subst (X*a^2) b - b) = ∑ m ∈ Finset.range (s+1), coeff m b * coeff s (X^m*(a^(2*m)-1)) := by
  rw [map_sub, subCoeffSum]
  simp only [mul_sub, mul_one, map_sub, Finset.sum_sub_distrib, mul_pow, pow_mul]
  congr 1
  simp [coeff_X_pow, mul_ite]
lemma weightLead (a : T) {i : ℕ} (ha : AtD i a) (k u : ℕ) : Lead (dy k (u+i)) (X^(dy k u)*(a.val^(2*dy k u)-1)) := by
  obtain ⟨c,hc⟩ := initialTerm (a.val-1) u (k+1)
  obtain ⟨d,hd,he⟩ := ha
  have heq : (2*u+1)*2^(k+1) = 2*dy k u := by unfold dy; rw [pow_succ]; ring
  rw [show 1+(a.val-1) = a.val by ring, heq] at hc
  refine ⟨d^(2^(k+1))*(1+(a.val-1)*c),by simp [hd, a.property],?_⟩
  have heq' : dy k (u+i) = dy k u+i*2^(k+1) := by unfold dy; rw [pow_succ]; ring
  rw [hc,he,heq',pow_add X (dy k u),mul_pow,pow_mul X i]; ring
lemma minTerm (a b : T) {i k u : ℕ} (ha : AtD i a) (hn : coeff (dy k u) b.val ≠ 0) : ∃ j v, coeff (dy j v) b.val ≠ 0 ∧ dy j (v+i) ≤ dy k (u+i) ∧ Lead (dy j (v+i)) (subst (X*a.val^2) b.val-b.val) := by
  classical
  let P (n : ℕ) := ∃ j v, coeff (dy j v) b.val ≠ 0 ∧ n = dy j (v+i)
  have hex : ∃ n, P n := ⟨_, k,u,hn,rfl⟩
  obtain ⟨j,v,hb,he⟩ := Nat.find_spec hex
  have hmin l t (ht : coeff (dy l t) b.val ≠ 0) : dy j (v+i) ≤ dy l (t+i) := he ▸ Nat.find_min' hex ⟨l,t,ht,rfl⟩
  have vanish l s (hlt : s ≤ dy j (v+i)) (hne : l ≠ dy j v) : coeff l b.val * coeff s (X^l*(a.val^(2*l)-1)) = 0 := by
    by_cases h0 : l=0
    · simp [h0]
    obtain ⟨l,t,rfl⟩ := dyDecomp l (by omega)
    by_cases hz : coeff (dy l t) b.val = 0
    · rw [hz,zero_mul]
    have hlt' : dy j (v+i) < dy l (t+i) := lt_of_le_of_ne (hmin _ _ hz) (by
      intro hh
      obtain ⟨rfl,ht⟩ := dyInj hh
      have := Nat.add_right_cancel ht
      exact hne (this ▸ rfl))
    rw [X_pow_dvd_iff.mp (leadIff.mp (weightLead a ha l t)).1 s (lt_of_le_of_lt hlt hlt'),mul_zero]
  have single (s : ℕ) (hs : s ≤ dy j (v+i)) (hs' : dy j v ≤ s) : coeff s (subst (X*a.val^2) b.val-b.val) = coeff (dy j v) b.val * coeff s (X^(dy j v)*(a.val^(2*dy j v)-1)) := by
    rw [subDeltaCoeff]
    apply Finset.sum_eq_single
    · intro l _ hne; exact vanish l s hs hne
    · simp [Finset.mem_range,show dy j v < s+1 by omega]
  refine ⟨j,v,hb,hmin _ _ hn,leadIff.mpr ⟨X_pow_dvd_iff.mpr ?_,?_⟩⟩
  · intro s hlt
    by_cases hs' : dy j v ≤ s
    · rw [single s hlt.le hs', X_pow_dvd_iff.mp (leadIff.mp (weightLead a ha j v)).1 s hlt,mul_zero]
    · rw [subDeltaCoeff]; apply Finset.sum_eq_zero; intro l hl; apply vanish l s hlt.le
      simp only [Finset.mem_range] at hl; omega
  · rw [single _ le_rfl (Nat.mul_le_mul_right _ (by omega : 2*v+1 ≤ 2*(v+i)+1))]
    exact mul_ne_zero hb (leadIff.mp (weightLead a ha j v)).2
lemma mkFacts [Group T] (h1 : (1:T).val=1) (hm : Law) : Facts := by
  refine ⟨h1,?_,?_,diffIff,mulDepth hm,moveLead h1 hm,?_,squareDepth hm,?_⟩
  · intro x hx
    exact existsLead (fun h => hx (Subtype.ext ((sub_eq_zero.mp h).trans h1.symm)))
  · intro x h
    exact (leadIff.mp h).2 (by simp [coeff_zero_eq_constantCoeff,x.property])
  · intro x y z n h hl
    exact (lead_transfer (commNear hm x z y (X_pow_dvd_iff.mpr (fun m hm => sub_eq_zero.mpr (h m hm) |> (by simpa using ·))))).mpr hl
  · intro x y i k u hxi hu hy
    have pos : dy k u ≠ 0 := by unfold dy; positivity
    have hyn : coeff (dy k u) y.val ≠ 0 := by simpa [map_sub,coeff_one,pos] using (leadIff.mp hy).2
    obtain ⟨j,v,hc,hw,⟨d,hd,he⟩⟩ := minTerm x y hxi hyn
    let a := x.val
    let b := y.val
    have he' : Lead (dy j (v+i)) (a*(subst (X*a^2) b-b)) := by
      refine ⟨a*d,by simp [a,x.property,hd],?_⟩
      change x.val*(subst (X*x.val^2) y.val-y.val) = _
      rw [he]; ring
    have hle : dy j (v+i)+1 ≤ 2*dy k u + 1 := by
      have h := Nat.mul_le_mul_right (2^k) (by omega : 2*(u+i)+1 ≤ 2*(2*u+1))
      rw [mul_assoc 2] at h
      exact Nat.succ_le_succ (hw.trans h)
    refine ⟨j,v,hc,hw,(lead_transfer ?_).mpr he'⟩
    have ht' := (pow_dvd_pow X hle).trans (twistSmall (leadIff.mp hy).1 a)
    rw [hm,hm]
    have hdvd := dvd_neg.mpr (dvd_mul_of_dvd_right ht' b)
    change X^(dy j (v+i)+1) ∣ (a*subst (X*a^2) b-b*subst (X*b^2) a)-a*(subst (X*a^2) b-b)
    convert hdvd using 1; ring

lemma bitTweak (x y z : F) (h : x ≠ z) (h' : x ≠ y) : y=z := by revert x y z; decide
lemma approximate [Group T] (f : Facts) (H K : Subgroup T) (hKH : K ≤ H) (b : T) (hb : b ∈ H) (m : ℕ) : (∀ n < m, DepthSet H n → DepthSet K n) → ∃ a ∈ K, matchTo a b m := by
  induction m with
  | zero => exact fun _ => ⟨1,K.one_mem,fun j h => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨a,ha,hab⟩ := ih (fun j hj => hn j (by omega))
    by_cases he : coeff n a.val = coeff n b.val
    · exact ⟨a,ha,fun m hm => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm|rfl; exact hab _ hm; exact he⟩
    have hd := (f.move a b n).mpr (f.diff.mpr ⟨hab,he⟩)
    obtain ⟨d,hdK,hd'⟩ := hn n (by omega) ⟨a⁻¹*b,H.mul_mem (H.inv_mem (hKH ha)) hb,hd⟩
    have ht := f.diff.mp (f.mulD a d hd')
    refine ⟨a*d,K.mul_mem ha hdK,fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm|rfl
    · exact (ht.1 m hm).symm.trans (hab m hm)
    · exact bitTweak _ _ _ he ht.2
lemma normalize [Group T] (f : Facts) (H : Subgroup T) (b : T) (hb : b ∈ H) (n N : ℕ) : ∃ y ∈ H, matchTo b y (n+1) ∧ ∀ m < N, n < m → DepthSet H m → coeff m y.val = 0 := by
  induction N with
  | zero => exact ⟨b,hb,fun _ _ => rfl,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨y,hy,he,hs⟩ := ih
    classical
    by_cases h : n < m ∧ DepthSet H m ∧ coeff m y.val ≠ 0
    · obtain ⟨hn,⟨d,hd,hd'⟩,hm⟩ := h
      have ht := f.diff.mp (f.mulD y d hd')
      refine ⟨y*d,H.mul_mem hy hd,fun z hz => (he _ hz).trans (ht.1 _ (by omega)),?_⟩
      intro z hz hnz hd
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hz|rfl
      · exact (ht.1 _ hz).symm.trans (hs _ hz hnz hd)
      · exact bitTweak _ _ _ hm ht.2
    · refine ⟨y,hy,he,?_⟩
      intro z hz hnz hd
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hz | rfl
      · exact hs _ hz hnz hd
      · by_contra hc; exact h ⟨hnz,hd,hc⟩
lemma depthMono [Group T] (f : Facts) (H : Subgroup T) {j k u : ℕ} (hjk : j ≤ k) (hd : DepthSet H (dy j u)) : DepthSet H (dy k u) := by
  induction k, hjk using Nat.le_induction with
  | base => exact hd
  | succ k hle ih =>
    obtain ⟨x,hx,hdx⟩ := ih
    exact ⟨x*x,H.mul_mem hx hx,(by simpa [dy,pow_succ, mul_comm, mul_assoc, mul_left_comm] using f.squareD x hdx)⟩
lemma witnessD [Group T] (f : Facts) {H : Subgroup T} {x : T} (hx : x ∈ H) {n} (w : Witness H x n) : DepthSet H n := by
  obtain ⟨y,hy,h⟩ := w
  exact ⟨(y*x)⁻¹*(x*y),H.mul_mem (H.inv_mem (H.mul_mem hy hx)) (H.mul_mem hx hy),(f.move _ _ _).mpr h⟩
lemma nextOrLower [Group T] (f : Facts) (H : Subgroup T) (x : T) (hx : x ∈ H) (i : ℕ) (hxi : AtD i x) (k u : ℕ) (hu : i ≤ u) (d : DepthSet H (dy k u)) : Witness H x (dy k (u+i)) ∨ ∃ j < k, ∃ v ≥ u, ¬ DepthSet H (dy j v) ∧ DepthSet H (dy j (v+i)) := by
  obtain ⟨b,hb,hd⟩ := d
  obtain ⟨y,hy,he,hz⟩ := normalize f H b hb (dy k u) (dy k (u+i)+1)
  have hd' : Lead (dy k u) (b.val-(1:T).val) := f.ident ▸ hd
  obtain ⟨hb0,hb1⟩ := f.diff.mp hd'
  have hh : AtD (dy k u) y := by
    change Lead _ (y.val-1); rw [← f.ident]; apply f.diff.mpr
    exact ⟨fun m hm => (hb0 m hm).trans (he m (by omega)),(he (dy k u) (Nat.lt_succ_self _)) ▸ hb1⟩
  obtain ⟨j,v,hc,hw,hdiff⟩ := f.commD x y hxi hu hh
  by_cases eq : dy j (v+i) = dy k (u+i)
  · exact Or.inl ⟨y,hy,eq ▸ hdiff⟩
  right
  have lt : dy k u < dy j v := by
    by_contra! h
    rcases h.lt_or_eq with hl|heq
    · have he' := (hb0 (dy j v) hl).trans (he _ (by omega))
      have pos : dy j v ≠ 0 := by unfold dy; positivity
      exact hc (by simpa [f.ident,coeff_one,pos] using he'.symm)
    · obtain ⟨rfl,rfl⟩ := dyInj heq; exact eq rfl
  have ⟨hj,hv⟩ := minimumWeights lt (lt_of_le_of_ne hw eq)
  have hle : dy j v ≤ dy j (v+i) := Nat.mul_le_mul_right _ (by omega)
  exact ⟨j,hj,v,hv.le,fun h => hc (hz _ (by omega) lt h),witnessD f hx ⟨y,hy,hdiff⟩⟩
def Tail (S : ℕ → ℕ → Prop) (q k r : ℕ) := ∃ b, ∀ u ≥ b, u % q = r → S k u
lemma uniformTail (S : ℕ → ℕ → Prop) (hm : ∀ {k l u}, k ≤ l → S k u → S l u) (q : ℕ) (hq : 0 < q) : ∃ b, ∀ k u, b ≤ u → Tail S q k (u % q) → S k u := by
  classical
  have bound (r : Fin q) : ∃ b, ∀ k u, b ≤ u → u % q = r.val → Tail S q k r → S k u := by
    by_cases h : ∃ k, Tail S q k r
    · obtain ⟨b,hb⟩ := Nat.find_spec h
      exact ⟨b,fun k u hu hr ht => hm (Nat.find_min' h ht) (hb u hu hr)⟩
    · exact ⟨0,fun k u _ _ ht => (h ⟨k,ht⟩).elim⟩
  choose b hb using bound
  refine ⟨Finset.univ.sup b,fun k u hu ht => ?_⟩
  let r : Fin q := ⟨u % q, Nat.mod_lt _ hq⟩
  exact hb r k u (le_trans (Finset.le_sup (f := b) (Finset.mem_univ r)) hu) rfl ht
lemma reachesTail {T : ℕ → Prop} {v q : ℕ} (h : ∀ i, T (v + i*q)) : ∀ u ≥ v, u % q = v % q → T u := by
  intro u hu hm
  have he := Nat.mod_add_div u q
  have he' := Nat.mod_add_div v q
  have hle : v / q ≤ u / q := Nat.div_le_div_right hu
  convert h (u/q-v/q) using 1
  rw [Nat.sub_mul, Nat.mul_comm (u/q), Nat.mul_comm (v/q)]; omega
lemma eventualWitness (S W : ℕ → ℕ → Prop) (q b : ℕ) (hq : q ≤ b) (hback : ∀ k u, b ≤ u → Tail S q k (u % q) → S k u) (wd : ∀ k u, W k u → S k u) (ht : ∀ k u, q ≤ u → S k u → W k (u+q) ∨ ∃ j < k, ∃ v ≥ u, ¬ S j v ∧ S j (v+q)) : ∀ k u, b+q ≤ u → S k u → W k u := by
  have go : ∀ k u, b ≤ u → S k u → W k (u+q) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu hs
      rcases ht k u (by omega) hs with h | ⟨j,hj,v,hv,hn,hnext⟩
      · exact h
      · exfalso
        apply hn
        apply hback j v (hu.trans hv)
        refine ⟨v+q, ?_⟩
        intro w hw hr
        apply reachesTail (T := S j) (v := v+q) (q := q) _ w hw (by simpa using hr)
        intro i
        induction i with
        | zero => simpa using hnext
        | succ i hi => rw [Nat.succ_mul, ← Nat.add_assoc]; exact wd _ _ (ih j hj _ (by omega) hi)
  intro k u hu hs
  have he : u-q+q = u := by omega
  rw [← he]
  apply go k (u-q) (by omega)
  apply hback k (u-q) (by omega)
  refine ⟨u, ?_⟩
  intro w hw hr
  apply reachesTail (T := S k) (v := u) (q := q) _ w hw ?_
  · intro i
    induction i with
    | zero => simpa using hs
    | succ i hi => rw [Nat.succ_mul,← Nat.add_assoc]; exact wd _ _ (go _ _ (by omega) hi)
  · conv_rhs => rw [← he, Nat.add_mod_right]
    exact hr
lemma denseOfMatch [Group T] (K H : Subgroup T) (hKH : K ≤ H) (hc : IsClosed (H : Set T)) (ha : ∀ y ∈ H, ∀ n, ∃ z ∈ K, matchTo z y n) : closure (K : Set T) = H := by
  refine Set.Subset.antisymm (closure_minimal hKH hc) (fun y hy => ?_)
  choose z hz hm using ha y hy
  apply mem_closure_of_tendsto (f := z) (b := Filter.atTop) _ (Filter.Eventually.of_forall hz)
  apply tendsto_subtype_rng.mpr
  apply (WithPiTopology.tendsto_iff_coeff_tendsto F _ _ _).mpr
  intro i
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop i] with j hj using (hm j i hj).symm
lemma genSeeds [Group T] (fct : Facts) (H : Subgroup T) (hc : IsClosed (H : Set T)) (x : T) (hx : x ∈ H) (cap : ℕ) (hw : ∀ k u, cap ≤ u → DepthSet H (dy k u) → Witness H x (dy k u)) : ∃ n, TopGen H n := by
  classical
  let possible (u : ℕ) := ∃ k, DepthSet H (dy k u)
  let f (u : ℕ) : T := if h : possible u then (Nat.find_spec h).choose else 1
  have hf (u : ℕ) : f u ∈ H := by
    by_cases h : possible u
    · simpa [f,h] using (Nat.find_spec h).choose_spec.1
    · simp [f,h]
  let s : Finset T := insert x ((Finset.range cap).image f)
  let K := Subgroup.closure (s : Set T)
  have hk : K ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro y hy
    simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_image] at hy
    rcases hy with rfl|⟨u,_,rfl⟩; exact hx; exact hf u
  have hxK : x ∈ K := Subgroup.subset_closure (by simp [s])
  have h0 : ¬ DepthSet H 0 := fun ⟨a,_,ha⟩ => fct.notZero a ha
  have allD (n : ℕ) : DepthSet H n → DepthSet K n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hD
      have hn : 0 < n := by by_contra! hn; exact h0 (by simpa [show n=0 by omega] using hD)
      obtain ⟨k,u,rfl⟩ := dyDecomp n hn
      by_cases hu : u < cap
      · have hp : possible u := ⟨k,hD⟩
        have hfK : f u ∈ K := Subgroup.subset_closure (by simp [s]; exact Or.inr ⟨u,hu,rfl⟩)
        apply depthMono fct K (Nat.find_min' hp hD)
        refine ⟨f u,hfK,?_⟩
        simpa [f,hp] using (Nat.find_spec hp).choose_spec.2
      · obtain ⟨y,hy,hyDiff⟩ := hw k u (by omega) hD
        obtain ⟨z,hz,hzM⟩ := approximate fct H K hk y hy _ ih
        exact witnessD fct hxK ⟨z,hz,fct.replaceD x y z _ hzM hyDiff⟩
  exact ⟨s.card,s,le_rfl,denseOfMatch K H hk hc (fun y hy n => approximate fct H K hk y hy n (fun m _ => allD m))⟩
lemma allFG [Group T] (f : Facts) (H : Subgroup T) (hc : IsClosed (H : Set T)) : ∃ n, TopGen H n := by
  classical
  by_cases hex : ∃ x ∈ H, x ≠ 1
  · obtain ⟨x,hx,hn⟩ := hex
    obtain ⟨i,hi⟩ := f.hasDepth x hn
    have hip : 0 < i := by by_contra! hz; exact f.notZero x (by simpa [show i=0 by omega] using hi)
    let S k u := DepthSet H (dy k u)
    let W k u := Witness H x (dy k u)
    obtain ⟨b,hb⟩ := uniformTail S (depthMono f H) i hip
    exact genSeeds f H hc x hx (max b i+i) (eventualWitness S W i (max b i) (le_max_right _ _) (fun k u hu => hb k u ((le_max_left _ _).trans hu)) (fun _ _ => witnessD f hx) (nextOrLower f H x hx i hi))
  · have heq : H = ⊥ := bot_unique fun x hx => Subgroup.mem_bot.mpr (by by_contra h; exact hex ⟨x,hx,h⟩)
    subst H
    exact ⟨0,∅,by simp,by simpa only [Finset.coe_empty, Subgroup.closure_empty] using hc.closure_eq⟩

lemma colBound {G : Type} [Group G] [TopologicalSpace G] {n k : ℕ} (H : Subgroup G) (c : Fin k → G → F) (hc : ∀ i, Continuous (c i)) (hm : ∀ i a, a ∈ H → ∀ b, b ∈ H → c i (a*b) = c i a + c i b) (sep : ∀ i j, i ≠ j → ∃ x ∈ H, c i x ≠ c j x) (gen : TopGen H n) : k ≤ 2^n := by
  classical
  obtain ⟨s,hs,he⟩ := gen
  have hle : Subgroup.closure (s : Set G) ≤ H := fun x hx => by
    change x ∈ (H : Set G)
    rw [← he]; exact subset_closure hx
  have hinj : Function.Injective (fun i : Fin k => fun x : s => c i x.val) := by
    intro i j h
    have hone (l : Fin k) : c l 1 = 0 := by
      have eq := hm l 1 H.one_mem 1 H.one_mem
      simp only [mul_one] at eq; linear_combination -eq
    have hinv (l : Fin k) (x : G) (hx : x ∈ H) : c l x⁻¹ = -c l x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hm l _ (H.inv_mem hx) _ hx, inv_mul_cancel, hone]
    have agree : (Subgroup.closure (s : Set G) : Set G) ⊆ {x | c i x = c j x} := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx => exact congrFun h ⟨x,hx⟩
      | one => exact (hone i).trans (hone j).symm
      | mul x y hx hy hx' hy' => exact (hm i _ (hle hx) _ (hle hy)).trans ((congrArg₂ (·+·) hx' hy').trans (hm j _ (hle hx) _ (hle hy)).symm)
      | inv x hx hx' => exact (hinv i _ (hle hx)).trans ((congrArg Neg.neg hx').trans (hinv j _ (hle hx)).symm)
    have hall := closure_minimal agree (isClosed_eq (hc i) (hc j))
    rw [he] at hall
    by_contra hn
    obtain ⟨x,hx,hn'⟩ := sep i j hn
    exact hn' (hall hx)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, ZMod.card] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by decide) hs)
lemma infiniteRank [Group T] (h1 : (1:T).val = 1) (hm : Law) : ¬ ∃ n, ∀ H : Subgroup T, IsClosed (H : Set T) → TopGen H n := by
  have nearMul {n} {a : T} (h : Near n a.val 1) (b : T) : Near n (a*b).val b.val := by rw [hm]; exact staysNear h _
  have appMul {n} {a b : T} (ha : Near n a.val 1) (hb : Near n b.val 1) : Near (2*n) (a*b).val (a.val+b.val-1) := by rw [hm]; exact approxProd ha hb
  rintro ⟨n,hn⟩
  let k := 2^n+1
  have hk : 0 < k := Nat.succ_pos _
  let H : Subgroup T := {
    carrier := {a | Near k a.val 1}
    one_mem' := by simp [h1, Near]
    mul_mem' := by
      intro a b ha hb
      change Near k _ _ at ha hb ⊢
      have h := dvd_add (nearMul ha b) hb
      simpa only [sub_add_sub_cancel] using h
    inv_mem' := by
      intro a ha
      have h := nearMul ha a⁻¹
      rw [mul_inv_cancel, h1] at h
      exact dvd_sub_comm.mp h }
  have hc (j : ℕ) : Continuous (fun x : T => coeff j x.val) := (WithPiTopology.continuous_coeff F j).comp continuous_subtype_val
  have hclosed : IsClosed (H : Set T) := by
    change IsClosed {a : T | X^k ∣ a.val-1}
    simp_rw [X_pow_dvd_iff, map_sub, sub_eq_zero, Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hc j) continuous_const
  have bad := colBound H (fun i : Fin k => fun a => coeff (k+i.val) a.val) (fun i => hc _) (by
    intro i a ha b hb
    have eq := X_pow_dvd_iff.mp (appMul (n := k) ha hb) (k+i.val) (by have := i.isLt; omega)
    have hnz : k+i.val ≠ 0 := by omega
    simpa [hnz, PowerSeries.coeff_one, sub_eq_zero] using eq) (by
    intro i j hij
    have hd : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    refine ⟨⟨1+X^(k+i.val),by simp⟩, ?_, ?_⟩
    · change X^k ∣ 1+X^(k+i.val)-(1:R); simp [pow_add]
    · simp [coeff_X_pow, coeff_one, hd]) (hn H hclosed)
  omega
end SeriesGroup

open SeriesGroup
open scoped PowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_mo_196251.main := by
  obtain ⟨g,h1,hm⟩ := coordGroup
  letI : Group T := g
  letI := spaceCompact
  exact ⟨T,g,inferInstance,topGroup hm,spaceCompact,inferInstance,spaceTD,allFG (mkFacts h1 hm),infiniteRank h1 hm⟩