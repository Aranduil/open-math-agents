import OMAStatements.S_oeis_a208826

-- Credit: @RiverMint78

namespace Necklace208826

open OMA.S_oeis_a208826 Finset PowerSeries MulAction DihedralGroup
open scoped Pointwise

-- Shift the labels to the interval from zero to 2n and extract the coefficient of degree 5n.
def neckShift (n : ℕ) : Lab n ≃
    {f : ZMod 5 → Fin (2*n+1) // ∑ i, (f i : ℕ) = 5*n} where
  toFun f := ⟨fun i => ⟨(f.1 i + n).toNat, by
    have hi := abs_le.mp (f.2.1 i)
    omega⟩, by
      change (∑ i : ZMod 5, (f.1 i + (n:ℤ)).toNat) = 5*n
      have hnn (i : ZMod 5) : 0 ≤ f.1 i + (n:ℤ) := by have hi := abs_le.mp (f.2.1 i); omega
      apply Int.ofNat_inj.mp
      push_cast
      simp only [Int.toNat_of_nonneg (hnn _)]
      simp [Finset.sum_add_distrib, f.2.2, ZMod.card]⟩
  invFun g := ⟨fun i => (g.1 i : ℤ) - n, fun i => by
    change |(g.1 i : ℤ) - n| ≤ n
    apply abs_le.mpr
    have := (g.1 i).isLt
    omega, by
      have h := congrArg (fun j : ℕ => (j : ℤ)) g.2
      push_cast at h
      simp [Finset.sum_sub_distrib, h, ZMod.card]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have hi := abs_le.mp (f.2.1 i)
    change (((f.1 i + n).toNat : ℤ) - n) = f.1 i
    omega
  right_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (((g.1 i : ℤ) - n + n).toNat) = _
    simp

lemma neck_coeff (n : ℕ) :
    (Nat.card (Lab n) : ℚ) =
    coeff (5*n) ((∑ j : Fin (2*n+1), (X : PowerSeries ℚ) ^ (j:ℕ)) ^ 5) := by
  classical
  have hpow : (∑ j : Fin (2*n+1), (X : PowerSeries ℚ) ^ (j:ℕ)) ^ 5 =
      ∑ f : ZMod 5 → Fin (2*n+1), (X : PowerSeries ℚ) ^ (∑ i, (f i : ℕ)) := by
    simpa [← Finset.prod_pow_eq_pow_sum, ZMod.card] using
      (Fintype.prod_sum (fun (_ : ZMod 5) (j : Fin (2*n+1)) => (X : PowerSeries ℚ) ^ (j:ℕ)))
  rw [Nat.card_congr (neckShift n), Nat.card_eq_fintype_card, Fintype.card_subtype,
    hpow, map_sum]
  simp [coeff_X_pow, eq_comm]


lemma neck_choose4 (k : ℕ) :
    ((k+4).choose 4 : ℚ) = (k+1)*(k+2)*(k+3)*(k+4)/24 := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose k 4
  norm_num [Nat.ascFactorial, Nat.factorial] at h
  have hQ : ((k:ℚ)+1)*((k:ℚ)+2)*((k:ℚ)+3)*((k:ℚ)+4) = 24*((k+4).choose 4 : ℚ) := by
    exact_mod_cast (show (k+1)*(k+2)*(k+3)*(k+4) = 24*(k+4).choose 4 by
      rw [← h]; ring)
  linarith

lemma neck_total (n : ℕ) : (Nat.card (Lab n) : ℚ) =
    (115*(n:ℚ)^4 + 230*(n:ℚ)^3 + 185*(n:ℚ)^2 + 70*(n:ℚ) + 12)/12 := by
  rw [neck_coeff]
  let k := 2*n+1
  let P := ∑ j : Fin k, (X : PowerSeries ℚ) ^ (j:ℕ)
  let G := (mk 1 : PowerSeries ℚ)
  let F := G ^ 5
  have hg : P * (1-X) = 1-X^k := by
    dsimp [P]
    rw [Fin.sum_univ_eq_sum_range (fun j => (X : PowerSeries ℚ)^j)]
    exact geom_sum_mul_neg X k
  have hP : P = G * (1-X^k) := by
    rw [← hg, mul_left_comm, mk_one_mul_one_sub_eq_one, mul_one]
  have hm : P ^ 5 = F - 5 • (F * X^k) + 10 • (F * X^(k*2)) - 10 • (F * X^(k*3))
      + 5 • (F * X^(k*4)) - F * X^(k*5) := by
    rw [hP]
    dsimp only [F]
    simp only [pow_mul, nsmul_eq_mul]
    ring
  have hF (d : ℕ) : coeff d F = ((d+4).choose 4 : ℚ) := by
    change coeff d ((mk 1 : PowerSeries ℚ)^(4+1)) = _
    rw [mk_one_pow_eq_mk_choose_add, coeff_mk, Nat.add_comm]
  change coeff (5*n) (P^5) = _
  rw [hm]
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', hF]
  dsimp [k]
  rcases n with _ | _ | t
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have hsub1 : 5*(t+2) - (2*(t+2)+1) = 3*t+5 := by omega
    have hsub2 : 5*(t+2) - (2*(t+2)+1)*2 = t := by omega

    simp (disch := omega) only [if_pos, if_neg,
      show t+1+1 = t+2 from rfl, hsub1, hsub2, neck_choose4]
    push_cast
    ring

instance (n : ℕ) : Finite (Lab n) := Finite.of_injective _ (neckShift n).injective

-- Apply Burnside to the action of the ten dihedral symmetries.
def neckPerm : DihedralGroup 5 → Equiv.Perm (ZMod 5)
  | .r s => Equiv.addLeft s
  | .sr s => Equiv.subLeft s

def neckAct {n : ℕ} (g : DihedralGroup 5) (f : Lab n) : Lab n :=
  ⟨fun i => f.1 (neckPerm g i),
    fun i => f.2.1 (neckPerm g i), (Equiv.sum_comp (neckPerm g) f.1).trans f.2.2⟩

instance neckAction (n : ℕ) : MulAction (DihedralGroup 5) (Lab n) where
  smul := neckAct
  one_smul f := by
    apply Subtype.ext
    funext i
    change f.1 (0 + i) = f.1 i
    rw [zero_add]
  mul_smul g h f := by
    apply Subtype.ext
    funext i
    change f.1 (neckPerm (g*h) i) = f.1 (neckPerm h (neckPerm g i))
    apply congrArg f.1
    cases g <;> cases h <;> simp [neckPerm] <;> ring
lemma neck_same (n : ℕ) (f g : Lab n) :
    Same n f g ↔ (MulAction.orbitRel (DihedralGroup 5) (Lab n)) f g := by
  change Same n f g ↔ ∃ h : DihedralGroup 5, h • g = f
  constructor
  · rintro ⟨s, hrs | hrs⟩
    · exact ⟨.r s, Subtype.ext (funext fun i => (hrs i).symm)⟩
    · exact ⟨.sr s, Subtype.ext (funext fun i => (hrs i).symm)⟩
  · rintro ⟨h, rfl⟩
    cases h with
    | r s => exact ⟨s, Or.inl (fun _ => rfl)⟩
    | sr s => exact ⟨s, Or.inr (fun _ => rfl)⟩

def neckZero (n : ℕ) : Lab n := ⟨fun _ => 0, by simp⟩

lemma neck_fixi (n : ℕ) :
    Nat.card (MulAction.fixedBy (Lab n) (DihedralGroup.r (0 : ZMod 5))) = Nat.card (Lab n) := by
  rw [DihedralGroup.r_zero, MulAction.fixedBy_one_eq_univ]
  exact Nat.card_congr (Equiv.Set.univ _)

lemma neck_fixr (n : ℕ) (s : ZMod 5) (hs : s ≠ 0) :
    Nat.card (MulAction.fixedBy (Lab n) (DihedralGroup.r s)) = 1 := by
  have hgen : ∀ s i : ZMod 5, s ≠ 0 → ∃ k : Fin 5, (k.val : ZMod 5) * s = i := by decide
  have onlyZero (f : Lab n) (h : DihedralGroup.r s • f = f) : f = neckZero n := by
    have step (i : ZMod 5) : f.1 (s + i) = f.1 i := congrFun (congrArg Subtype.val h) i
    have iter (k : ℕ) (i : ZMod 5) : f.1 ((k : ZMod 5)*s+i) = f.1 i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, show (k : ZMod 5)*s+s+i=s+((k : ZMod 5)*s+i) by ring, step, ih]
    have const (i : ZMod 5) : f.1 i = f.1 0 := by
      obtain ⟨k, hk⟩ := hgen s i hs
      simpa only [hk, add_zero] using iter k.val 0
    have hsum := f.2.2
    have sum0 : ∑ _ : ZMod 5, f.1 0 = 0 := (Finset.sum_congr rfl fun i _ => (const i).symm).trans hsum
    simp [ZMod.card] at sum0
    exact Subtype.ext (funext fun i => (const i).trans (by simpa [neckZero] using sum0))
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun f g => Subtype.ext ((onlyZero _ f.2).trans (onlyZero _ g.2).symm)⟩, ?_⟩
  exact ⟨⟨neckZero n, rfl⟩⟩


abbrev NeckFixed (n : ℕ) := {f : Lab n // ∀ i, f.1 i = f.1 (-i)}

-- All five reflections are conjugate, so one fixed set suffices.
lemma neck_fixes (n : ℕ) (s : ZMod 5) :
    Nat.card (fixedBy (Lab n) (sr s)) = Nat.card (NeckFixed n) := by
  have conj : ∀ t : ZMod 5, ∃ g : DihedralGroup 5, g*sr 0*g⁻¹ = sr t := by decide
  obtain ⟨g,hg⟩ := conj s
  rw [← hg,← smul_fixedBy,Nat.card_coe_set_eq,Set.ncard_smul_set,← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  change (sr 0 • f = f) ↔ _
  constructor
  · intro h i
    have e : f.1 (0-i) = f.1 i := congrFun (congrArg Subtype.val h) i
    simpa using e.symm
  intro h
  apply Subtype.ext
  funext i
  change f.1 (0-i)=f.1 i
  simpa using (h i).symm
lemma neck_orbit (n : ℕ) : 10 * (a n : ℚ) =
    (Nat.card (Lab n) : ℚ) + 4 + 5 * (Nat.card (NeckFixed n) : ℚ) := by
  classical
  let countFix (g : DihedralGroup 5) := Nat.card (MulAction.fixedBy (Lab n) g)
  have hsum := Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup (DihedralGroup 5) (Lab n))
  have ho : a n = Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 5) (Lab n)) :=
    Nat.card_congr (Quot.congrRight (neck_same n))
  rw [Nat.card_sigma, Nat.card_prod, DihedralGroup.nat_card, ← ho] at hsum
  change (∑ g, countFix g) = a n * 10 at hsum
  rw [← (@DihedralGroup.equivSum 5).symm.sum_comp countFix, Fintype.sum_sum_type] at hsum
  change (∑ s : ZMod 5, countFix (.r s)) + (∑ s : ZMod 5, countFix (.sr s)) = a n * 10 at hsum
  have hr (s : ZMod 5) : countFix (.r s) = if s = 0 then Nat.card (Lab n) else 1 := by
    by_cases hs : s = 0
    · rw [if_pos hs, hs]
      exact neck_fixi n
    · rw [if_neg hs]
      exact neck_fixr n s hs
  have href (s : ZMod 5) : countFix (.sr s) = Nat.card (NeckFixed n) := neck_fixes n s
  simp_rw [hr, href] at hsum
  have hrot (b : ℕ) : (∑ s : ZMod 5, if s = 0 then b else 1) = b + 4 := by
    change (∑ s : Fin 5, if s = 0 then b else 1) = _
    simp [Fin.sum_univ_succ]
  rw [hrot] at hsum
  simp [ZMod.card] at hsum
  exact_mod_cast (show 10 * a n = Nat.card (Lab n) + 4 + 5 * Nat.card (NeckFixed n) by omega)
-- A reflection fixes the labelings (-2s, b, s-b, s-b, b). Count the allowed b for each s.
lemma neck_sum5 (f : ZMod 5 → ℤ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  ring

lemma neck_symmetric_sum (w : ℤ) (h : ℕ) :
    ∑ s ∈ Icc (-(h:ℤ)) (h:ℤ), (w - |s|) =
      (2*(h:ℤ)+1)*w - (h:ℤ)*(h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hset : Icc (-((h:ℤ)+1)) ((h:ℤ)+1) =
        insert (-((h:ℤ)+1)) (insert ((h:ℤ)+1) (Icc (-(h:ℤ)) (h:ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    push_cast
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    rw [abs_neg, abs_of_nonneg (show 0 ≤ (h:ℤ)+1 by omega)]
    ring


-- The sum s of the labels at 1 and 2 fixes the label at zero.
-- Once s is chosen the label at 1 ranges through a single interval.
private lemma reflect (n : ℕ) :
    (Nat.card (NeckFixed n) : ℤ) =
      (2*((n:ℤ)/2)+1)*(2*(n:ℤ)+1) - ((n:ℤ)/2)*((n:ℤ)/2+1) := by
  classical
  let A := Icc (-((n:ℤ)/2)) ((n:ℤ)/2)
  let B (s : ℤ) := Icc (max (-(n:ℤ)) (s-n)) (min (n:ℤ) (s+n))
  let _ := Fintype.ofFinite (NeckFixed n)
  have prop (f : NeckFixed n) :
      f.1.1 3 = f.1.1 2 ∧ f.1.1 4 = f.1.1 1 ∧ f.1.1 0 = -2*(f.1.1 1+f.1.1 2) := by
    have h := f.1.2.2
    rw [neck_sum5] at h
    have j : f.1.1 3 = f.1.1 2 := f.2 3
    have k : f.1.1 4 = f.1.1 1 := f.2 4
    omega
  have cnt : Nat.card (NeckFixed n) = ∑ s ∈ A, (B s).card := by
    rw [Nat.card_eq_fintype_card,← card_univ,← card_sigma]
    apply card_bij (fun f _ => ⟨f.1.1 1 + f.1.1 2,f.1.1 1⟩)
    · intro f _
      have := prop f
      have := abs_le.mp (f.1.2.1 0)
      have := abs_le.mp (f.1.2.1 1)
      have := abs_le.mp (f.1.2.1 2)
      simp only [mem_sigma,A,B,mem_Icc,max_le_iff,le_min_iff]
      omega
    · intro f _ g _ e
      have := prop f
      have := prop g
      simp only [Sigma.mk.injEq,heq_eq_eq] at e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have all : ∀ i : ZMod 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
      rcases all i with rfl|rfl|rfl|rfl|rfl <;> omega
    rintro ⟨s,b⟩ h
    simp only [mem_sigma,A,B,mem_Icc,max_le_iff,le_min_iff] at h
    let w : ZMod 5 → ℤ := fun i => if i=0 then -2*s else if i=1 ∨ i=4 then b else s-b
    have hw : ∀ i, |w i| ≤ n := by
      intro i
      unfold w
      split_ifs <;> apply abs_le.mpr <;> omega
    have e : ∑ i, w i = 0 := by
      rw [neck_sum5]
      change -2*s+b+(s-b)+(s-b)+b = 0
      ring
    refine ⟨⟨⟨w,hw,e⟩,by intro i;fin_cases i <;> rfl⟩,mem_univ _,?_⟩
    change (⟨b+(s-b),b⟩ : Σ _ : ℤ, ℤ) = _
    rw [add_sub_cancel]
  rw [cnt,Nat.cast_sum]
  trans ∑ s ∈ A, (2*(n:ℤ)+1-|s|)
  · refine sum_congr rfl fun s hs => ?_
    have := mem_Icc.mp hs
    unfold B
    rw [Int.card_Icc_of_le _ _ (by omega)]
    rw [abs_eq_max_neg]
    omega
  simpa only [A,Int.natCast_div,Nat.cast_ofNat] using neck_symmetric_sum (2*(n:ℤ)+1) (n/2)

private lemma closed (n : ℕ) :
    (a n : ℚ) = (46*n^4+92*n^3+116*n^2+70*n+39+(18*n+9)*(-1)^n)/48 := by
  have ref : (Nat.card (NeckFixed n):ℚ) =
      (2*((n/2:ℕ):ℚ)+1)*(2*n+1)-((n/2:ℕ):ℚ)*(((n/2:ℕ):ℚ)+1) := by
    have e := reflect n
    rw [show (n:ℤ)/2=((n/2:ℕ):ℤ) by omega] at e
    exact_mod_cast e
  have h := neck_orbit n
  rw [neck_total,ref] at h
  obtain ⟨k,u⟩ : ∃ k,n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  rcases u with rfl|rfl
  · rw [show 2*k/2=k by omega] at h
    simp [pow_mul]
    push_cast at h
    linear_combination h/10
  rw [show (2*k+1)/2=k by omega] at h
  simp [pow_succ,pow_mul]
  push_cast at h
  linear_combination h/10

end Necklace208826

open OMA.S_oeis_a208826 Necklace208826 PowerSeries in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208826.main := by
  refine ⟨?_,?_,?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 7
    · interval_cases n <;>
        simp [closed,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp (disch := omega) [closed,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',
      Nat.add_sub_assoc,pow_add]
    ring
  · intro n _ e
    rw [closed,e.neg_one_pow]
    ring
  intro n _ e
  rw [closed,e.neg_one_pow]
  ring
