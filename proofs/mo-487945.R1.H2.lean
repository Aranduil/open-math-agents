import OMAReductions.R_mo_487945_R1

noncomputable section
open Filter Polynomial OMA.S_mo_487945
namespace DigitTransfer

-- In characteristic zero the residue field lifts across any nilpotent kernel.
theorem coeffSection {A K : Type} [CommRing A] [Field K] [CharZero K]
    (g : A →+* K) (hg : Function.Surjective g) (hn : IsNilpotent (RingHom.ker g)) :
    ∃ s : K →+* A, ∀ x, g (s x) = x := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis ℚ K
  have := hv.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ K := .of_algebraicIndependent_of_isSeparable hv.1
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective (.id ℤ K) g.toIntAlgHom hg hn).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply (.id ℤ K) g.toIntAlgHom hg hn⟩

abbrev L : Filter ℕ := hyperfilter ℕ

-- Dependent ultraproduct, presented as a quotient of the direct product.
def vanish (A : ℕ → Type) [∀ i, CommRing (A i)] : Ideal (∀ i, A i) where
  carrier := {x | ∀ᶠ i in L, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' hx hy := (Eventually.and hx hy).mono fun i h => by simp [h.1, h.2]
  smul_mem' x y hy := Eventually.mono hy fun i h => by simp [h]

abbrev UP (A : ℕ → Type) [∀ i, CommRing (A i)] := (∀ i, A i) ⧸ vanish A

abbrev proj {A : ℕ → Type} [∀ i, CommRing (A i)] := Ideal.Quotient.mk (vanish A)

lemma proj_zero {A : ℕ → Type} [∀ i, CommRing (A i)] (x : ∀ i, A i) :
    proj x = 0 ↔ ∀ᶠ i in L, x i = 0 := Ideal.Quotient.eq_zero_iff_mem

lemma proj_eq {A : ℕ → Type} [∀ i, CommRing (A i)] (x y : ∀ i, A i) :
    proj x = proj y ↔ ∀ᶠ i in L, x i = y i :=
  Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))

lemma isFieldUP (K : ℕ → Type) [∀ i, Field (K i)] : IsField (UP K) := by
  refine ⟨⟨proj (A := K) 1, 0, fun h => ?_⟩, mul_comm, fun {a} ha => ?_⟩
  · obtain ⟨i,hi⟩ := ((proj_zero _).mp h).exists
    exact one_ne_zero (α := K i) hi
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨proj (fun i => (x i)⁻¹), ?_⟩
    rw [← map_mul, ← map_one (proj (A := K)), proj_eq]
    exact (Ultrafilter.eventually_not.mpr (mt (proj_zero x).mpr ha)).mono
      fun i => mul_inv_cancel₀

lemma charUP (p : ℕ → ℕ) (hp : ∀ i, i < p i) : CharZero (UP fun i => ZMod (p i)) := by
  refine charZero_of_inj_zero fun n h => by_contra fun hn => ?_
  rw [← map_natCast (proj (A := fun i => ZMod (p i))), proj_zero] at h
  obtain ⟨i,hi,hi'⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))).exists
  exact hn (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hi) (hi'.trans_lt (hp i)))

-- Only these properties of a truncated DVR are needed for digit counting.
structure Disk (A K : Type) [CommRing A] [Field K] (m : ℕ) where
  t : A
  res : A →+* K
  onto : Function.Surjective res
  ker : ∀ a, res a = 0 ↔ t ∣ a
  nil : t ^ m = 0
  reg : ∀ j, j < m → ∀ a, t ^ j * a = 0 → res a = 0

section Balls
variable {A K : Type} [CommRing A] [Field K] {m h : ℕ}
  (D : Disk A K m) (P : (Fin h → A) → Prop) (c : Fin h → A) (d : ℕ)

abbrev Ball := {x : Fin h → A // P x ∧ ∀ j, D.t ^ d ∣ x j - c j}

def nextC (y : Fin h → A) (j : Fin h) := c j + D.t ^ d * y j

def digit (x : Ball D P c d) (j : Fin h) : K := D.res (x.2.2 j).choose

lemma digit_iff (hd : d < m) (x : Ball D P c d) (y : Fin h → A) :
    digit D P c d x = (fun j => D.res (y j)) ↔
      ∀ j, D.t ^ (d+1) ∣ x.val j - nextC D c d y j := by
  refine funext_iff.trans (forall_congr' fun j => ?_)
  let a := (x.2.2 j).choose
  have ha : x.val j - c j = D.t ^ d * a := (x.2.2 j).choose_spec
  change D.res a = D.res (y j) ↔ _ ∣ _ - (c j + D.t ^ d * y j)
  rw [← sub_eq_zero, ← map_sub, sub_add_eq_sub_sub, ha, ← mul_sub, pow_succ]
  refine ⟨fun h0 => mul_dvd_mul_left _ ((D.ker _).mp h0), fun ⟨b,hb⟩ => ?_⟩
  have hr := D.reg d hd (a - y j - D.t * b) (by rw [mul_sub, ← mul_assoc, hb, sub_self])
  simpa [(D.ker D.t).mpr dvd_rfl] using hr

def fiberBall (hd : d < m) (y : Fin h → A) :
    {x : Ball D P c d // digit D P c d x = (fun j => D.res (y j))} ≃
    Ball D P (nextC D c d y) (d+1) where
  toFun x := ⟨x.1.1, x.1.2.1, (digit_iff D P c d hd _ y).1 x.2⟩
  invFun x := ⟨⟨x.1, x.2.1, fun j => by
    have h2 : D.t ^ d ∣ nextC D c d y j - c j := by simp [nextC]
    simpa using dvd_add ((pow_dvd_pow D.t d.le_succ).trans (x.2.2 j)) h2⟩,
    (digit_iff D P c d hd _ y).2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lastBall : Ball D P c m ≃ {_u : Unit // P c} :=
  have H (x : Ball D P c m) : x.val = c := funext fun j => by
    simpa only [D.nil, zero_dvd_iff, sub_eq_zero] using x.2.2 j
  { toFun := fun x => ⟨(), H x ▸ x.2.1⟩
    invFun := fun u => ⟨c,u.2,by simp⟩
    left_inv := fun x => Subtype.ext (H x).symm
    right_inv := fun _ => rfl }

end Balls

def ev {h : ℕ} {A : Type} [CommRing A] (t : A) (x : Fin h → A)
    (f : MvPolynomial (Fin (h+1)) ℤ) : A :=
  f.eval₂ (Int.castRingHom _) (Fin.lastCases t x)

lemma ev_map {h : ℕ} {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (t : A) (x : Fin h → A) (f : MvPolynomial (Fin (h+1)) ℤ) :
    g (ev t x f) = ev (g t) (fun j => g (x j)) f := by
  unfold ev
  rw [MvPolynomial.hom_eval₂, RingHom.eq_intCast' (g.comp (Int.castRingHom A))]
  congr 1
  exact funext (Fin.lastCases (by simp) (by simp))

def Good {h r : ℕ} (f : Fin r → MvPolynomial (Fin (h+1)) ℤ)
    {A : Type} [CommRing A] (t : A) (x : Fin h → A) := ∀ j, ev t x (f j) = 0

-- A failure of uniformity would give a single sequence of bad digits.
lemma allDigits {T : ℕ → Type} [∀ i, Nonempty (T i)] {P : ∀ i, T i → Prop}
    (H : ∀ b : ∀ i, T i, ∀ᶠ i in L, P i (b i)) : ∀ᶠ i in L, ∀ a, P i a := by
  classical
  choose! b hb using fun i (hi : ¬ ∀ a, P i a) => not_forall.mp hi
  exact (H b).mono fun i hi => by_contra fun hn => hb i hn hi

section Family
variable {A B K : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [∀ i, Field (K i)]
  {h r m : ℕ} (D : ∀ i, Disk (A i) (K i) m)

def red : UP A →+* UP K :=
  Ideal.quotientMap (vanish K) (RingHom.pi fun i => (D i).res.comp (Pi.evalRingHom A i))
    fun _ hx => Eventually.mono hx fun i h => (congrArg (D i).res h).trans (map_zero _)

lemma red_surj : Function.Surjective (red D) :=
  Ideal.quotientMap_surjective (Function.Surjective.piMap fun i => (D i).onto)

abbrev param := proj fun i => (D i).t

lemma param_pow : param D ^ m = 0 :=
  (map_pow _ _ _).symm.trans ((proj_zero _).mpr (.of_forall fun i => (D i).nil))

lemma red_param : red D (param D) = 0 :=
  (proj_zero _).mpr (.of_forall fun i => ((D i).ker _).mpr dvd_rfl)

lemma reg_proj (d : ℕ) (hd : d < m) (a : UP A) (h : param D ^ d * a = 0) : red D a = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow, ← map_mul, proj_zero] at h
  exact (proj_zero _).mpr (h.mono fun i => (D i).reg _ hd _)

lemma red_nil : IsNilpotent (RingHom.ker (red D)) := by
  have H : RingHom.ker (red D) ≤ Ideal.span {param D} := fun a ha => by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hx : ∀ᶠ i in L, (D i).res (x i) = 0 := (proj_zero _).mp ha
    choose! y hy using fun i => ((D i).ker (x i)).mp
    refine Ideal.mem_span_singleton.mpr ⟨proj y, ?_⟩
    rw [← map_mul, proj_eq]
    exact hx.mono hy
  exact ⟨m, le_bot_iff.mp ((Ideal.pow_right_mono H m).trans
    (by simp [Ideal.span_singleton_pow, param_pow]))⟩

-- Evaluation at the ultraproduct parameter has kernel generated by X ^ m.
theorem testPoly (s : UP K →+* UP A) (hs : ∀ x, red D (s x) = x) (P : Polynomial (UP K)) :
    eval₂RingHom s (param D) P = 0 ↔ X ^ m ∣ P := by
  refine ⟨fun he => X_pow_dvd_iff.mpr fun d => ?_, fun ⟨q,hq⟩ => by simp [hq, param_pow]⟩
  induction d using Nat.strong_induction_on with | _ d ih =>
  intro hd
  obtain ⟨q,rfl⟩ : X ^ d ∣ P := X_pow_dvd_iff.mpr fun e h => ih e h (h.trans hd)
  have hz := reg_proj D d hd (eval₂RingHom s (param D) q) (by simpa using he)
  rw [coe_eval₂RingHom, hom_eval₂, red_param, eval₂_at_zero] at hz
  simpa [coeff_X_pow_mul'] using (hs _).symm.trans hz

variable (s : UP K →+* UP A) (c : ∀ i, Fin h → A i) (p : Fin h → Polynomial (UP K))

def Matches := ∀ j, proj (fun i => c i j) = eval₂RingHom s (param D) (p j)

lemma testCenter (hs : ∀ x, red D (s x) = x) (hc : Matches D s c p)
    (f : Fin r → MvPolynomial (Fin (h+1)) ℤ) :
    (∀ᶠ i in L, Good f (D i).t (c i)) ↔ ∀ j, X ^ m ∣ ev X p (f j) := by
  refine eventually_all.trans (forall_congr' fun j => ?_)
  have he : ev (fun i => (D i).t) (fun k i => c i k) (f j) = fun i => ev (D i).t (c i) (f j) :=
    funext fun i => ev_map (Pi.evalRingHom A i) _ _ _
  rw [← testPoly D s hs, ev_map (eval₂RingHom s (param D)) X p, ← funext hc, coe_eval₂RingHom, eval₂_X,
    ← ev_map (proj (A := A)), proj_zero, he]

-- Lift just one sequence of common digits at a time. The section need
-- not come from a sequence of ring homomorphisms on the finite rings.
lemma extendCenter (hs : ∀ x, red D (s x) = x) (hc : Matches D s c p)
    (d : ℕ) (b : ∀ i, Fin h → K i) :
    ∃ y : ∀ i, Fin h → A i, (∀ᶠ i in L, ∀ j, (D i).res (y i j) = b i j) ∧
      Matches D s (fun i => nextC (D i) (c i) d (y i))
        (fun j => p j + X ^ d * C (proj (fun i => b i j))) := by
  choose z hz using fun j => Ideal.Quotient.mk_surjective (s (proj (fun i => b i j)))
  refine ⟨fun i j => z j i, eventually_all.mpr fun j =>
    (proj_eq _ _).mp ((congrArg (red D) (hz j)).trans (hs _)), fun j => ?_⟩
  change proj ((fun i => c i j) + (fun i => (D i).t) ^ d * z j) = _
  simp [hc j, hz j, mul_comm]

variable (E : ∀ i, Disk (B i) (K i) m) (u : UP K →+* UP B)
  (f : Fin r → MvPolynomial (Fin (h+1)) ℤ)

-- Work backwards from singleton balls, assembling equivalences of the
-- next digit fibers. This step transfers counts, not just solvability.
lemma matchBalls (hs : ∀ x, red D (s x) = x) (hu : ∀ x, red E (u x) = x)
    (d : ℕ) (hd : d ≤ m) (p : Fin h → Polynomial (UP K))
    (c : ∀ i, Fin h → A i) (e : ∀ i, Fin h → B i)
    (hc : Matches D s c p) (he : Matches E u e p) :
    ∀ᶠ i in L, Nonempty (Ball (D i) (Good f (D i).t) (c i) d ≃
      Ball (E i) (Good f (E i).t) (e i) d) := by
  classical
  induction hd using Nat.decreasingInduction generalizing p c e with
  | self =>
    have H := (testCenter D s c p hs hc f).trans (testCenter E u e p hu he f).symm
    filter_upwards [Ultrafilter.eventually_imp.2 H.1, Ultrafilter.eventually_imp.2 H.2] with i a b
    exact ⟨(lastBall _ _ _).trans ((Equiv.subtypeEquivRight fun _ => ⟨a, b⟩).trans
      (lastBall _ _ _).symm)⟩
  | of_succ d hd ih =>
    let F := fun i => digit (D i) (Good f (D i).t) (c i) d
    let G := fun i => digit (E i) (Good f (E i).t) (e i) d
    suffices H : ∀ᶠ i in L, ∀ b : Fin h → K i,
        Nonempty ({x // F i x = b} ≃ {x // G i x = b}) from
      H.mono fun i hi => ⟨Equiv.ofFiberEquiv fun b => (hi b).some⟩
    refine allDigits fun b => ?_
    obtain ⟨y,hy,hy'⟩ := extendCenter D s c p hs hc d b
    obtain ⟨z,hz,hz'⟩ := extendCenter E u e p hu he d b
    filter_upwards [hy,hz,ih _ _ _ hy' hz'] with i h1 h2 H
    exact ⟨(funext h1 ▸ fiberBall (D i) _ (c i) d hd (y i)).trans
      (H.some.trans (funext h2 ▸ fiberBall (E i) _ (e i) d hd (z i)).symm)⟩

lemma sameCard (hc : CharZero (UP K)) :
    ∀ᶠ i in L, Nat.card {x // Good f (D i).t x} = Nat.card {x // Good f (E i).t x} := by
  let := (isFieldUP K).toField
  obtain ⟨s,hs⟩ := coeffSection (red D) (red_surj D) (red_nil D)
  obtain ⟨u,hu⟩ := coeffSection (red E) (red_surj E) (red_nil E)
  filter_upwards [matchBalls D s E u f hs hu 0 m.zero_le 0 0 0
    (fun _ => (map_zero _).trans (map_zero _).symm)
    (fun _ => (map_zero _).trans (map_zero _).symm)] with i hi
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun x => by simp).symm.trans
    (hi.some.trans (Equiv.subtypeEquivRight fun x => by simp)))

end Family

open IsLocalRing

def dvrDisk {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {m p : ℕ} [hp : Fact p.Prime] (hm : 0 < m) (π : R) (hπ : Irreducible π)
    (hR : Nat.card (ResidueField R) = p) : Disk (UniformizerQuotient π m) (ZMod p) m := by
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hR.trans_ne hp.out.ne_zero)
  let := Fintype.ofFinite (ResidueField R)
  let e := (ZMod.ringEquivOfPrime (ResidueField R) hp.out
    (Nat.card_eq_fintype_card.symm.trans hR)).symm
  let g := e.toRingHom.comp (residue R)
  have hg x : g x = 0 ↔ π ∣ x := e.map_eq_zero_iff.trans <| by
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  let q := Ideal.Quotient.mk (Ideal.span {π ^ m})
  let r : UniformizerQuotient π m →+* ZMod p := Ideal.Quotient.lift _ g fun x hx =>
    (hg x).mpr ((dvd_pow_self π hm.ne').trans (Ideal.mem_span_singleton.mp hx))
  have hr x : r (q x) = 0 ↔ π ∣ x := hg x
  have h0 x : q x = 0 ↔ π ^ m ∣ x := Ideal.Quotient.eq_zero_iff_dvd _ _
  refine ⟨q π, r, Ideal.Quotient.lift_surjective_of_surjective _ _
    (e.surjective.comp residue_surjective), fun a => ?_,
    (map_pow q π m).symm.trans ((h0 _).mpr dvd_rfl), fun j hj a ha => ?_⟩
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun hx => map_dvd q ((hr x).mp hx), fun ⟨b,hb⟩ => by
      rw [hb, map_mul, (hr π).mpr dvd_rfl, zero_mul]⟩
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change q π ^ j * q x = 0 at ha
    rw [← map_pow, ← map_mul, h0] at ha
    exact (hr x).mpr ((mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).mp
      (pow_succ π j ▸ (pow_dvd_pow π hj).trans ha))

end DigitTransfer

open DigitTransfer

theorem OMA.solution : OMA.R_mo_487945_R1.H2 := by
  intro h r f m hm
  by_contra H
  push Not at H
  choose p hp hlt R S cr dr vr cs ds vs π ρ hπ hρ hR hS hne using H
  have : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  obtain ⟨i,hi⟩ := (sameCard (fun i => dvrDisk hm (π i) (hπ i) (hR i))
    (fun i => dvrDisk hm (ρ i) (hρ i) (hS i)) f (charUP p hlt)).exists
  exact hne i hi

end
