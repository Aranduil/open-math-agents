import OMAStatements.S_mo_294475_c2

namespace OMA.P_mo_294475_c2
open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem sparse {ι : Type*} [DecidableEq ι] (e : ι → ℕ)
    (hinj : Function.Injective (fun i => (e i : ZMod p))) (s : Finset ι)
    (c : ι → ZMod p)
    (h : (X - 1) ^ s.card ∣ ∑ i ∈ s, C (c i) * X ^ e i) :
    ∀ i ∈ s, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_cases hs : s = {i}
    · subst s
      simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, ← C_1,
        dvd_iff_isRoot, IsRoot.def, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h
      exact h
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
      by_contra! hn
      exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, hn⟩)
    let f := ∑ a ∈ s, C (c a) * X ^ e a
    let b := fun a => c a * ((e a : ZMod p) - e j)
    have hd : (X - 1) ^ (s.card - 1) ∣ X * derivative f - C (e j : ZMod p) * f :=
      dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h) _)
    have he : X * derivative f - C (e j : ZMod p) * f =
        ∑ a ∈ s, C (b a) * X ^ e a := by
      unfold f
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [derivative_C_mul_X_pow]
      simp only [b, map_mul, map_sub]
      cases e a with
      | zero => simp [mul_comm]
      | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [he, ← Finset.sum_erase_add _ _ hj, show b j = 0 by simp [b], map_zero, zero_mul,
      add_zero, ← Finset.card_erase_of_mem hj] at hd
    have hz := ih (s.erase j) (Finset.erase_ssubset hj) b hd i
      (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hinj.ne hji.symm))

variable {R : Type*} [CommRing R]

noncomputable def remMatrix {k : ℕ} (e : Fin k → ℕ) (f : R[X]) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ((X ^ e j) %ₘ f).coeff i.val

theorem remMap {k : ℕ} (e : Fin k → ℕ) (f : R[X]) (hf : f.Monic)
    {S : Type*} [CommRing S] (φ : R →+* S) :
    (remMatrix e f).map φ = remMatrix e (f.map φ) := by
  ext i j
  simp [remMatrix, ← coeff_map, map_modByMonic φ hf]

theorem remKer [Nontrivial R] {k : ℕ} (e : Fin k → ℕ) (f : R[X]) (hf : f.Monic)
    (hdeg : f.natDegree = k) (c : Fin k → R) :
    (remMatrix e f).mulVec c = 0 ↔ f ∣ ∑ j, C (c j) * X ^ e j := by
  rw [← modByMonic_eq_zero_iff_dvd hf]
  let g := ∑ j, C (c j) * X ^ e j
  have he (i : Fin k) : ((remMatrix e f).mulVec c) i = (g %ₘ f).coeff i.val := by
    change _ = (modByMonicHom f g).coeff i.val
    unfold g
    rw [map_sum, finsetSum_coeff]
    simp_rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul]
    simp only [Matrix.mulVec, dotProduct, remMatrix, Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro hz
    ext n
    rw [coeff_zero]
    by_cases hn : n < k
    · exact (he ⟨n, hn⟩).symm.trans (congrFun hz _)
    · apply coeff_eq_zero_of_degree_lt
      exact (degree_modByMonic_lt _ hf).trans_le (by rw [degree_eq_natDegree hf.ne_zero, hdeg]; exact_mod_cast le_of_not_gt hn)
  · intro hz
    ext i
    rw [he, show g %ₘ f = 0 from hz, coeff_zero, Pi.zero_apply]

theorem reduceAtOne {z : ℂ} (hz : IsPrimitiveRoot z p) (D : ℤ[X])
    (h : eval₂ (Int.castRingHom ℂ) z D = 0) :
    eval₂ (Int.castRingHom (ZMod p)) 1 D = 0 := by
  have hd : cyclotomic p ℤ ∣ D := by
    rw [cyclotomic_eq_minpoly hz (Fact.out : p.Prime).pos]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral (Fact.out : p.Prime).pos) h
  obtain ⟨q, rfl⟩ := hd
  rw [eval₂_mul, eval₂_one_cyclotomic_prime, ZMod.natCast_self, zero_mul]

theorem minor {k : ℕ} (e r : Fin k → ZMod p) (he : Function.Injective e)
    (hr : Function.Injective r) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (c : Fin k → ℂ) (h : ∀ i, ∑ j, c j * (z ^ (r i).val) ^ (e j).val = 0) :
    c = 0 := by
  let f : ℤ[X][X] := ∏ i, (X - C (X ^ (r i).val))
  have hf : f.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  let a := fun j => (e j).val
  let φ := eval₂RingHom (Int.castRingHom ℂ) z
  let ψ := eval₂RingHom (Int.castRingHom (ZMod p)) 1
  have hφ : f.map φ = ∏ i, (X - C (z ^ (r i).val)) := by
    simp [f, Polynomial.map_prod, φ]
  have hψ : f.map ψ = (X - 1) ^ k := by
    simp [f, Polynomial.map_prod, ψ]
  have hd : (f.map φ).natDegree = k := by
    rw [hφ, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hdiv : f.map φ ∣ ∑ j, C (c j) * X ^ a j := by
    rw [hφ]
    apply Finset.prod_dvd_of_coprime
    · have hin : Function.Injective (fun i => z ^ (r i).val) :=
        fun i j eq => hr (ZMod.val_injective p (hz.pow_inj (r i).val_lt (r j).val_lt eq))
      exact (pairwise_coprime_X_sub_C hin).set_pairwise _
    · intro i _
      rw [dvd_iff_isRoot, IsRoot.def, eval_finsetSum]
      simpa [a] using h i
  by_contra hc
  have hzero := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨c, hc, (remKer _ _ (hf.map φ) hd c).mpr hdiv⟩
  rw [← remMap a f hf φ, show (remMatrix a f).map φ = φ.mapMatrix (remMatrix a f) from rfl, ← RingHom.map_det] at hzero
  have hw : ψ (remMatrix a f).det = 0 := reduceAtOne hz _ hzero
  rw [RingHom.map_det, show ψ.mapMatrix (remMatrix a f) = remMatrix a (f.map ψ)
    from remMap a f hf ψ, hψ] at hw
  obtain ⟨v, hv, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hw
  have hdv := (remKer a _ (by simpa using (monic_X_sub_C (1 : ZMod p)).pow k)
    (by rw [natDegree_pow, show (X - 1 : (ZMod p)[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ZMod p), mul_one]) v).mp hvz
  apply hv
  funext i
  apply sparse a (by simpa [a, Function.comp_def] using he) Finset.univ v
    (by simpa using hdv) i (Finset.mem_univ i)

variable {m : ℕ} [NeZero m]

noncomputable def freq (z : ℂ) (f : ZMod m → ℂ) (r : ZMod m) :=
  ∑ x, f x * (z ^ r.val) ^ x.val

noncomputable def supp (f : ZMod m → ℂ) := Finset.univ.filter fun x => f x ≠ 0

theorem memSupp (f : ZMod m → ℂ) (x : ZMod m) : x ∈ supp f ↔ f x ≠ 0 := by
  simp [supp]

theorem freqRestrict (z : ℂ) (f : ZMod m → ℂ) (r : ZMod m) (A : Finset (ZMod m))
    (ha : supp f ⊆ A) :
    freq z f r = ∑ x ∈ A, f x * (z ^ r.val) ^ x.val := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact mul_eq_zero_of_left (by by_contra h; exact hx (ha ((memSupp f x).mpr h))) _

theorem uncertainty {z : ℂ} (hz : IsPrimitiveRoot z p) (f : ZMod p → ℂ)
    (hf : f ≠ 0) :
    p + 1 ≤ (supp f).card + (supp (freq z f)).card := by
  let A := supp f
  let D := Finset.univ.filter fun r => freq z f r = 0
  have hd : D.card + (supp (freq z f)).card = p := by
    simpa [D, supp, ZMod.card] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun r => freq z f r = 0))
  by_contra h
  obtain ⟨B, hb, hcard⟩ := Finset.exists_subset_card_eq (show A.card ≤ D.card by unfold A; omega)
  let e := A.equivFin.symm
  let r := ((Fin.castOrderIso hcard.symm).toEquiv).trans B.equivFin.symm
  have hm := minor (fun i => (e i).val) (fun i => (r i).val)
    (Subtype.val_injective.comp e.injective) (Subtype.val_injective.comp r.injective) hz
    (fun i => f (e i).val) (by
      intro i
      have hzero := (Finset.mem_filter.mp (hb (r i).property)).2
      rw [freqRestrict z f _ A (Finset.Subset.refl _), Finset.sum_subtype A (fun _ => Iff.rfl)] at hzero
      exact (e.sum_comp _).trans hzero)
  apply hf
  funext x
  by_contra hx
  let u : A := ⟨x, (memSupp f x).mpr hx⟩
  obtain ⟨i, hi⟩ := e.surjective u
  exact hx (by simpa [hi, u] using congrFun hm i)

theorem powVal {z : ℂ} (hz : z ^ m = 1) (a : ℕ) :
    z ^ (a : ZMod m).val = z ^ a := by
  rw [ZMod.val_natCast]
  conv => rhs; rw [← Nat.mod_add_div a m]
  simp [pow_add, pow_mul, hz]

theorem freqMul {z : ℂ} (hz : z ^ m = 1)
    (a b : AddMonoidAlgebra ℂ (ZMod m)) (r : ZMod m) :
    freq z (a * b).coeff r = freq z a.coeff r * freq z b.coeff r := by
  let w := z ^ r.val
  have hw : w ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  unfold freq
  have hc (y : ZMod m) : (a * b).coeff y = ∑ x, a.coeff x * b.coeff (-x+y) := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft (-x))
  intro y
  change a.coeff x * b.coeff (-x + y) * w ^ y.val =
    a.coeff x * w ^ x.val * (b.coeff (-x + y) * w ^ (-x + y).val)
  have hy : w ^ x.val * w ^ (-x + y).val = w ^ y.val := by
    rw [← pow_add, ← powVal hw, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      add_neg_cancel_left]
  rw [← hy]
  ring

variable {d : ℕ} [NeZero d]

noncomputable def place (m : ℕ) (y : ZMod d) (j : ZMod p) : ZMod m :=
  ↑(y.val + d * j.val)

theorem placeVal (hm : m = d * p) (y : ZMod d) (j : ZMod p) :
    (place m y j).val = y.val + d * j.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < d + d * j.val := Nat.add_lt_add_right y.val_lt _
    _ = d * (j.val + 1) := by ring
    _ ≤ m := by rw [hm]; exact Nat.mul_le_mul_left _ j.val_lt

theorem placeEquiv (hm : m = d * p) :
    Function.Bijective (fun a : ZMod d × ZMod p => place m a.1 a.2) := by
  constructor
  · rintro ⟨y,j⟩ ⟨u,k⟩ h
    have he := congrArg ZMod.val h
    dsimp at he
    rw [placeVal hm, placeVal hm] at he
    have hy : y = u := by
      apply ZMod.val_injective d
      have hmod := congrArg (· % d) he
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.val_lt, Nat.mod_eq_of_lt u.val_lt] using hmod
    subst u
    have hj : j = k := ZMod.val_injective p
      (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (Nat.add_left_cancel he))
    exact Prod.ext rfl hj
  · intro x
    refine ⟨(↑(x.val % d), ↑(x.val / d)), ?_⟩
    apply ZMod.val_injective m
    dsimp
    rw [placeVal hm, ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos d)),
      ZMod.val_natCast_of_lt (show x.val / d < p by
        rw [Nat.div_lt_iff_lt_mul (NeZero.pos d), mul_comm, ← hm]
        exact x.val_lt), add_comm, Nat.div_add_mod]

noncomputable def slice (m : ℕ) (f : ZMod m → ℂ) (y : ZMod d) (j : ZMod p) :=
  f (place m y j)

noncomputable def project (p : ℕ) [Fact p.Prime] (z : ℂ) (f : ZMod m → ℂ)
    (r : ZMod p) (y : ZMod d) :=
  (z ^ r.val) ^ y.val * freq (z ^ d) (slice m f y) r

theorem projectFreq (hm : m = d * p) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (f : ZMod m → ℂ) (r : ZMod p) (t : ZMod d) :
    freq (z ^ p) (project p z f r) t = freq z f (↑(r.val + p * t.val)) := by
  let E := Equiv.ofBijective _ (placeEquiv hm)
  unfold freq
  rw [← E.sum_comp (fun x => f x * (z ^ (↑(r.val + p * t.val) : ZMod m).val) ^ x.val),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  unfold project freq slice
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change _ = f (place m y j) * (z ^ (↑(r.val + p * t.val) : ZMod m).val) ^ (place m y j).val
  rw [powVal hz.pow_eq_one, placeVal hm]
  have h : (z ^ (p * t.val)) ^ (d * j.val) = 1 := by
    rw [← pow_mul, show p * t.val * (d * j.val) = m * (t.val * j.val) by rw [hm]; ring,
      pow_mul, hz.pow_eq_one, one_pow]
  rw [pow_add z r.val, mul_pow, pow_add (z ^ (p * t.val)), h, mul_one,
    pow_add (z ^ r.val), pow_mul (z ^ r.val) d, ← pow_mul z d, ← pow_mul z r.val d, mul_comm r.val d, pow_mul z p]
  ring

theorem projectCard (hm : m = d * p) (z : ℂ) (f : ZMod m → ℂ) (r : ZMod p) :
    (supp (project p z f r : ZMod d → ℂ)).card ≤ (supp f).card := by
  let π := fun x : ZMod m => (x.val : ZMod d)
  apply le_trans _ (Finset.card_image_le (s := supp f) (f := π))
  apply Finset.card_le_card
  intro y hy
  have hn := (memSupp _ _).mp hy
  unfold project freq at hn
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((mul_ne_zero_iff.mp hn).2)
  refine Finset.mem_image.mpr ⟨place m y j, (memSupp _ _).mpr (mul_ne_zero_iff.mp hj).1, ?_⟩
  dsimp [π]
  rw [placeVal hm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem sliceCard (hm : m = d * p) (f : ZMod m → ℂ) (y : ZMod d) :
    (supp (slice m f y : ZMod p → ℂ)).card ≤ (supp f).card := by
  apply Finset.card_le_card_of_injOn (place m y)
  · intro j hj
    exact (memSupp f _).mpr ((memSupp (slice m f y) j).mp hj)
  · intro j _ k _ h
    exact congrArg Prod.snd ((placeEquiv hm).1 (a₁ := (y,j)) (a₂ := (y,k)) h)

theorem common {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α)
    (h : Fintype.card α < A.card + B.card) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  have hu := Finset.card_le_univ (A ∪ B)
  have hi := Finset.card_union_add_card_inter A B
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  exact ⟨x, Finset.mem_inter.mp hx⟩

theorem primeCommon {z : ℂ} (hz : IsPrimitiveRoot z p) (f g : ZMod p → ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (h : (supp f).card + (supp g).card ≤ p + 1) :
    ∃ r, freq z f r ≠ 0 ∧ freq z g r ≠ 0 := by
  have h1 := uncertainty hz f hf
  have h2 := uncertainty hz g hg
  obtain ⟨r, hr, hr'⟩ := common (supp (freq z f)) (supp (freq z g)) (by rw [ZMod.card]; omega)
  exact ⟨r, (memSupp _ _).mp hr, (memSupp _ _).mp hr'⟩

theorem sliceExists (hm : m = d * p) (f : ZMod m → ℂ) (hf : f ≠ 0) :
    ∃ y : ZMod d, (slice m f y : ZMod p → ℂ) ≠ 0 := by
  by_contra! h
  apply hf
  funext x
  obtain ⟨⟨y,j⟩, rfl⟩ := (placeEquiv hm).2 x
  exact congrFun (h y) j

theorem overlap (n : ℕ) [inst : NeZero n] (hn : 2 ≤ n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (f g : ZMod n → ℂ) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : (supp f).card + (supp g).card ≤ n.minFac + 1) :
    ∃ r, freq z f r ≠ 0 ∧ freq z g r ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing z inst with
  | _ n ih =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨d, hd⟩ := Nat.minFac_dvd n
    have he : n = d * p := hd.trans (mul_comm _ _)
    by_cases h1 : d = 1
    · have hpn : n.Prime := by rw [he, h1, one_mul]; exact hp
      letI : Fact n.Prime := ⟨hpn⟩
      rw [hpn.minFac_eq] at h
      exact primeCommon hz f g hf hg h
    have hd2 : 2 ≤ d := by
      have : d ≠ 0 := by intro h0; rw [h0, zero_mul] at he; omega
      omega
    letI : NeZero d := ⟨by omega⟩
    have hlt : d < n := by rw [he]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < d by omega)
    have hdmin : n.minFac ≤ d.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime h1).two_le
        ((Nat.minFac_dvd d).trans ⟨p, he⟩)
    obtain ⟨u, hu⟩ := sliceExists he f hf
    obtain ⟨v, hv⟩ := sliceExists he g hg
    have hc1 := sliceCard he f u
    have hc2 := sliceCard he g v
    obtain ⟨r, hr, hr'⟩ := primeCommon (hz.pow (by omega) he) _ _ hu hv (by unfold p; omega)
    have hz0 : z ≠ 0 := hz.ne_zero (by omega)
    have hfu : (project p z f r : ZMod d → ℂ) ≠ 0 := fun h0 =>
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz0)) hr) (congrFun h0 u)
    have hgv : (project p z g r : ZMod d → ℂ) ≠ 0 := fun h0 =>
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz0)) hr') (congrFun h0 v)
    have hfcard := projectCard he z f r
    have hgcard := projectCard he z g r
    obtain ⟨t, ht, ht'⟩ := ih d hlt hd2 (hz.pow (by omega) hd) _ _ hfu hgv (by omega)
    rw [projectFreq he hz] at ht ht'
    exact ⟨_, ht, ht'⟩

theorem suppCoeff (a : AddMonoidAlgebra ℂ (ZMod m)) : supp a.coeff = a.coeff.support := by
  ext x
  rw [memSupp, Finsupp.mem_support_iff]

theorem nonzero (a : AddMonoidAlgebra ℂ (ZMod m)) (ha : a ≠ 0) :
    (a.coeff : ZMod m → ℂ) ≠ 0 :=
  fun h => ha (AddMonoidAlgebra.coeff_injective (Finsupp.ext (congrFun h)))

theorem lower (hn : 2 ≤ m) (a b : AddMonoidAlgebra ℂ (ZMod m))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) :
    m.minFac + 2 ≤ a.coeff.support.card + b.coeff.support.card := by
  by_contra h
  have hz := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  obtain ⟨r, hr, hr'⟩ := overlap m hn hz _ _ (nonzero a ha) (nonzero b hb)
    (by rw [suppCoeff, suppCoeff]; omega)
  apply mul_ne_zero hr hr'
  rw [← freqMul hz.pow_eq_one, hab]
  simp [freq]

theorem sharp (hn : 2 ≤ m) :
    ∃ a b : AddMonoidAlgebra ℂ (ZMod m), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 ∧
      a.coeff.support.card + b.coeff.support.card = m.minFac + 2 := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d, hd⟩ := Nat.minFac_dvd m
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hd; omega)
  let u := fun i : ℕ => (↑(d * i) : ZMod m)
  let a := ∑ i ∈ Finset.range p, AddMonoidAlgebra.single (u i) (1 : ℂ)
  let b := AddMonoidAlgebra.single 0 (1 : ℂ) - AddMonoidAlgebra.single (d : ZMod m) 1
  have hu (i : ℕ) (hi : i < p) : (u i).val = d * i :=
    ZMod.val_natCast_of_lt (by rw [hd, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left hi hd0)
  have hin : Set.InjOn u (Finset.range p) := by
    intro i hi j hj h
    have hv := congrArg ZMod.val h
    rw [hu i (Finset.mem_range.mp hi), hu j (Finset.mem_range.mp hj)] at hv
    exact Nat.eq_of_mul_eq_mul_left hd0 hv
  have hlast : u p = 0 := by
    unfold u
    rw [mul_comm, ← hd, ZMod.natCast_self]
  have hab : a * b = 0 := by
    unfold a b
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one, add_zero,
      show ∀ i, u i + (d : ZMod m) = u (i+1) by intro i; simp [u, mul_add]]
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hq, Finset.sum_range_succ', Finset.sum_range_succ, show q + 1 = p from hq.symm, hlast]
    simp [u]
  have ha : a.coeff.support = (Finset.range p).image u := by
    ext x
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    by_cases hx : x ∈ (Finset.range p).image u
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [hx]
      · intro j hj hji
        simp [hin.ne hj hi hji]
    · rw [Finset.sum_eq_zero]
      · simp [hx]
      · intro i hi
        have he : u i ≠ x := fun h => hx (Finset.mem_image.mpr ⟨i, hi, h⟩)
        simp [he]
  have hdm : d < m := by rw [hd]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd0
  have hdne : (d : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hdm, ZMod.val_zero] at hv
    omega
  have hb : b.coeff.support = {0, (d : ZMod m)} := by
    ext x
    by_cases h0 : x = 0
    · subst x; simp [b, Finsupp.mem_support_iff, hdne]
    by_cases h1 : x = (d : ZMod m)
    · subst x; simp [b, Finsupp.mem_support_iff, hdne]
    simp [b, Finsupp.mem_support_iff, h0, h1]
  have ha' : a.coeff.support.card = p := by rw [ha, Finset.card_image_of_injOn hin, Finset.card_range]
  have hb' : b.coeff.support.card = 2 := by rw [hb]; simp [hdne.symm]
  refine ⟨a,b, ?_, ?_, hab, by rw [ha', hb']⟩
  · intro h; rw [h] at ha'; simp at ha'; exact hp.ne_zero ha'.symm
  · intro h; rw [h] at hb'; simp at hb'

theorem chooseCoeffs {z : ℂ} (hz : IsPrimitiveRoot z p)
    (A D : Finset (ZMod p)) (h : D.card < A.card) :
    ∃ a : AddMonoidAlgebra ℂ (ZMod p), a ≠ 0 ∧ a.coeff.support ⊆ A ∧
      ∀ i ∈ D, freq z a.coeff i = 0 := by
  let L : (A → ℂ) →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun c i => ∑ j : A, c j * (z ^ i.val.val) ^ j.val.val
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simpa [Module.finrank_pi] using h))
  let f : ZMod p → ℂ := fun x => if hx : x ∈ A then c ⟨x,hx⟩ else 0
  let a := AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
  have ha (x : ZMod p) : a.coeff x = f x := rfl
  have hs : a.coeff.support ⊆ A := by
    intro x hx
    by_contra hh
    exact (Finsupp.mem_support_iff.mp hx) (by simp [ha, f, hh])
  refine ⟨a, ?_, hs, ?_⟩
  · intro he
    apply hn
    funext i
    have hi := ha i.val
    rw [he, AddMonoidAlgebra.coeff_zero] at hi
    simpa [f, i.property] using hi.symm
  · intro i hi
    rw [freqRestrict z _ _ A (by rw [suppCoeff]; exact hs),
      Finset.sum_subtype A (F := inferInstanceAs (Fintype ↥A)) (fun _ => Iff.rfl)]
    have hv := congrFun (LinearMap.mem_ker.mp hc) ⟨i,hi⟩
    simpa [L, ha, f] using hv

theorem cauchySmall (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : A.card + B.card ≤ p + 1) :
    A.card + B.card - 1 ≤ (Finset.image₂ (· + ·) A B).card := by
  have hz := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have ha' := ha.card_pos
  have hb' := hb.card_pos
  obtain ⟨D, hd, hd'⟩ := Finset.exists_subset_card_eq
    (show A.card - 1 ≤ (Finset.univ : Finset (ZMod p)).card by simp [ZMod.card]; omega)
  have hrest := Finset.card_sdiff_add_card_eq_card hd
  rw [Finset.card_univ, ZMod.card] at hrest
  obtain ⟨E, he, he'⟩ := Finset.exists_subset_card_eq
    (show B.card - 1 ≤ (Finset.univ \ D).card by omega)
  obtain ⟨a, ha0, ha1, ha2⟩ := chooseCoeffs hz A D (by omega)
  obtain ⟨b, hb0, hb1, hb2⟩ := chooseCoeffs hz B E (by omega)
  have hab : a * b ≠ 0 := by
    intro h0
    have hl := lower (Fact.out : p.Prime).two_le a b ha0 hb0 h0
    rw [(Fact.out : p.Prime).minFac_eq] at hl
    have := Finset.card_le_card ha1
    have := Finset.card_le_card hb1
    omega
  have hu := uncertainty hz _ (nonzero _ hab)
  rw [suppCoeff] at hu
  have hs : (a*b).coeff.support ⊆ Finset.image₂ (· + ·) A B := by
    intro x hx
    have hn := Finsupp.mem_support_iff.mp hx
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hn
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hy
    exact Finset.mem_image₂.mpr ⟨y, ha1 (Finsupp.mem_support_iff.mpr h1), -y+x,
      hb1 (Finsupp.mem_support_iff.mpr h2), add_neg_cancel_left _ _⟩
  have hf : supp (freq (Complex.exp (2 * Real.pi * Complex.I / p)) (a*b).coeff) ⊆
      Finset.univ \ (D ∪ E) := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn := (memSupp _ _).mp hi
    rw [freqMul hz.pow_eq_one] at hn
    intro hi'
    rcases Finset.mem_union.mp hi' with hi' | hi'
    · exact (mul_ne_zero_iff.mp hn).1 (ha2 i hi')
    · exact (mul_ne_zero_iff.mp hn).2 (hb2 i hi')
  have hc := Finset.card_le_card hf
  have hdj : Disjoint D E := Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp (he hj)).2 hi
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdj,
    Finset.card_univ, ZMod.card] at hc
  have hss := Finset.card_le_card hs
  omega

theorem cauchy (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (Finset.image₂ (· + ·) A B).card := by
  by_cases h : A.card + B.card ≤ p + 1
  · exact (min_le_right _ _).trans (cauchySmall A B ha hb h)
  apply (min_le_left _ _).trans
  conv => lhs; rw [← ZMod.card p, ← Finset.card_univ]
  apply Finset.card_le_card
  intro x _
  let e := Equiv.subLeft x
  obtain ⟨i, hi, hj⟩ := common A (B.image e)
    (by rw [Finset.card_image_of_injective _ e.injective, ZMod.card]; omega)
  obtain ⟨j, hjb, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image₂.mpr ⟨_,hi,j,hjb,sub_add_cancel x j⟩

end OMA.P_mo_294475_c2

open OMA.P_mo_294475_c2

theorem OMA.solution : type_of% @OMA.S_mo_294475_c2.main := by
  constructor
  · intro m hm
    letI : NeZero m := ⟨by omega⟩
    exact ⟨lower hm, sharp hm⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    exact cauchy
