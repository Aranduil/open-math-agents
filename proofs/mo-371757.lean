import OMAStatements.S_mo_371757

open Polynomial OMA.S_mo_371757

namespace OMA_Helpers
noncomputable section

variable {R : Type*} [CommRing R]

lemma scaleCoeff (a : R) (p : R[X]) (n : ℕ) :
    (aeval (C a * X : R[X]) p).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial i b =>
    rw [← C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq, mul_pow, ← C_pow,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split <;> simp_all

lemma scaling [IsDomain R] (a : R) (ha : a ≠ 0) (J : Ideal R) :
    CartierScaling a J := by
  let I := Ideal.span {a} * J
  have hm (r : R) (n : ℕ) : r ∈ I ^ n ↔ ∃ z ∈ J ^ n, z * a ^ n = r := by
    rw [show I = J * Ideal.span {a} from mul_comm _ _, mul_pow, Ideal.span_singleton_pow,
      Ideal.mem_mul_span_singleton]
  let f : reesAlgebra J →ₐ[R] reesAlgebra I :=
    ((aeval (C a * X : R[X])).comp (reesAlgebra J).val).codRestrict _ (by
      intro p n
      change (aeval (C a * X : R[X]) p.val).coeff n ∈ I ^ n
      rw [scaleCoeff, hm]
      exact ⟨_, p.property n, rfl⟩)
  have hf (p : reesAlgebra J) (n : ℕ) :
      (f p).val.coeff n = p.val.coeff n * a ^ n := scaleCoeff _ _ _
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro p q h
    apply Subtype.ext
    ext n
    exact mul_right_cancel₀ (pow_ne_zero n ha) ((hf p n).symm.trans (h ▸ hf q n))
  · intro q
    choose z hz he using fun n => (hm _ n).mp (q.property n)
    let p : R[X] := ∑ i ∈ q.val.support, monomial i (z i)
    have hp (n : ℕ) : p.coeff n = z n := by
      simp only [p, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split
      · rfl
      · next h =>
          exact (mul_eq_zero.mp ((he n).trans (notMem_support_iff.mp h))).resolve_right (pow_ne_zero n ha) |>.symm
    refine ⟨⟨p, fun n => (hp n).symm ▸ hz n⟩, ?_⟩
    apply Subtype.ext
    ext n
    rw [hf]
    exact (congrArg (· * a ^ n) (hp n)).trans (he n)

variable {k : Type*} [Field k]

lemma desc (k : Type*) [Field k] :
    center k = Ideal.span {x k * y k, y k ^ 2} := by
  unfold center line origin
  rw [Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, mul_comm (y k), ← pow_two, Ideal.span_insert]

lemma rad (k : Type*) [Field k] : (center k).radical = line k := by
  have hp : (line k).IsPrime :=
    (Ideal.span_singleton_prime (by simp [y])).mpr (prime_C_iff.mpr prime_X)
  apply le_antisymm
  · exact (Ideal.radical_mono (Ideal.mul_le_left : center k ≤ line k)).trans hp.isRadical.radical.le
  · apply Ideal.span_le.mpr
    rintro r (rfl : r = y k)
    exact ⟨2, by rw [desc]; exact Ideal.subset_span (by simp)⟩

variable (f : Plane k →+* k[X]) (hx : X ∣ f (x k)) (hy : f (y k) = X)

include hx hy in
lemma divpow (p : reesAlgebra (center k)) (n : ℕ) :
    X ^ (2*n) ∣ f (p.val.coeff n) := by
  have h : Ideal.map f (center k) ≤ Ideal.span {X ^ 2} := by
    rw [Ideal.map_le_iff_le_comap, desc, Ideal.span_le]
    intro r hr
    change f r ∈ Ideal.span {X ^ 2}
    rw [Ideal.mem_span_singleton]
    rcases hr with (rfl | hr)
    · rw [map_mul, hy, pow_two]
      exact mul_dvd_mul hx dvd_rfl
    · obtain rfl : r = y k ^ 2 := hr
      rw [map_pow, hy]
  rw [pow_mul, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono h
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f (p.property n)

lemma leading {a b : ℕ} {u v : k[X]} (hu : X ^ a ∣ u) (hv : X ^ b ∣ v) :
    (u*v).coeff (a+b) = u.coeff a * v.coeff b := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hv
  rw [mul_mul_mul_comm, ← pow_add]
  simp [mul_comm (X ^ _), coeff_mul_X_pow']

abbrev A (k : Type*) [Field k] := reesAlgebra (center k)

def out (p : A k) : k[X] :=
  ∑ i ∈ p.val.support, monomial i ((f (p.val.coeff i)).coeff (2*i))

lemma oc (p : A k) (n : ℕ) :
    (out f p).coeff n = (f (p.val.coeff n)).coeff (2*n) := by
  simp only [out, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · next h => simp [notMem_support_iff.mp h]

def phi (hx : X ∣ f (x k)) (hy : f (y k) = X) : A k →+* k[X] where
  toFun := out f
  map_zero' := by ext n; simp [oc]
  map_one' := by
    ext n
    cases n <;> simp [oc, coeff_one]
  map_add' p q := by ext n; simp [oc]
  map_mul' p q := by
    ext n
    rw [oc, coeff_mul]
    change (f ((p.val * q.val).coeff n)).coeff _ = _
    rw [coeff_mul, map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e : i+j = n := by simpa using hij
    subst n
    rw [map_mul, mul_add, oc, oc]
    exact leading (divpow f hx hy p i) (divpow f hx hy q j)

def pt (hx : X ∣ f (x k)) (hy : f (y k) = X) := RingHom.ker (phi f hx hy)

lemma mempt (p : A k) :
    p ∈ pt f hx hy ↔ ∀ n, (f (p.val.coeff n)).coeff (2*n) = 0 := by
  change out f p = 0 ↔ _
  rw [Polynomial.ext_iff]
  simp [oc]

lemma point : IsBlowupPoint (pt f hx hy) := by
  refine ⟨Ideal.comap_isPrime (phi f hx hy) ⊥, ?_, ?_⟩
  · intro p hp i
    rw [mempt] at hp ⊢
    intro n
    by_cases h : i = n
    · simpa [component, h] using hp n
    · simp [component, coeff_monomial, h]
  · have h : y k ^ 2 ∈ center k ^ 1 := by
      rw [pow_one, desc]; exact Ideal.subset_span (by simp)
    refine ⟨⟨monomial 1 _, reesAlgebra.monomial_mem.mpr h⟩, 1, by decide, fun hm => ?_⟩
    have := (mempt f hx hy _).mp hm 1
    simp [component, hy] at this

lemma fiber (hc : ∀ r : k[X], f (C r) = r) :
    (pt f hx hy).comap (algebraMap (Plane k) (A k)) = origin k := by
  have he (r : Plane k) :
      algebraMap (Plane k) (A k) r ∈ pt f hx hy ↔ X ∣ f r := by
    rw [mempt, X_dvd_iff]
    change (∀ n, (f ((C r).coeff n)).coeff (2*n) = 0) ↔ _
    exact ⟨fun h => by simpa using h 0, fun h n => by cases n <;> simp [h, coeff_C]⟩
  have hsub (r : Plane k) : r - C (r.coeff 0) ∈ origin k :=
    Ideal.mem_of_dvd _ (X_dvd_sub_C (p := r)) (Ideal.subset_span (by simp [x]))
  apply le_antisymm
  · intro r hr
    have h := (he r).mp hr
    have hd := map_dvd f (X_dvd_sub_C (p := r))
    rw [map_sub, hc] at hd
    have hv := dvd_sub h (dvd_trans hx hd)
    rw [sub_sub_cancel] at hv
    have hm : C (r.coeff 0) ∈ origin k :=
      Ideal.mem_of_dvd _ (map_dvd C hv) (Ideal.subset_span (by simp [y]))
    simpa using (origin k).add_mem (hsub r) hm
  · apply Ideal.span_le.mpr
    intro r hr
    apply (he r).mpr
    rcases hr with (rfl | hr)
    · exact hx
    · obtain rfl : r = y k := hr
      rw [hy]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_371757.main := by
  refine ⟨fun _ _ _ a ha J => scaling a ha J, ?_⟩
  intro k _
  refine ⟨desc k, rad k, scaling _ (by simp [y]) _, ?_⟩
  let g : Plane k →+* k[X] := evalRingHom 0
  let h : Plane k →+* k[X] := evalRingHom X
  have gx : g (x k) = 0 := by simp [g, x]
  have gy : g (y k) = X := by simp [g, y]
  have hx : h (x k) = X := by simp [h, x]
  have hy : h (y k) = X := by simp [h, y]
  have dg : X ∣ g (x k) := by simp [gx]
  have dh : X ∣ h (x k) := by simp [hx]
  refine ⟨pt g dg gy, pt h dh hy, point _ _ _, point _ _ _, ?_,
    fiber _ _ _ (by simp [g]), fiber _ _ _ (by simp [h])⟩
  have hm : x k * y k ∈ center k ^ 1 := by
    rw [pow_one, desc]; exact Ideal.subset_span (by simp)
  let p : A k := ⟨monomial 1 _, reesAlgebra.monomial_mem.mpr hm⟩
  have hp : p ∈ pt g dg gy := by
    rw [mempt]
    intro n
    simp [p, coeff_monomial, gx, apply_ite g]
  intro eq
  rw [eq, mempt] at hp
  have := hp 1
  simp [p, hx, hy, ← pow_two] at this
