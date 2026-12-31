import OMAReductions.R_song_golomb_cyclic_hadamard_periods_R1

-- Credit: Justin Dehorty with Codex. Number Rosette orbit analysis.
-- Source: https://doi.org/10.1109/18.335939. Lean statement by @cenyejinxi.
/-!
The multiplier input is the classical Hall–Menon criterion, proved below in
the full-order case by lifting an annihilation relation in the integral group
ring. See Hall (1956), Menon (1960), and Leung, Ma and Schmidt (2014).
For previous orbit methods compare
Zhang and Huang (arXiv:2612.03150), Zhang et al. (arXiv:2612.19184) and
Kumar/GSI (GSI-R-0019). Number Rosette component periods give the sparse
row values. The additional step uses all shifted correlations to force a
square in a short integer interval. This proof is independent of the
Song–Golomb conjecture and does not need the general multiplier conjecture.
-/
open OMA.S_song_golomb_cyclic_hadamard_periods

/-!
An elementary lifting argument in the integral cyclic group ring.
This is the prime-power step of the classical multiplier method.
-/
namespace Orbit
open Finset AddMonoidAlgebra
abbrev GR (v : ℕ) := AddMonoidAlgebra ℤ (ZMod v)
variable {v : ℕ} [NeZero v]

noncomputable def dil (t : ZMod v) : GR v →+* GR v :=
  mapDomainRingHom ℤ (AddMonoidHom.mulLeft t)

omit [NeZero v] in
@[simp] theorem dil_single (t i : ZMod v) (r : ℤ) :
    dil t (single i r) = single (t*i) r := by
  change mapDomain (AddMonoidHom.mulLeft t) (single i r) = _
  rw [mapDomain_single]
  rfl

omit [NeZero v] in
theorem dil_mul (s t : ZMod v) (x : GR v) : dil (s*t) x = dil s (dil t x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i z => simp [mul_assoc]

omit [NeZero v] in
theorem dil_one (x : GR v) : dil (1 : ZMod v) x = x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i z => simp

omit [NeZero v] in
theorem coeff_nat (n : ℕ) (x : GR v) (i : ZMod v) :
    ((n : GR v)*x).coeff i = (n : ℤ)*x.coeff i := by
  rw [← nsmul_eq_mul]
  change (coeffAddEquiv (n • x)) i = _
  rw [map_nsmul]
  simp

theorem coeff_div (n : ℕ) (x : GR v) :
    (n : GR v) ∣ x ↔ ∀ i, (n : ℤ) ∣ x.coeff i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y.coeff i, coeff_nat n y i⟩
  · intro h
    choose f hf using h
    let y : GR v := .ofCoeff (Finsupp.equivFunOnFinite.symm f)
    refine ⟨y, ?_⟩
    ext i
    rw [coeff_nat, hf i]
    simp [y]

noncomputable def red (p : ℕ) : GR v →+* AddMonoidAlgebra (ZMod p) (ZMod v) :=
  mapRingHom (ZMod v) (Int.castRingHom (ZMod p))

theorem red_zero (p : ℕ) (x : GR v) : red p x = 0 ↔ (p : GR v) ∣ x := by
  rw [coeff_div]
  have h (i : ZMod v) : (red p x).coeff i = (x.coeff i : ZMod p) := by
    rfl
  constructor
  · intro he i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h, he]
    rfl
  · intro he
    ext i
    rw [h, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (he i)]
    rfl

omit [NeZero v] in
theorem frob (p : ℕ) [Fact p.Prime] (x : GR v) :
    red p (dil (p : ZMod v) x) = (red p x)^p := by
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod v)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod v))).injective p
  have red_s (i : ZMod v) (a : ℤ) : red p (single i a) = single i (a : ZMod p) := by
    unfold red
    rw [mapRingHom_single]
    rfl
  induction x using induction_linear with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_pow_char]
  | single i z =>
    rw [dil_single,red_s,red_s,single_pow,ZMod.pow_card,nsmul_eq_mul]

omit [NeZero v] in
theorem frob_iter (p : ℕ) [Fact p.Prime] (x : GR v) (d : ℕ) :
    red p (dil ((p : ZMod v)^d) x) = (red p x)^(p^d) := by
  induction d with
  | zero => simp [dil_one]
  | succ d ih => rw [pow_succ',dil_mul,frob,ih,pow_succ p, pow_mul]

omit [NeZero v] in
theorem cancel_nat {p : ℕ} (hp : p ≠ 0) {x y : GR v}
    (h : (p : GR v)*x = (p : GR v)*y) : x = y := by
  ext i
  have e := congrArg (fun t : GR v => t.coeff i) h
  simp only [coeff_nat] at e
  exact mul_left_cancel₀ (by exact_mod_cast hp : (p : ℤ) ≠ 0) e

end Orbit

namespace Orbit
variable {v : ℕ} [NeZero v]
/-- Split x into a high power congruent to x mod p, and a multiple of p.
The high power annihilates y after dilation, and the other part descends one level. -/
theorem lift_step (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hd : 0 < d) (ord : (p : ZMod v)^d = 1)
    (e : ℕ) (x y : GR v) (h : (p : GR v)^e ∣ x*y) :
    (p : GR v)^e ∣ dil (p : ZMod v) x * y := by
  have hp := (Fact.out : p.Prime)
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    let L := p^(d*(e+1))
    have hL : e+1 ≤ L := by
      have h1 : e+1 ≤ d*(e+1) := Nat.le_mul_of_pos_left _ hd
      exact h1.trans (Nat.lt_pow_self hp.one_lt).le
    have hy : (p : GR v)^(e+1) ∣ x^L*y :=
      h.trans (mul_dvd_mul_right (dvd_pow_self x (by omega : L ≠ 0)) y)
    have step : (p : GR v) ∣ x - x^L := by
      rw [← red_zero, map_sub, map_pow, sub_eq_zero]
      have r := frob_iter p x (d*(e+1))
      rw [pow_mul (p : ZMod v),ord,one_pow,dil_one] at r
      exact r
    obtain ⟨u, hu⟩ := step
    have recH : (p : GR v)^e ∣ u*y := by
      have t := dvd_sub h hy
      rw [← sub_mul, hu,mul_assoc,pow_succ'] at t
      obtain ⟨z,hz⟩ := t
      rw [mul_assoc] at hz
      exact ⟨z,cancel_nat hp.ne_zero hz⟩
    have big : (p : GR v)^(e+1) ∣ (dil (p : ZMod v) x)^L*y := by
      have hf : (p : GR v) ∣ dil (p : ZMod v) x - x^p := by
        rw [← red_zero,map_sub,map_pow,frob,sub_self]
      obtain ⟨z,hz⟩ := hf
      have a : x ∣ dil (p : ZMod v) x - (p : GR v) * z := by
        rw [← hz,sub_sub_cancel]
        exact dvd_pow_self x hp.ne_zero
      have b := mul_dvd_mul_right (a.trans (sub_dvd_pow_sub_pow _ _ L)) y
      have c : (p : GR v)^(e+1) ∣ ((p : GR v)*z)^L*y := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : GR v) hL) (z^L)) y
      rw [sub_mul] at b
      simpa only [sub_add_cancel] using dvd_add (h.trans b) c
    have r := ih u recH
    have hx : x = x^L + (p : GR v)*u := by rw [← hu,add_sub_cancel]
    conv_rhs => lhs; rw [hx]
    rw [map_add,map_pow,map_mul,map_natCast,add_mul,mul_assoc]
    exact dvd_add big (by rw [pow_succ']; exact mul_dvd_mul_left _ r)

end Orbit

namespace Orbit
variable {v : ℕ} [NeZero v]

theorem lift_powers (p : ℕ) [Fact p.Prime] (hc : p.Coprime v) (e f : ℕ)
    (x y : GR v) (h : (p : GR v)^e ∣ x*y) :
    (p : GR v)^e ∣ dil ((p : ZMod v)^f) x * y := by
  have ord : (p : ZMod v)^v.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using congrArg (fun u : (ZMod v)ˣ => u.val) (ZMod.pow_totient (ZMod.unitOfCoprime p hc))
  induction f with
  | zero => simpa [dil_one]
  | succ f ih =>
    rw [pow_succ', dil_mul]
    exact lift_step p (Nat.totient_pos.mpr (NeZero.pos v)) ord e _ _ ih

/-- Every common power of the prime factors of n preserves the annihilation relation. -/
theorem transfer {n : ℕ} (hn : n.Coprime v) (t : ZMod v)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t = (p : ZMod v)^f)
    (x y : GR v) (h : (n : GR v) ∣ x*y) :
    (n : GR v) ∣ dil t x * y := by
  apply (coeff_div ..).mpr
  intro i
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have hd' := (dvd_pow_self p he).trans hd
  obtain ⟨f,rfl⟩ := ht p hp hd'
  have : Fact p.Prime := ⟨hp⟩
  have hh : (p : GR v)^e ∣ x*y := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_dvd_cast hd).trans h
  have hu := lift_powers p (Nat.Coprime.of_dvd_left hd' hn) e f x y hh
  rw [← Nat.cast_pow] at hu
  simpa using (Int.natAbs_dvd_natAbs.mpr ((coeff_div ..).mp hu i))
end Orbit

namespace Orbit
open Finset
variable {v : ℕ} [NeZero v]
def cross (D : Finset (ZMod v)) (t g : ZMod v) : ℕ :=
  ((D ×ˢ D).filter fun xy => t*xy.1 - xy.2 = g).card

theorem cross_sum (D : Finset (ZMod v)) (t : ZMod v) :
    ∑ g, cross D t g = D.card * D.card := by
  simpa [cross] using (sum_fiberwise (D ×ˢ D) (fun xy => t*xy.1 - xy.2) (fun _ => (1 : ℕ)))

omit [NeZero v] in
theorem cross_eq (D : Finset (ZMod v)) (t g : ZMod v) :
    cross D t g = (D.filter fun x => t*x-g ∈ D).card := by
  refine card_bij' (fun a _ => a.1) (fun a _ => (a,t*a-g)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter,mem_product] at hab
    rw [mem_filter, show t*a-g=b by rw [← hab.2]; abel]
    exact hab.1
  · intro x hx
    simp only [mem_filter] at hx
    simp only [mem_filter,mem_product,hx.1,hx.2,true_and]
    abel
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter,mem_product] at hab
    simp only [Prod.mk.injEq,true_and]
    rw [← hab.2]
    abel
  · intros; rfl

omit [NeZero v] in
theorem zero_pairs (D : Finset (ZMod v)) : pairCount D 0 = D.card := by
  have e : pairCount D 0 = cross D 1 0 := by simp [pairCount,cross]
  rw [e,cross_eq]
  simp

/-- If every cross count is λ modulo n and the sum exceeds vλ,
one cross count is at least λ+n = k. -/
theorem force_translate {k l n : ℕ} (D : Finset (ZMod v)) (t : ZMod v)
    (hD : D.card = k) (hkl : k=l+n) (hk : v*l+n=k*k) (hn : 0<n)
    (hc : ∀ g, (n : ℤ) ∣ (cross D t g : ℤ) - l) :
    ∃ g, ∀ x ∈ D, t*x-g ∈ D := by
  by_contra! bad
  have bound (g : ZMod v) : cross D t g ≤ l := by
    have lt : cross D t g < D.card := by
      rw [cross_eq]
      refine lt_of_le_of_ne (card_filter_le ..) ?_
      intro e
      obtain ⟨x,hx,hb⟩ := bad g
      exact hb (card_filter_eq_iff.mp e x hx)
    obtain ⟨u,hu⟩ := hc g
    by_cases pos : 1 ≤ u
    · have b := mul_le_mul_of_nonneg_left pos (show (0:ℤ) ≤ n by omega)
      omega
    · have b := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ n by omega) (show u ≤ 0 by omega)
      omega
  have h := sum_le_sum (s:=univ) (fun g _ => bound g)
  rw [cross_sum,hD,sum_const,card_univ,ZMod.card,smul_eq_mul] at h
  omega
end Orbit

namespace Orbit
open Finset AddMonoidAlgebra
variable {v : ℕ} [NeZero v]

noncomputable def poly (D : Finset (ZMod v)) (t : ZMod v) : GR v :=
  ∑ x ∈ D, single (t*x) 1

noncomputable def total (v : ℕ) [NeZero v] : GR v :=
  ∑ x : ZMod v, single x 1

omit [NeZero v] in
theorem dil_poly (D : Finset (ZMod v)) (t : ZMod v) :
    dil t (poly D 1) = poly D t := by
  simp [poly]

omit [NeZero v] in
theorem prod_coeff (D : Finset (ZMod v)) (t g : ZMod v) :
    (poly D t * poly D (-1)).coeff g = (cross D t g : ℤ) := by
  unfold poly cross
  simp only [sum_mul, mul_sum, single_mul_single, one_mul, neg_one_mul,
    coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    card_filter, sum_product, sub_eq_add_neg, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem prod_total (D : Finset (ZMod v)) (t g : ZMod v) :
    (poly D t * total v).coeff g = (D.card : ℤ) := by
  have single_t (x : ZMod v) : (single (t*x) 1 * total v).coeff g = 1 := by
    unfold total
    simp only [mul_sum,single_mul_single,one_mul,coeff_sum,Finsupp.finsetSum_apply,
      coeff_single,Finsupp.single_apply,← eq_sub_iff_add_eq']
    simp
  simp only [poly,sum_mul,coeff_sum,Finsupp.finsetSum_apply,single_t,sum_const,nsmul_eq_mul,mul_one]

noncomputable def aux (D : Finset (ZMod v)) : GR v :=
  (v : GR v) * poly D (-1) - (D.card : GR v) * total v

theorem aux_coeff (D : Finset (ZMod v)) (t g : ZMod v) :
    (poly D t * aux D).coeff g =
    (v : ℤ)*cross D t g - (D.card : ℤ)*D.card := by
  unfold aux
  rw [mul_sub, mul_left_comm, mul_left_comm (poly D t) (D.card : GR v)]
  rw [coeff_sub]
  rw [Finsupp.sub_apply]
  change ((v : GR v) * (poly D t * poly D (-1))).coeff g -
    ((D.card : GR v) * (poly D t * total v)).coeff g = _
  rw [coeff_nat,coeff_nat,prod_coeff,prod_total]

theorem aux_dvd {k l n : ℕ} {D : Finset (ZMod v)} (hD : IsCyclicDifferenceSet v k l D)
    (hkl : k=l+n) (hk : v*l+n=k*k) :
    (n : GR v) ∣ poly D 1 * aux D := by
  rw [coeff_div]
  have hk' : (v : ℤ)*l+n=(k : ℤ)*k := by exact_mod_cast hk
  intro g
  rw [aux_coeff,hD.1,← hk']
  have same : cross D 1 g = pairCount D g := by simp [cross,pairCount]
  rw [same]
  by_cases hg : g = 0
  · rw [hg,zero_pairs,hD.1]
    refine ⟨(v:ℤ)-1, ?_⟩
    rw [hkl,Nat.cast_add]
    ring
  · rw [hD.2 g hg]
    exact ⟨-1, by ring⟩
end Orbit

/-!
The full-order cyclic multiplier criterion in the Hadamard case.
For a common power t, translate the set so t acts without a shift.
-/
namespace Orbit
open Finset
variable {v k l n : ℕ} [NeZero v]

theorem multiplier {D : Finset (ZMod v)} (hd : IsCyclicDifferenceSet v k l D)
    (hkl : k=l+n) (hk : v*l+n=k*k) (hn : 0<n) (hv : v+1=4*n)
    (hcop : n.Coprime v) (t : ZMod v)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t = (p : ZMod v)^f) :
    ∃ g, ∀ x ∈ D, t*x-g ∈ D := by
  have h := transfer hcop t ht _ _ (aux_dvd hd hkl hk)
  rw [dil_poly,coeff_div] at h
  apply force_translate D t hd.1 hkl hk hn
  intro g
  have e := h g
  have hk' : (v : ℤ)*l+n=(k : ℤ)*k := by exact_mod_cast hk
  have hv' : (v : ℤ)+1=4*(n : ℤ) := by exact_mod_cast hv
  rw [aux_coeff,hd.1,← hk'] at e
  obtain ⟨u,hu⟩ := e
  refine ⟨4*((cross D t g : ℤ)-l)-u-1, ?_⟩
  linear_combination -hu + ((cross D t g : ℤ)-l) * hv'

omit [NeZero v] in
theorem centered {D : Finset (ZMod v)} (hd : IsCyclicDifferenceSet v k l D)
    (t : ZMod v) (ht : IsUnit t) (hk : IsUnit (k : ZMod v))
    (hm : ∃ g, ∀ x ∈ D, t*x-g ∈ D) :
    ∃ E : Finset (ZMod v), IsCyclicDifferenceSet v k l E ∧ ∀ x ∈ E, t*x ∈ E := by
  obtain ⟨g,hg⟩ := hm
  have unitk := hk
  obtain ⟨u,hu⟩ := hk
  let b : ZMod v := ↑u⁻¹ * (∑ x ∈ D, x)
  have hb : (k : ZMod v)*b = ∑ x ∈ D, x := by
    unfold b
    rw [← hu,← mul_assoc,Units.mul_inv,one_mul]
  have hg' : ∑ x ∈ D, (t*x-g) = ∑ x ∈ D, x := by
    refine sum_nbij (fun x => t*x-g) hg ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ e => ht.mul_left_cancel (sub_left_inj.mp e)
    · have hh : D.image (fun x => t*x-g) = D := by
        refine eq_of_subset_of_card_le (image_subset_iff.mpr hg) ?_
        rw [card_image_of_injective _ (fun _ _ e => ht.mul_left_cancel (sub_left_inj.mp e))]
      intro y hy
      obtain ⟨x,hx,he⟩ := mem_image.mp (hh.symm ▸ hy : y ∈ D.image (fun x => t*x-g))
      exact ⟨x,hx,he⟩
  have fixed : t*b-g=b := by
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hd.1,← hb] at hg'
    apply unitk.mul_left_cancel
    rw [mul_sub,mul_left_comm,hg']
  let E := D.image (fun x => x-b)
  have mem (x : ZMod v) : x ∈ E ↔ x+b ∈ D := by
    simp only [E, mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa
    · exact fun hx => ⟨x+b,hx,by abel⟩
  refine ⟨E, ⟨(card_image_of_injective D (fun _ _ e => sub_left_inj.mp e)).trans hd.1, ?_⟩, ?_⟩
  · intro r hr
    rw [← hd.2 r hr]
    unfold pairCount
    refine card_bij' (fun z _ => (z.1+b,z.2+b)) (fun z _ => (z.1-b,z.2-b)) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simpa only [mem_filter,mem_product,mem,add_sub_add_right_eq_sub] using h
    · rintro ⟨i,j⟩ h
      simpa only [mem_filter,mem_product,mem,sub_add_cancel,sub_sub_sub_cancel_right] using h
    · intros; simp
    · intros; simp
  · intro x hx
    rw [mem] at hx ⊢
    have e : t*(x+b)-g = t*x+b := by rw [mul_add,add_sub_assoc,fixed]
    exact e ▸ hg _ hx

end Orbit

/-!
An invariant set away from zero in a prime field splits into complete orbits.
-/
namespace Orbit
open Finset
theorem orbit_div {m : ℕ} [Fact m.Prime] {a : ZMod m} {d : ℕ}
    (hd : 0 < d) (ha : orderOf a = d) (S : Finset (ZMod m))
    (hz : 0 ∉ S) (hS : ∀ x ∈ S, a*x ∈ S) : d ∣ S.card := by
  have hp : a^d=1 := ha ▸ pow_orderOf_eq_one a
  have hu := IsUnit.of_pow_eq_one hp hd.ne'
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx⟩ := hs
      have x0 : x ≠ 0 := fun e => hz (e ▸ hx)
      let B := (range d).image (fun i => a^i*x)
      have bc : B.card = d := by
        rw [show B = _ from rfl,card_image_of_injOn, card_range]
        intro i hi j hj he
        exact pow_injOn_Iio_orderOf
          (show i < orderOf a by rw [ha]; exact mem_range.mp hi)
          (show j < orderOf a by rw [ha]; exact mem_range.mp hj)
          (mul_right_cancel₀ x0 he)
      have sub : B ⊆ S := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        have allpow (j : ℕ) : a^j*x ∈ S := by
          induction j with
          | zero => simpa
          | succ j h =>
            rw [pow_succ',mul_assoc]
            exact hS _ h
        exact allpow i
      have into : ∀ y ∈ B, a*y ∈ B := by
        intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have il := mem_range.mp hi
        rw [← mul_assoc,← pow_succ']
        by_cases he : i+1=d
        · rw [he,hp,one_mul]
          exact mem_image.mpr ⟨0,mem_range.mpr hd,by simp⟩
        · exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
      have beq : B.image (fun y => a*y) = B := by
        refine eq_of_subset_of_card_le (image_subset_iff.mpr into) ?_
        rw [card_image_of_injective B (fun _ _ h => hu.mul_left_cancel h)]
      have dec : S \ B ⊂ S := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        have xb : x ∈ B := mem_image.mpr ⟨0,mem_range.mpr hd,by simp⟩
        exact (mem_sdiff.mp (h hx)).2 xb
      have closed : ∀ y ∈ S \ B, a*y ∈ S \ B := by
        intro y hy
        obtain ⟨ys,yb⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hS y ys,fun h => ?_⟩
        rw [← beq] at h
        obtain ⟨z,hz',he⟩ := mem_image.mp h
        exact yb (hu.mul_left_cancel he ▸ hz')
      have r := ih (S \ B) dec (fun h => hz (mem_sdiff.mp h).1) closed
      rw [← card_sdiff_add_card_eq_card sub,bc]
      exact dvd_add r (dvd_refl _)
    · simp [not_nonempty_iff_eq_empty.mp hs]
end Orbit

/-!
Projection of an actual difference set onto the first CRT coordinate.
Retain the correlation at every shift, including nonzero shifts.
-/
namespace Orbit
open Finset
variable {v w m k l n : ℕ} [NeZero v] [NeZero w] [NeZero m]
abbrev Split (v w m : ℕ) := ZMod v ≃+* ZMod w × ZMod m

def rows (e : Split v w m) (E : Finset (ZMod v)) (i : ZMod w) : ℕ :=
  (E.filter fun x => (e x).1 = i).card

omit [NeZero v] [NeZero m] in
theorem weighted (e : Split v w m) (E : Finset (ZMod v)) (f : ZMod w → ℕ) :
    ∑ i, rows e E i * f i = ∑ x ∈ E, f (e x).1 := by
  rw [← sum_fiberwise E (fun x => (e x).1) (fun x => f (e x).1)]
  apply sum_congr rfl
  intro i _
  rw [show rows e E i * f i = ∑ _x ∈ E.filter (fun x => (e x).1 = i), f i by
    simp [rows]]
  exact sum_congr rfl fun _ hx => congrArg f (mem_filter.mp hx).2.symm

omit [NeZero v] [NeZero m] in
theorem rows_sum (e : Split v w m) (E : Finset (ZMod v)) :
    ∑ i, rows e E i = E.card := by simpa using weighted e E (fun _ => 1)

omit [NeZero m] in
theorem raw_corr (e : Split v w m) (E : Finset (ZMod v)) (s : ZMod w) :
    ∑ i, rows e E i * rows e E (i+s) =
    ∑ r : ZMod v, if (e r).1 = s then pairCount E r else 0 := by
  let f (a : ZMod v × ZMod v) : ℕ := if (e (a.1-a.2)).1 = s then 1 else 0
  have fiber (r : ZMod v) :
      (∑ a ∈ (E ×ˢ E).filter (fun a => a.1-a.2=r), f a) =
       if (e r).1 = s then pairCount E r else 0 := by
    have z : (∑ a ∈ (E ×ˢ E).filter (fun a => a.1-a.2=r), f a) =
        ∑ _a ∈ (E ×ˢ E).filter (fun a => a.1-a.2=r), if (e r).1=s then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      unfold f
      rw [(mem_filter.mp ha).2]
    rw [z]
    split <;> simp [pairCount]
  simp_rw [← fiber]
  rw [sum_fiberwise,sum_product, sum_comm,weighted e E (fun i => rows e E (i+s))]
  apply sum_congr rfl
  intro x hx
  unfold rows
  rw [card_filter]
  apply sum_congr rfl
  intro y hy
  simp [f,sub_eq_iff_eq_add',add_comm]

theorem corr (e : Split v w m) {E : Finset (ZMod v)} (h : IsCyclicDifferenceSet v k l E)
    (hk : k=l+n) (s : ZMod w) :
    ∑ i, rows e E i * rows e E (i+s) = m*l + if s=0 then n else 0 := by
  have zero (r : ZMod v) : pairCount E r = l + if r=0 then n else 0 := by
    by_cases hr : r=0
    · rw [hr,zero_pairs,h.1,hk,if_pos rfl]
    · rw [h.2 r hr,if_neg hr,add_zero]
  have sep (r : ZMod v) :
      (if (e r).1=s then pairCount E r else 0) =
      (if (e r).1=s then l else 0) + if r=0 then (if s=0 then n else 0) else 0 := by
    rw [zero]; by_cases hr : r=0
    · subst r; by_cases hs : s=0 <;> simp [hs,eq_comm]
    · simp [hr]
  rw [raw_corr]
  simp_rw [sep]
  rw [sum_add_distrib,Fintype.sum_ite_eq']
  congr 1
  refine (e.toEquiv.sum_comp (fun z => if z.1 = s then l else 0)).trans ?_
  rw [Fintype.sum_prod_type]
  rw [sum_comm]; simp [ZMod.card]

def balanced (e : Split v w m) (E : Finset (ZMod v)) (i : ZMod w) : ℤ :=
  2*(rows e E i : ℤ) - m

theorem centered_corr (e : Split v w m) {E : Finset (ZMod v)} (h : IsCyclicDifferenceSet v k l E)
    (hk : k=l+n) (hv : w*m+1=4*n) (hl : l+1=n) (s : ZMod w) :
    ∑ i, balanced e E i * balanced e E (i+s) =
    (if s=0 then (w:ℤ)*m+1 else 0) - m := by
  have c : ∑ i, (rows e E i : ℤ) * (rows e E (i+s) : ℤ) =
      (m:ℤ)*l + if s=0 then (n:ℤ) else 0 := by exact_mod_cast corr e h hk s
  have a : ∑ i, (rows e E i : ℤ) = k := by exact_mod_cast (rows_sum e E).trans h.1
  have b : ∑ i : ZMod w, (rows e E (i+s) : ℤ) = k :=
    (Equiv.sum_comp (Equiv.addRight s) (fun i => (rows e E i : ℤ))).trans a
  have q : (w:ℤ)*m+1=4*n := by exact_mod_cast hv
  have j : (l:ℤ)+1=n := by exact_mod_cast hl
  have r : (k:ℤ)=l+(n:ℤ) := by exact_mod_cast hk
  have expand (i : ZMod w) :
      balanced e E i * balanced e E (i+s) =
      4*((rows e E i : ℤ)*rows e E (i+s)) -
       2*(m:ℤ)*(rows e E i : ℤ) - 2*(m:ℤ)*(rows e E (i+s) : ℤ) + m*(m:ℤ) := by
    unfold balanced; ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    c,a,b,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  split <;> nlinarith [congrArg (fun u : ℤ => u*m) q,congrArg (fun u : ℤ => u*m) r]

end Orbit

namespace Orbit
open Finset
variable {v w m d h : ℕ} [NeZero v] [NeZero w] [Fact m.Prime]

omit [NeZero v] [NeZero w] in
theorem split_row (e : Split v w m) (E : Finset (ZMod v)) (t : ZMod v)
    (hf : ∀ x ∈ E, t*x ∈ E) (hw : (e t).1 = 1)
    (hd : 0 < d) (ord : orderOf (e t).2 = d) (hm : m=2*d*h+1) (i : ZMod w) :
    ∃ z b : ℤ, |b| = 1 ∧ balanced e E i = 2*(d:ℤ)*z + b := by
  let R := E.filter fun x => (e x).1 = i
  let S := R.image (fun x => (e x).2)
  have card : S.card = rows e E i := by
    refine card_image_of_injOn ?_
    intro x hx y hy he
    exact e.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
  have closed : ∀ y ∈ S.erase 0, (e t).2*y ∈ S.erase 0 := by
    intro y hy
    obtain ⟨yn,ys⟩ := mem_erase.mp hy
    have nz : (e t).2 ≠ 0 :=
      (IsUnit.of_pow_eq_one (show (e t).2^d = 1 by rw [← ord,pow_orderOf_eq_one]) hd.ne').ne_zero
    refine mem_erase.mpr ⟨mul_ne_zero nz yn, ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ys
    obtain ⟨he,hj⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨t*x,mem_filter.mpr ⟨hf _ he,?_⟩,?_⟩ <;> simp [map_mul,hw,hj]
  obtain ⟨u,hu⟩ := orbit_div hd ord _ (notMem_erase 0 S) closed
  have hm' : (m:ℤ)=2*(d:ℤ)*h+1 := by exact_mod_cast hm
  unfold balanced
  by_cases hz : 0 ∈ S
  · have cr : rows e E i = d*u+1 := by rw [← card,← hu,card_erase_add_one hz]
    refine ⟨(u:ℤ)-h,1,by norm_num,?_⟩
    rw [cr,Nat.cast_add,Nat.cast_one,Nat.cast_mul,hm']
    ring
  · rw [erase_eq_of_notMem hz,card] at hu
    refine ⟨(u:ℤ)-h,-1,by norm_num,?_⟩
    rw [hu,Nat.cast_mul,hm']
    ring
end Orbit

/-!
A correlation obstruction for projections with sparse allowed row sizes.
All sums below are exact integers. The nonzero-shift equations are essential.
-/
namespace Orbit
open Finset
variable {w : ℕ} [NeZero w]

def dot (x y : ZMod w → ℤ) (s : ZMod w) : ℤ := ∑ i, x i * y (i+s)

theorem energy_nonneg (x : ZMod w → ℤ) : 0 ≤ dot x x 0 := by
  simp only [dot,add_zero]
  exact sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem sum_dot (x : ZMod w → ℤ) : ∑ s, dot x x s = (∑ i, x i)^2 := by
  unfold dot
  rw [sum_comm,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (fun u => x i * u) (Equiv.sum_comp (Equiv.addLeft i) x)

/-- Every integer lies between minus its square and its square. -/
theorem int_bound (u : ℤ) : |u| ≤ u*u := by
  rcases le_or_gt u 0 with h|h
  · rw [abs_of_nonpos h]
    rcases eq_or_ne u 0 with rfl|ne
    · simp
    nlinarith [show u ≤ -1 by omega]
  · rw [abs_of_pos h]
    nlinarith [show 1 ≤ u by omega]

theorem dot_bounds (x b : ZMod w → ℤ) (hb : ∀ i, |b i| = 1) (s : ZMod w) :
    |dot x b s| ≤ dot x x 0 ∧ |dot b x s| ≤ dot x x 0 ∧ |dot b b s| ≤ w := by
  simp only [dot, add_zero]
  refine ⟨(abs_sum_le_sum_abs ..).trans ?_,(abs_sum_le_sum_abs ..).trans ?_,
    (abs_sum_le_sum_abs ..).trans ?_⟩
  · apply sum_le_sum
    intro i _
    rw [abs_mul,hb,mul_one]
    exact int_bound _
  · have h : ∑ i, x (i+s) * x (i+s) = ∑ i, x i * x i :=
      Equiv.sum_comp (Equiv.addRight s) (fun i => x i * x i)
    rw [← h]
    apply sum_le_sum
    intro i _
    rw [abs_mul,hb,one_mul]
    exact int_bound _
  · simp [abs_mul,hb,ZMod.card]

theorem expand_dot (c x b : ZMod w → ℤ) (a : ℤ) (hc : ∀ i, c i = a*x i + b i)
    (s : ZMod w) :
    dot c c s = a^2 * dot x x s + a * dot x b s + a * dot b x s + dot b b s := by
  unfold dot
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hc,hc]
  ring

/-- The two moment equations give a short interval. The cross-correlations
force its only possible integer values to be squares when the gap is large. -/
theorem obstruction (c x b : ZMod w → ℤ) (a m : ℤ) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hb : ∀ i, |b i| = 1) (hc : ∀ i, c i = a*x i + b i)
    (sum_c : ∑ i, c i = -1)
    (corr : ∀ s, dot c c s = (if s=0 then (w:ℤ)*m+1 else 0) - m)
    (gap : ∀ B : ℤ, 0 ≤ B → (a^2-2*a)*B ≤ (w-1)*(m-1) →
      (w-1)*(m-1) ≤ (a^2+2*a)*B →
      2*a*B+w+m < a^2 ∧ ∀ z : ℤ, |a*z+1| ≤ w → B ≠ z^2) : False := by
  have bb : dot b b 0 = (w:ℤ) := by
    have one (i : ZMod w) : b i * b i = 1 := by
      rw [← sq,← sq_abs,hb]; norm_num
    simp [dot,one,ZMod.card]
  have at0 := corr 0
  rw [expand_dot c x b a hc,bb,if_pos rfl] at at0
  obtain ⟨h1,h2,_⟩ := dot_bounds x b hb 0
  have hh1 := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 ha
  have hh2 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 ha
  have hh3 := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 ha
  have hh4 := mul_le_mul_of_nonneg_left (abs_le.mp h2).2 ha
  obtain ⟨bound,nsq⟩ := gap (dot x x 0) (energy_nonneg x)
    (by linarith only [hh1,hh2,at0]) (by linarith only [hh3,hh4,at0])
  have off (s : ZMod w) (hs : s ≠ 0) : dot x x s = 0 := by
    have eq := corr s
    rw [expand_dot c x b a hc,if_neg hs] at eq
    obtain ⟨h3,h4,h5⟩ := dot_bounds x b hb s
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hx := mul_le_mul_of_nonneg_left (show dot x x s ≤ -1 by omega) (sq_nonneg a)
      have p := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 ha
      have q := mul_le_mul_of_nonneg_left (abs_le.mp h4).2 ha
      linarith only [hx,p,q,(abs_le.mp h5).2,bound,eq]
    · have hx := mul_le_mul_of_nonneg_left (show 1 ≤ dot x x s by omega) (sq_nonneg a)
      have p := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 ha
      have q := mul_le_mul_of_nonneg_left (abs_le.mp h4).1 ha
      linarith only [hx,p,q,(abs_le.mp h5).1,bound,eq,hm]
  have eb : |∑ i, b i| ≤ (w:ℤ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simp [hb,ZMod.card]
  have bal : a*(∑ i, x i)+1 = -∑ i, b i := by
    simp_rw [hc] at sum_c
    rw [sum_add_distrib,← mul_sum] at sum_c
    linarith
  apply nsq (∑ i, x i) (by rw [bal,abs_neg];exact eb)
  rw [← sum_dot, sum_eq_single 0 (fun s _ hn => off s hn) (by simp)]
end Orbit

namespace Orbit
open Finset

/-- A numerical separation condition for a (w by m) split with cycle length d.
The first inequality uses the zero shift. The next tests use all other shifts. -/
def Gap (w m d : ℕ) : Prop :=
  let a : ℤ := 2*(d:ℤ)
  ∀ B : ℤ, 0 ≤ B → (a^2-2*a)*B ≤ ((w:ℤ)-1)*((m:ℤ)-1) →
    ((w:ℤ)-1)*((m:ℤ)-1) ≤ (a^2+2*a)*B →
    2*a*B+(w:ℤ)+m < a^2 ∧ ∀ z : ℤ, |a*z+1| ≤ (w:ℤ) → B ≠ z^2

/-- Multiplier orbit obstruction for cyclic Hadamard difference sets.
No external multiplier theorem is assumed. -/
theorem exclusion (w m d h t v k l n : ℕ) [NeZero w] [NeZero v]
    (hm : m.Prime) (cop : w.Coprime m) (defv : v=w*m)
    (hv : v+1=4*n) (hn : 0<n) (hk : k=l+n) (hl : l+1=n)
    (hc : n.Coprime v) (hu : t.Coprime v) (hku : k.Coprime v)
    (pows : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t%v=p^f%v)
    (fixed : t%w=1%w) (hd : 0<d) (ord : orderOf (t:ZMod m) = d)
    (shape : m=2*d*h+1) (gap : Gap w m d)
    (D : Finset (ZMod v)) : ¬ IsCyclicDifferenceSet v k l D := by
  have : Fact m.Prime := ⟨hm⟩
  intro hD
  have ar : v*l+n=k*k := by nlinarith [congrArg (fun z => z*l) hv]
  have pw (p : ℕ) (hp : p.Prime) (hdv : p ∣ n) : ∃ f : ℕ, (t:ZMod v)=(p:ZMod v)^f := by
    obtain ⟨f,he⟩ := pows p hp hdv
    refine ⟨f, ZMod.val_injective _ ?_⟩
    rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_natCast,he]
  obtain ⟨E,hE,hfix⟩ := centered hD (t:ZMod v)
    ((ZMod.isUnit_iff_coprime ..).mpr hu) ((ZMod.isUnit_iff_coprime ..).mpr hku)
    (multiplier hD hk ar hn hv hc t pw)
  let e : Split v w m := defv.symm ▸ ZMod.chineseRemainder cop
  have left : (e (t:ZMod v)).1 = 1 := by
    rw [map_natCast,Prod.fst_natCast]
    apply ZMod.val_injective w
    simpa only [ZMod.val_natCast,Nat.cast_one] using
      (show (t:ZMod w).val = ((1:ℕ):ZMod w).val by rw [ZMod.val_natCast,ZMod.val_natCast,fixed])
  have right : orderOf (e (t:ZMod v)).2 = d := by
    rw [map_natCast,Prod.snd_natCast,ord]
  choose x b hb using split_row e E t hfix left hd right shape
  have csum : ∑ i, balanced e E i = -1 := by
    have cnt : ∑ i, (rows e E i : ℤ) = k := by exact_mod_cast (rows_sum e E).trans hE.1
    have prod : (w:ℤ)*m+1=4*n := by exact_mod_cast (show w*m+1=4*n by omega)
    simp only [balanced,sum_sub_distrib,← mul_sum,cnt,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    omega
  exact obstruction (balanced e E) x b (2*(d:ℤ)) m (by positivity) (by positivity)
    (fun i => (hb i).1) (fun i => (hb i).2) csum (centered_corr e hE hk (defv ▸ hv) hl) gap

end Orbit

theorem OMA.solution : OMA.R_song_golomb_cyclic_hadamard_periods_R1.H1 := by
  intro n v hn hv he w m d h t hw hm cop eq hd shape ht fixed ord powers
  obtain ⟨D,hD⟩ := he
  have v1 : v+1=4*n := by omega
  have : NeZero v := ⟨by omega⟩
  have : NeZero w := ⟨by omega⟩
  have nc : n.Coprime v := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hpd
    have hh := dvd_mul_of_dvd_right hp 4
    rw [← v1] at hh
    exact (Nat.dvd_add_right hpd).mp hh
  have kc : (2*n-1).Coprime v := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hpd
    have hh := dvd_mul_of_dvd_right hp 2
    rw [show v=2*(2*n-1)+1 by omega] at hpd
    exact (Nat.dvd_add_right hh).mp hpd
  by_contra bad
  refine Orbit.exclusion w m d h t v (2*n-1) (n-1) n hm cop eq v1 hn
    (by omega) (by omega) nc ht kc powers fixed hd ord shape ?_ D hD
  dsimp only [Orbit.Gap]
  intro B nonneg lo hi
  constructor
  · by_contra! hge
    apply bad
    refine ⟨B,nonneg,?_,?_,Or.inl ?_⟩ <;> linarith
  · intro z hz ez
    apply bad
    refine ⟨B,nonneg,?_,?_,Or.inr ⟨z,hz,ez⟩⟩ <;> linarith
