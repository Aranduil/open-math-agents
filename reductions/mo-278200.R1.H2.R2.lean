import OMAReductions.R_mo_278200_R1
import Mathlib

-- Reduction mo-278200.R1.H2.R2 of step mo-278200.R1.H2
-- Credit: @GTXFerrari

/-!
# Incompatible element orders

Source https://mathoverflow.net/questions/278200. YCor's comment uses
incompatible prime powers in alternating groups. We apply the obstruction
to arbitrary sets of orders, then to cocliques in the prime graph,
and to spectra too small in the usual ordering to allow an lcm. The
alternating groups are handled directly using Bertrand's postulate.

The two remaining inputs concern the classification of non-alternating
simple groups with no three-prime coclique. Compare Vasil'ev and Vdovin, arXiv:0905.1164,
and the spectrum descriptions in arXiv:1102.3021, arXiv:1609.00518 and
arXiv:1806.07045. No classification theorem is assumed in the lemmas
about arbitrary finite groups.
-/

namespace OMA.R_mo_278200_R1_H2_R2

open OMA.S_mo_278200

-- Credit: @qixingyiguan
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/mo-278200.R1.H2.R1.lean#L30-L36 (via LTS Wiki)
lemma maximal_multiple (G : Type) [Group G] [Finite G] (x : G) :
    ∃ m ∈ mu G, orderOf x ∣ m := by
  let s : Set G := {y | orderOf x ∣ orderOf y}
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image s orderOf (Set.toFinite s) ⟨x, dvd_refl _⟩
  refine ⟨orderOf y, ⟨⟨y, rfl⟩, ?_⟩, hy⟩
  rintro _ ⟨z, rfl⟩ h
  exact Nat.le_antisymm (hmax z (dvd_trans hy h)) (Nat.le_of_dvd (orderOf_pos z) h)

variable {G : Type} [Group G] [Finite G]

lemma divisor_order {a b : ℕ} (bmem : b ∈ omega G) (dv : a ∣ b) : a ∈ omega G := by
  obtain ⟨x,rfl⟩ := bmem
  exact ⟨x ^ (orderOf x / a), orderOf_pow_orderOf_div (orderOf_pos x).ne' dv⟩

lemma mu_finite (G : Type) [Group G] [Finite G] : (mu G).Finite :=
  (Set.finite_range (orderOf : G → ℕ)).subset fun _ h => h.1

/-- The size of any set of pairwise incompatible orders is a lower
bound for the number of maximal orders. -/
theorem incompatible {S : Set ℕ} (mem : S ⊆ omega G)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b ∉ omega G) :
    S.ncard ≤ (mu G).ncard := by
  classical
  have ext (a) (ha : a ∈ S) : ∃ m ∈ mu G, a ∣ m := by
    obtain ⟨x,hx⟩ := mem ha
    rw [← hx]
    exact maximal_multiple G x
  choose! f ff dv using ext
  refine Set.ncard_le_ncard_of_injOn f ff ?_ (mu_finite G)
  intro a ha b hb eq
  by_contra ne
  exact sep a ha b hb ne
    (divisor_order (ff b hb).1 (Nat.lcm_dvd (eq ▸ dv a ha) (dv b hb)))

lemma three_orders {a b c : ℕ} (ha : a ∈ omega G) (hb : b ∈ omega G) (hc : c ∈ omega G)
    (ab : Nat.lcm a b ∉ omega G) (ac : Nat.lcm a c ∉ omega G)
    (bc : Nat.lcm b c ∉ omega G) : 3 ≤ (mu G).ncard := by
  have dab : a ≠ b := by rintro rfl; exact ab (by simpa using ha)
  have dac : a ≠ c := by rintro rfl; exact ac (by simpa using ha)
  have dbc : b ≠ c := by rintro rfl; exact bc (by simpa using hb)
  have sz : ({a,b,c} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [dab,dac]), Set.ncard_pair dbc]
  rw [← sz]
  apply incompatible
  · simp [Set.insert_subset_iff,ha,hb,hc]
  · intro i hi j hj ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact False.elim (ne rfl) | assumption | rw [Nat.lcm_comm]; assumption

lemma prime_order {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ Nat.card G) : p ∈ omega G := by
  have fact : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card' p hd

/-- A three-vertex coclique in the prime graph suffices. -/
theorem prime_triple (indep : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ Nat.card G ∧ q ∣ Nat.card G ∧ r ∣ Nat.card G ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p*q ∉ omega G ∧ p*r ∉ omega G ∧ q*r ∉ omega G) :
    3 ≤ (mu G).ncard := by
  obtain ⟨p,q,r,hp,hq,hr,dp,dq,dr,pq,pr,qr,u,v,w⟩ := indep
  apply three_orders (prime_order hp dp) (prime_order hq dq) (prime_order hr dr)
  · rwa [((Nat.coprime_primes hp hq).mpr pq).lcm_eq_mul]
  · rwa [((Nat.coprime_primes hp hr).mpr pr).lcm_eq_mul]
  · rwa [((Nat.coprime_primes hq hr).mpr qr).lcm_eq_mul]

theorem cap {a b c M : ℕ} (ha : a ∈ omega G) (hb : b ∈ omega G) (hc : c ∈ omega G)
    (limit : ∀ x : G, orderOf x ≤ M)
    (ab : M < Nat.lcm a b) (ac : M < Nat.lcm a c) (bc : M < Nat.lcm b c) :
    3 ≤ (mu G).ncard := by
  have out (k) (h : M < k) : k ∉ omega G := by
    rintro ⟨x,rfl⟩
    exact h.not_ge (limit x)
  exact three_orders ha hb hc (out _ ab) (out _ ac) (out _ bc)

/-- Before the central quotient the two torus orders have common
divisor at most three. Subtracting them leaves 2, q+2 or q−2. -/
lemma common_divisor {q u v t : ℕ} (lo : 6 ≤ q) (hu : u+1 = q^2)
    (hv : v = q^2+1 ∨ v = q^2+q+1 ∨ v+q = q^2+1)
    (a : t ∣ u) (b : t ∣ v) : t ≤ 3 := by
  rcases hv with z | z | z
  · have d : t ∣ 2 := by
      have h := Nat.dvd_sub b a
      rwa [show v-u=2 by omega] at h
    exact (Nat.le_of_dvd (by decide) d).trans (by decide)
  · have d : t ∣ q+2 := by
      have h := Nat.dvd_sub b a
      rwa [show v-u = q+2 by omega] at h
    have h : t ∣ 3 := by
      apply (Nat.dvd_add_iff_right (d.mul_left (q-2))).mpr
      rwa [show (q-2)*(q+2)+3 = u by
        have := Nat.sub_add_cancel (show 2 ≤ q by omega)
        nlinarith]
    exact Nat.le_of_dvd (by decide) h
  · have d : t ∣ q-2 := by
      have h := Nat.dvd_sub a b
      rwa [show u-v = q-2 by omega] at h
    have h : t ∣ 3 := by
      apply (Nat.dvd_add_iff_right (d.mul_right (q+2))).mpr
      rwa [show (q-2)*(q+2)+3 = u by
        have := Nat.sub_add_cancel (show 2 ≤ q by omega)
        nlinarith]
    exact Nat.le_of_dvd (by decide) h

lemma avoids_characteristic {p q d a b : ℕ} (hp : Nat.Prime p) (div : p ∣ q)
    (left : d*a+1 = q^2)
    (right : d*b = q^2+1 ∨ d*b = q^2+q+1 ∨ d*b+q = q^2+1) :
    p.Coprime a ∧ p.Coprime b := by
  have sq : p ∣ q^2 := by rw [pow_two]; exact div.mul_right _
  constructor
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (h.mul_left d)).mpr (left.symm ▸ sq))
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    have dv := h.mul_left d
    apply hp.not_dvd_one
    rcases right with e|e|e
    · exact (Nat.dvd_add_iff_right sq).mpr (e ▸ dv)
    · exact (Nat.dvd_add_iff_right (dvd_add sq div)).mpr (e ▸ dv)
    · exact (Nat.dvd_add_iff_right sq).mpr (e ▸ dvd_add dv div)

/-- If each of the two integer orders is large compared to the
central divisor and their scaled gcd is small, no single element
can carry both of them. -/
lemma lcm_large {a b d u M : ℕ} (ld : d ≤ 3)
    (lo : 20 ≤ u) (half : 2*M < 3*u)
    (ha : u ≤ d*a) (hb : u ≤ d*b) (g : d * Nat.gcd a b ≤ 3) :
    M < Nat.lcm a b := by
  by_contra! le
  have high : u*u ≤ 9*M := calc
    _ ≤ (d*a)*(d*b) := Nat.mul_le_mul ha hb
    _ = d*(d*Nat.gcd a b*Nat.lcm a b) := by
      rw [mul_assoc d (Nat.gcd a b),Nat.gcd_mul_lcm]
      ring
    _ ≤ 3*(3*M) := Nat.mul_le_mul ld (Nat.mul_le_mul g le)
    _ = _ := by ring
  nlinarith

/-- A uniform numerical criterion covering the two dimension-three
families and the four-dimensional symplectic family. Only the cap
on the spectrum, two torus orders and Cauchy's theorem are used. -/
theorem quadratic_orders {p q d a b : ℕ} (lo : 6 ≤ q)
    (hp : p.Prime) (div : p ∣ q) (card : p ∣ Nat.card G)
    (ld : d ≤ 3) (ratio : 3*d ≤ 2*p)
    (ha : a ∈ omega G) (hb : b ∈ omega G)
    (left : d*a+1 = q^2)
    (right : d*b = q^2+1 ∨ d*b = q^2+q+1 ∨ d*b+q = q^2+1)
    (limit : ∀ x : G, orderOf x ≤ q^2+q+1) : 3 ≤ (mu G).ncard := by
  let u := q^2-q+1
  let M := q^2+q+1
  have sq : q ≤ q^2 := by nlinarith
  have big : 20 ≤ u := by unfold u; have := Nat.sub_add_cancel sq; nlinarith
  have half : 2*M < 3*u := by
    unfold u M
    have := Nat.sub_add_cancel sq
    nlinarith
  have al : u ≤ d*a := by unfold u; omega
  have bl : u ≤ d*b := by unfold u; omega
  have g : d*Nat.gcd a b ≤ 3 :=
    common_divisor lo left right (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left _ _))
      (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
  have gap (k) (h : u ≤ d*k) : M < p*k := by
    have v := Nat.mul_le_mul_right k ratio
    nlinarith only [v,h,half]
  obtain ⟨pa,pb⟩ := avoids_characteristic hp div left right
  apply cap (prime_order hp card) ha hb limit
  · rw [pa.lcm_eq_mul]
    exact gap _ al
  · rw [pb.lcm_eq_mul]
    exact gap _ bl
  · exact lcm_large ld big half al bl g

section Alternating

open Equiv.Perm

-- Credit: @schulzee
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a188666.lean#L503-L514 (via LTS Wiki)
lemma primePow_dvd_lcm (p j : ℕ) (hp : p.Prime) (s : Finset ℕ) (hs : ∀ x ∈ s, x ≠ 0)
    (h : p ^ j ∣ s.lcm id) (hj : j ≠ 0) : ∃ x ∈ s, p ^ j ∣ x := by
  have hne : s.lcm id ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp only [id, not_exists, not_and]
    intro x hx h0
    exact hs x hx h0
  have h1 : j ≤ (s.lcm id).factorization p := (hp.pow_dvd_iff_le_factorization hne).mp h
  rw [Finset.factorization_lcm (f := id) (fun x hx => hs x hx) p] at h1
  have hpos : (⊥ : ℕ) < j := Nat.pos_of_ne_zero hj
  obtain ⟨x, hx, hjx⟩ := (Finset.le_sup_iff hpos).mp h1
  exact ⟨x, hx, (hp.pow_dvd_iff_le_factorization (hs x hx)).mpr hjx⟩

variable {n a b c : ℕ}

lemma cycle_slot {g : alternatingGroup (Fin n)} (ha : IsPrimePow a)
    (dv : a ∣ orderOf g) : ∃ x ∈ g.val.cycleType, a ∣ x := by
  let S := g.val.cycleType
  have nz (x) (hx : x ∈ S.toFinset) : x ≠ 0 := by
    have := two_le_of_mem_cycleType (σ := g.val) (Multiset.mem_toFinset.mp hx)
    omega
  have h : orderOf g ∣ S.toFinset.lcm id := by
    rw [← orderOf_injective _ (alternatingGroup (Fin n)).subtype_injective g]
    change orderOf g.val ∣ _
    rw [← lcm_cycleType]
    refine Multiset.lcm_dvd.mpr fun x hx => ?_
    exact Finset.dvd_lcm (f := id) (Multiset.mem_toFinset.mpr hx)
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  obtain ⟨x,hx,dx⟩ := primePow_dvd_lcm p j hp _ nz (dv.trans h) hj.ne'
  exact ⟨x,Multiset.mem_toFinset.mp hx,dx⟩

/-- Coprime prime powers in the same cycle use at least as many points
as in separate cycles. -/
lemma two_slots {s : Multiset ℕ} {x y : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (cop : a.Coprime b) (hx : x ∈ s) (hy : y ∈ s) (px : 0 < x) (py : 0 < y)
    (dx : a ∣ x) (dy : b ∣ y) : a+b ≤ s.sum := by
  by_cases same : x = y
  · subst y
    have le := Nat.le_of_dvd px (cop.mul_dvd_of_dvd_of_dvd dx dy)
    have := Multiset.le_sum_of_mem hx
    nlinarith
  have h := Multiset.le_sum_of_mem ((Multiset.mem_erase_of_ne (Ne.symm same)).mpr hy)
  rw [← Multiset.cons_erase hx, Multiset.sum_cons]
  exact Nat.add_le_add (Nat.le_of_dvd px dx) ((Nat.le_of_dvd py dy).trans h)

lemma three_slots {g : alternatingGroup (Fin n)}
    (ha : IsPrimePow a) (hb : IsPrimePow b) (hc : IsPrimePow c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (da : a ∣ orderOf g) (db : b ∣ orderOf g) (dc : c ∣ orderOf g) : a+b+c ≤ n := by
  obtain ⟨x,hx,dx⟩ := cycle_slot ha da
  obtain ⟨y,hy,dy⟩ := cycle_slot hb db
  obtain ⟨z,hz,dz⟩ := cycle_slot hc dc
  have px : 0 < x := lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType hx)
  have py : 0 < y := lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType hy)
  have pz : 0 < z := lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType hz)
  have la := ha.one_lt
  have lb := hb.one_lt
  have lc := hc.one_lt
  refine le_trans ?_ (show g.val.cycleType.sum ≤ n by simpa using g.val.sum_cycleType_le)
  by_cases sx : x = z
  · subst x
    have h := two_slots (show 2 ≤ a*c by nlinarith) lb (ab.mul_left bc.symm)
      hz hy pz py (ac.mul_dvd_of_dvd_of_dvd dx dz) dy
    nlinarith
  by_cases sy : y = z
  · subst y
    have h := two_slots (show 2 ≤ b*c by nlinarith) la (ab.symm.mul_left ac.symm)
      hz hx pz px (bc.mul_dvd_of_dvd_of_dvd dy dz) dx
    nlinarith
  have h := two_slots la lb ab ((Multiset.mem_erase_of_ne sx).mpr hx)
    ((Multiset.mem_erase_of_ne sy).mpr hy) px py dx dy
  rw [← Multiset.cons_erase hz, Multiset.sum_cons]
  have := Nat.le_of_dvd pz dz
  omega

/-- Two prime powers first. Even the borderline sum equal to an odd
degree is excluded, because precisely two cycles would have odd sign. -/
lemma no_pair (ha : IsPrimePow a) (hb : IsPrimePow b) (cop : a.Coprime b)
    (bound : n ≤ a+b) (edge : n = a+b → Odd n) :
    Nat.lcm a b ∉ omega (alternatingGroup (Fin n)) := by
  rintro ⟨g,hg⟩
  obtain ⟨x,hx,dx⟩ := cycle_slot ha (show a ∣ orderOf g by rw [hg]; exact Nat.dvd_lcm_left _ _)
  obtain ⟨y,hy,dy⟩ := cycle_slot hb (show b ∣ orderOf g by rw [hg]; exact Nat.dvd_lcm_right _ _)
  have px := two_le_of_mem_cycleType hx
  have py := two_le_of_mem_cycleType hy
  have la := ha.one_lt
  have lb := hb.one_lt
  have size : g.val.cycleType.sum ≤ n := by simpa using g.val.sum_cycleType_le
  by_cases same : x = y
  · subst y
    have h := Nat.le_of_dvd (by omega : 0 < x) (cop.mul_dvd_of_dvd_of_dvd dx dy)
    have l := Multiset.le_sum_of_mem hx
    have ne : a ≠ b := by rintro rfl; exact ha.ne_one ((Nat.coprime_self _).mp cop)
    rcases lt_or_gt_of_ne ne with hlt | hgt <;> nlinarith
  have hy' := (Multiset.mem_erase_of_ne (Ne.symm same)).mpr hy
  let s := (g.val.cycleType.erase x).erase y
  have eq : g.val.cycleType = x ::ₘ y ::ₘ s := by
    unfold s
    rw [Multiset.cons_erase hy', Multiset.cons_erase hx]
  have ax := Nat.le_of_dvd (by omega : 0 < x) dx
  have by' := Nat.le_of_dvd (by omega : 0 < y) dy
  rw [eq, Multiset.sum_cons, Multiset.sum_cons] at size
  have nil : s = 0 := by
    by_contra h
    obtain ⟨t,ht⟩ := Multiset.exists_mem_of_ne_zero h
    have lo := two_le_of_mem_cycleType (Multiset.mem_of_mem_erase
      (Multiset.mem_of_mem_erase ht))
    have := Multiset.le_sum_of_mem ht
    omega
  have sg := mem_alternatingGroup.mp g.property
  rw [sign_of_cycleType,eq,nil] at sg
  simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero,Multiset.card_cons,
    Multiset.card_zero] at sg
  have odd : Odd (x+y+(0+1+1)) := by
    have hh := Nat.odd_iff.mp (edge (by omega))
    rw [Nat.odd_iff]
    omega
  rw [odd.neg_one_pow] at sg
  exact (by decide : (-1 : ℤˣ) ≠ 1) sg

lemma realize {s : Multiset ℕ} (size : s.sum ≤ n) (lo : ∀ t ∈ s, 2 ≤ t)
    (ev : Even (s.sum + s.card)) : s.lcm ∈ omega (alternatingGroup (Fin n)) := by
  obtain ⟨g,hg⟩ := (exists_with_cycleType_iff (Fin n) (m := s)).mpr
    ⟨by simpa using size,lo⟩
  have good : g ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup,sign_of_cycleType,hg,ev.neg_one_pow]
  let u : alternatingGroup (Fin n) := ⟨g,good⟩
  refine ⟨u,?_⟩
  rw [← orderOf_injective _ (alternatingGroup (Fin n)).subtype_injective u]
  change orderOf g = _
  rw [← lcm_cycleType,hg]

lemma odd_cycle (lo : 2 ≤ a) (hi : a ≤ n) (odd : Odd a) :
    a ∈ omega (alternatingGroup (Fin n)) := by
  have h := realize (n := n) (s := {a}) (by simpa using hi) (by simp [lo])
    (by simp only [Multiset.sum_singleton,Multiset.card_singleton]; exact odd.add_odd odd_one)
  simpa using h

lemma odd_cycles (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : a+b ≤ n) (oa : Odd a) (ob : Odd b) :
    Nat.lcm a b ∈ omega (alternatingGroup (Fin n)) := by
  have h := realize (n := n) (s := a ::ₘ {b}) (by simpa using hi) (by simp [ha,hb])
    (by simp only [Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_cons,
      Multiset.card_singleton]; exact (oa.add_odd ob).add (by decide))
  simpa [lcm_eq_nat_lcm] using h

lemma even_cycles (lo : 2 ≤ a) (hi : a+2 ≤ n) (ev : Even a) :
    a ∈ omega (alternatingGroup (Fin n)) := by
  have h := realize (n := n) (s := a ::ₘ {2}) (by simpa using hi) (by simp [lo])
    (by simp only [Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_cons,
      Multiset.card_singleton]; exact (ev.add (by decide)).add (by decide))
  have eq := Nat.lcm_eq_left (even_iff_two_dvd.mp ev)
  simpa [lcm_eq_nat_lcm,eq] using h

lemma separate (ha : IsPrimePow a) (hb : IsPrimePow b) (cop : a.Coprime b)
    (la : n ≤ 2*a+1) (lb : n ≤ 2*b) :
    Nat.lcm a b ∉ omega (alternatingGroup (Fin n)) := by
  apply no_pair ha hb cop (by omega)
  intro eq
  have ne : a ≠ b := by rintro rfl; exact ha.ne_one ((Nat.coprime_self _).mp cop)
  rw [Nat.odd_iff]
  omega

lemma separate_two (ha : IsPrimePow a) (hb : IsPrimePow b) (hc : IsPrimePow c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (lo : n < a+b+c) :
    Nat.lcm a (Nat.lcm b c) ∉ omega (alternatingGroup (Fin n)) := by
  rintro ⟨g,hg⟩
  have da : a ∣ orderOf g := by rw [hg]; exact Nat.dvd_lcm_left _ _
  have dbc : Nat.lcm b c ∣ orderOf g := by rw [hg]; exact Nat.dvd_lcm_right _ _
  exact lo.not_ge (three_slots ha hb hc ab ac bc da
    ((Nat.dvd_lcm_left _ _).trans dbc) ((Nat.dvd_lcm_right _ _).trans dbc))

lemma top_power {p m : ℕ} (hp : Nat.Prime p) (fit : p ≤ m) :
    ∃ a : ℕ, IsPrimePow a ∧ a ≤ m ∧ m < p*a ∧ p ∣ a ∧ ∃ k : ℕ, a = p^k := by
  have hk := Nat.log_pos hp.one_lt fit
  have hi := Nat.lt_pow_succ_log_self hp.one_lt m
  rw [pow_succ'] at hi
  exact ⟨p ^ Nat.log p m, hp.isPrimePow.pow hk.ne',
    Nat.pow_log_le_self _ (by have := hp.two_le; omega),
    hi,dvd_pow_self _ hk.ne',_,rfl⟩

/-- A prime above n/2. In degrees five and six take 5, and for all
larger degrees take a prime distinct from both 3 and 5. -/
lemma large_prime (h : 5 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ n < 2*p ∧ p ≤ n ∧ (7 ≤ n → 5 < p) := by
  by_cases small : n ≤ 6
  · exact ⟨5,by decide,le_rfl,by omega,h,by omega⟩
  by_cases low : n ≤ 9
  · exact ⟨7,by decide,by decide,by omega,by omega,by omega⟩
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  exact ⟨p,hp,by omega,by omega,by omega,by omega⟩

/-- Every alternating group of degree at least five has three maximal
orders. Take a large prime and a power of two. For the third order,
use a power of 3, a power of 5, or both. We only need Bertrand's
postulate, since 1/3 + 1/5 > 1/2. -/
theorem alternating (h : 5 ≤ n) : 3 ≤ (mu (alternatingGroup (Fin n))).ncard := by
  obtain ⟨a,ha,fa,la,da,ka,ea⟩ := top_power Nat.prime_two (show 2 ≤ n-2 by omega)
  obtain ⟨p,hp,lp,large,fp,dist⟩ := large_prime h
  have ma := even_cycles (n := n) ha.one_lt (by omega) (even_iff_two_dvd.mpr da)
  have mp := odd_cycle hp.two_le fp (hp.odd_of_ne_two (by omega))
  have ap : a.Coprime p := by
    rw [ea]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left _
  have gap := separate (n := n) ha hp.isPrimePow ap (by omega) (by omega)
  have finish {k : ℕ} (hk : IsPrimePow k) (mk : k ∈ omega (alternatingGroup (Fin n)))
      (lk : n ≤ 2*k) (ak : a.Coprime k) (pk : p.Coprime k) :
      3 ≤ (mu (alternatingGroup (Fin n))).ncard :=
    three_orders ma mp mk gap (separate ha hk ak (by omega) lk)
      (separate hp.isPrimePow hk pk (by omega) lk)
  obtain ⟨b,hb,fb,lb,_,kb,eb⟩ := top_power (by decide : Nat.Prime 3) (show 3 ≤ n by omega)
  have ob : Odd b := by rw [eb]; exact (by decide : Odd (3 : ℕ)).pow
  have ab : a.Coprime b := by
    rw [ea,eb]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have pb : p.Coprime b := by
    rw [eb]
    exact ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right _
  by_cases big : n ≤ 2*b
  · exact finish hb (odd_cycle hb.one_lt fb ob) big ab pb
  have p5 := dist (by omega)
  obtain ⟨c,hc,fc,lc,_,kc,ec⟩ := top_power (by decide : Nat.Prime 5) h
  have oc : Odd c := by rw [ec]; exact (by decide : Odd (5 : ℕ)).pow
  have ac : a.Coprime c := by
    rw [ea,ec]
    exact ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  have pc : p.Coprime c := by
    rw [ec]
    exact ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right _
  by_cases big' : n ≤ 2*c
  · exact finish hc (odd_cycle hc.one_lt fc oc) big' ac pc
  have bc : b.Coprime c := by
    rw [eb,ec]
    exact ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
  have o := Nat.odd_iff.mp ob
  have o' := Nat.odd_iff.mp oc
  apply three_orders ma mp (odd_cycles hb.one_lt hc.one_lt (by omega) ob oc) gap
  · exact separate_two ha hb hc ab ac bc (by omega)
  · exact separate_two hp.isPrimePow hb hc pb pc bc (by omega)

omit [Finite G] in
lemma alt_iso (h : 5 ≤ n) (e : G ≃* alternatingGroup (Fin n)) : 3 ≤ (mu G).ncard := by
  have eq : omega G = omega (alternatingGroup (Fin n)) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e y,e.orderOf_eq y⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,e.symm.orderOf_eq y⟩
  unfold mu
  rw [eq]
  exact alternating h

end Alternating

/-- Spectrum data for the small exceptions. The four entries in
each row are three element orders and an upper bound on all orders. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) →
    ¬ (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) →
    ¬ (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ Nat.card G ∧ q ∣ Nat.card G ∧ r ∣ Nat.card G ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p*q ∉ omega G ∧ p*r ∉ omega G ∧ q*r ∉ omega G) →
    (∀ x : G, orderOf x ≤ 31) →
    ∃ a b c M : ℕ, (a,b,c,M) ∈
      ([(7,8,15,31), (8,9,15,31), (8,9,13,31), (5,9,12,12), (3,8,13,13),
       (3,8,7,13), (2,15,17,21), (5,12,13,31), (5,8,7,31), (5,24,31,31),
       (7,16,19,31), (7,24,25,31)] : List (ℕ × ℕ × ℕ × ℕ)) ∧
      a ∈ omega G ∧ b ∈ omega G ∧ c ∈ omega G ∧ (∀ x : G, orderOf x ≤ M)

/-- The large exceptions require only the characteristic, two element
orders, and a uniform upper bound. These data are motivated by the
spectra of PSL₃, PSU₃ and PSp₄. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) →
    ¬ (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) →
    ¬ (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ Nat.card G ∧ q ∣ Nat.card G ∧ r ∣ Nat.card G ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p*q ∉ omega G ∧ p*r ∉ omega G ∧ q*r ∉ omega G) →
    (∃ x : G, 31 < orderOf x) →
    ∃ p q d a b : ℕ, p.Prime ∧ p ∣ q ∧ p ∣ Nat.card G ∧ d ≤ 3 ∧ 3*d ≤ 2*p ∧
      a ∈ omega G ∧ b ∈ omega G ∧ d*a+1 = q^2 ∧
      (d*b = q^2+1 ∨ d*b = q^2+q+1 ∨ d*b+q = q^2+1) ∧
      (∀ x : G, orderOf x ≤ q^2+q+1)

lemma small_table (data : ∃ a b c M : ℕ, (a,b,c,M) ∈
      ([(7,8,15,31), (8,9,15,31), (8,9,13,31), (5,9,12,12), (3,8,13,13),
       (3,8,7,13), (2,15,17,21), (5,12,13,31), (5,8,7,31), (5,24,31,31),
       (7,16,19,31), (7,24,25,31)] : List (ℕ × ℕ × ℕ × ℕ)) ∧
      a ∈ omega G ∧ b ∈ omega G ∧ c ∈ omega G ∧ (∀ x : G, orderOf x ≤ M)) :
    3 ≤ (mu G).ncard := by
  obtain ⟨a,b,c,M,row,ha,hb,hc,limit⟩ := data
  have cert : ([(7,8,15,31), (8,9,15,31), (8,9,13,31), (5,9,12,12), (3,8,13,13),
       (3,8,7,13), (2,15,17,21), (5,12,13,31), (5,8,7,31), (5,24,31,31),
       (7,16,19,31), (7,24,25,31)] : List (ℕ × ℕ × ℕ × ℕ)).all (fun t =>
      decide (t.2.2.2 < Nat.lcm t.1 t.2.1 ∧ t.2.2.2 < Nat.lcm t.1 t.2.2.1 ∧
        t.2.2.2 < Nat.lcm t.2.1 t.2.2.1)) = true := by decide +kernel
  have h : M < Nat.lcm a b ∧ M < Nat.lcm a c ∧ M < Nat.lcm b c :=
    of_decide_eq_true (List.all_eq_true.mp cert (a,b,c,M) row)
  exact cap ha hb hc limit h.1 h.2.1 h.2.2

theorem spectrum_cases (h₁ : H1) (h₂ : H2) (hs : IsSimpleGroup G)
    (na : ∃ a b : G, a * b ≠ b * a) : 3 ≤ (mu G).ncard := by
  by_cases alt : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))
  · obtain ⟨n,hn,⟨e⟩⟩ := alt
    exact alt_iso hn e
  by_cases indep : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ Nat.card G ∧ q ∣ Nat.card G ∧ r ∣ Nat.card G ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p*q ∉ omega G ∧ p*r ∉ omega G ∧ q*r ∉ omega G
  · exact prime_triple indep
  by_cases small : ∀ x : G, orderOf x ≤ 31
  · exact small_table (h₁ G hs na alt indep small)
  push Not at small
  obtain ⟨p,q,d,a,b,hp,dv,card,ld,ratio,ha,hb,left,right,limit⟩ := h₂ G hs na alt indep small
  obtain ⟨x,hx⟩ := small
  have lo : 6 ≤ q := by
    by_contra! h
    have := Nat.pow_le_pow_left (show q ≤ 5 by omega) 2
    have := limit x
    omega
  exact quadratic_orders lo hp dv card ld ratio ha hb left right limit

theorem main : H1 → H2 → OMA.R_mo_278200_R1.H2 := by
  intro h₁ h₂ G _ _ hs na _ _ _
  exact spectrum_cases h₁ h₂ hs na

end OMA.R_mo_278200_R1_H2_R2
