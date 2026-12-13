import OMAReductions.R_mo_325358_R1
import Mathlib

/-!
# An abelian maximal subgroup, Baer coordinates and central descent for Sun's question
Reduction mo-325358.R1.H1.R1 of step mo-325358.R1.H1
Credit: @Aranduil. Source: Zhi-Wei Sun, https://mathoverflow.net/questions/325358.

The character argument follows the approach of Lettl and Sun (Acta Arith.
131 (2008), 341–350). We give the integral Fourier calculation, including
a two-stage version for a cover constrained only on selected fibers.
The Baer law treats nilpotency class at most two. The power-coordinate lift
treats a group of arbitrary class with an abelian maximal subgroup.
Filling D reduces to the point problem. Projecting across a central subgroup
of order p saves p−1 cosets whenever at most p competitors meet that subgroup.
Only the residual dense point covers are handed to the two hypotheses.
See also the parent reduction by @UlteriorAI for restriction to subgroups.
-/

open Finset

noncomputable section
namespace OMA.R_mo_325358_R1_H1_R1


variable {p m : ℕ}

/-- A nontrivial p-power root has (1−z)^(p−1) dividing p in the
algebraic integers. No choice of a common cyclotomic field is needed. -/
lemma factor (hp : p.Prime) {z : ℂ} (nz : z ≠ 1) (eq : z^(p^m) = 1) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (p : ℂ) = (1-z)^(p-1)*c := by
  obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one eq)
  have hz := IsPrimitiveRoot.orderOf z
  rw [e] at hz
  have int := hz.isIntegral (pow_pos hp.pos _)
  cases j with
  | zero => exact (nz (by simpa using hz.pow_eq_one)).elim
  | succ j =>
    have root : IsPrimitiveRoot (z^(p^j)) p := by
      have h := hz.pow_of_dvd (pow_ne_zero j hp.ne_zero) (pow_dvd_pow p (Nat.le_succ j))
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at h
      exact h
    let w (i : ℕ) := ∑ t ∈ range (p^j*(i+1)), z^t
    refine ⟨∏ i ∈ range (p-1), w i,IsIntegral.prod _ (fun i _ =>
      IsIntegral.sum _ (fun t _ => int.pow t)),?_⟩
    have he : p-1+1=p := Nat.sub_add_cancel hp.pos
    have r : IsPrimitiveRoot (z^(p^j)) (p-1+1) := he.symm ▸ root
    have val := r.prod_one_sub_pow_eq_order
    rw [← Nat.cast_succ,Nat.succ_eq_add_one, he] at val
    calc
      (p : ℂ) = ∏ i ∈ range (p-1), (1 - (z^(p^j))^(i+1)) := val.symm
      _ = ∏ i ∈ range (p-1), (1-z)*w i := by
        apply prod_congr rfl
        intro i _
        unfold w
        rw [← pow_mul,mul_neg_geom_sum]
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

lemma integral_quotient {a b : ℕ} (hb : 0 < b) {c : ℂ}
    (hc : IsIntegral ℤ c) (e : (a : ℂ) = (b : ℂ)*c) : b ∣ a := by
  have eb : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have eq : algebraMap ℚ ℂ ((a : ℚ)/b) = c := by
    rw [map_div₀,map_natCast,map_natCast,div_eq_iff eb,mul_comm c,e]
  have rat : IsIntegral ℤ ((a : ℚ)/b) :=
    IsIntegral.tower_bot (algebraMap ℚ ℂ).injective (by rw [eq]; exact hc)
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  have h : (i : ℚ) = (a : ℚ)/b := by simpa using hi
  rw [eq_div_iff (show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne')] at h
  have ev : (a : ℤ) = (b : ℤ)*i := by rw [mul_comm]; exact_mod_cast h.symm
  exact Int.natCast_dvd_natCast.mp ⟨i,ev⟩

section Fourier

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- A product of linear factors in characters, twisted by another
character, has algebraically integral mean. -/
lemma integral_mean {I : Type} (s : Finset I) (χ : I → AddChar A ℂ) (c : I → ℂ)
    (hc : ∀ i, IsIntegral ℤ (c i)) (ψ : AddChar A ℂ) :
    IsIntegral ℤ ((∑ x : A, (∏ i ∈ s, (1-c i*χ i x))*ψ x) / Fintype.card A) := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty =>
    simp only [prod_empty,one_mul,AddChar.sum_eq_ite]
    split
    · rw [div_self (by exact_mod_cast (Fintype.card_pos (α := A)).ne')]
      exact isIntegral_one
    rw [zero_div]
    exact isIntegral_zero
  | @insert i s hi ih =>
    convert (ih ψ).sub ((hc i).mul (ih (χ i + ψ))) using 1 <;> try rfl
    rw [← mul_div_assoc,← sub_div, mul_sum, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [prod_insert hi,AddChar.add_apply]
    ring

lemma integral_orbits (H : AddSubgroup (AddChar A ℂ)) (f : AddChar A ℂ → ℂ)
    (hf : ∀ x, IsIntegral ℤ (f x))
    (inv : ∀ x, ∀ y ∈ H, f (x+y) = f x) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ ∑ x, f x = (Nat.card H : ℂ)*z := by
  classical
  let X := AddChar A ℂ
  let Q := X ⧸ H
  let repr : Q → X := Quotient.out
  let π : X →+ Q := QuotientAddGroup.mk' H
  have rep (q : Q) : π (repr q) = q := Quotient.out_eq' q
  let u : X ≃ Q × H :=
    { toFun := fun x => ⟨π x,⟨x - repr (π x), (QuotientAddGroup.eq_zero_iff _).mp (by
        change π (x - repr (π x)) = 0
        rw [map_sub,rep,sub_self])⟩⟩
      invFun := fun y => repr y.1 + y.2.val
      left_inv := fun x => by change repr (π x) + (x - repr (π x)) = x; abel
      right_inv := by
        rintro ⟨q,y⟩
        have eq : π (repr q + y.val) = q := by
          have z : π y.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr y.property
          rw [map_add,rep,z,add_zero]
        apply Prod.ext eq
        apply Subtype.ext
        change repr q + y.val - repr (π (repr q + y.val)) = y.val
        rw [eq]
        abel }
  have val (q : Q) (y : H) : u.symm (q,y) = repr q + y.val := rfl
  refine ⟨∑ q : Q, f (repr q),IsIntegral.sum _ (fun q _ => hf _),?_⟩
  rw [← u.symm.sum_comp,Fintype.sum_prod_type,Nat.card_eq_fintype_card,mul_sum]
  apply sum_congr rfl
  intro q _
  simp only [val, fun y : H => inv (repr q) y y.property,sum_const,card_univ,nsmul_eq_mul]

lemma fourier_division (D : AddSubgroup A) (P : A → ℂ) (van : ∀ x ∉ D, P x = 0)
    (integral : ∀ ψ : AddChar A ℂ, IsIntegral ℤ ((∑ x, P x * ψ x) / Fintype.card A)) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ P 0 = (D.index : ℂ)*z := by
  classical
  let emb : AddChar (A ⧸ D) ℂ →+ AddChar A ℂ :=
    { toFun := fun ψ => ψ.compAddMonoidHom (QuotientAddGroup.mk' D)
      map_zero' := by ext; rfl
      map_add' := by intros; ext; rfl }
  have inj : Function.Injective emb := AddChar.compAddMonoidHom_injective_left _
    (QuotientAddGroup.mk'_surjective D)
  have card : Nat.card emb.range = D.index := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv,D.index_eq_card]
    simp only [Nat.card_eq_fintype_card,AddChar.card_eq]
  let f (ψ : AddChar A ℂ) := (∑ x, P x * ψ x) / Fintype.card A
  have invariant (φ : AddChar A ℂ) (ψ : AddChar A ℂ) (hψ : ψ ∈ emb.range) :
      f (φ+ψ) = f φ := by
    obtain ⟨χ,rfl⟩ := hψ
    unfold f
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ D
    · rw [AddChar.add_apply]
      have eq : emb χ x = 1 := by
        change χ (QuotientAddGroup.mk' D x) = 1
        rw [QuotientAddGroup.mk'_apply,(QuotientAddGroup.eq_zero_iff x).mpr hx,χ.map_zero_eq_one]
      rw [eq,mul_one]
    rw [van x hx,zero_mul,zero_mul]
  obtain ⟨z,hz,v⟩ := integral_orbits emb.range f integral invariant
  rw [card] at v
  refine ⟨z,hz,?_⟩
  rw [← v]
  unfold f
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum,AddChar.sum_apply_eq_ite,mul_ite,mul_zero]
  rw [sum_ite_eq',if_pos (mem_univ _),mul_div_cancel_right₀ _ (by
    exact_mod_cast (Fintype.card_pos (α := A)).ne')]

end Fourier

section Pgroup

variable {A : Type} [AddCommGroup A] [Finite A] {I : Type} [Fintype I] {e : ℕ}

lemma character_avoid (K : AddSubgroup A) (a : A) (ha : a ∉ K) :
    ∃ (ψ : AddChar A ℂ), ψ a ≠ 1 ∧ ∀ x, x - a ∈ K → ψ a * ψ (-x) = 1 := by
  have diff : (a : A ⧸ K) ≠ 0 := fun h => ha ((QuotientAddGroup.eq_zero_iff a).mp h)
  obtain ⟨χ,ne⟩ := AddChar.exists_apply_ne_zero.mpr diff
  let ψ := χ.compAddMonoidHom (QuotientAddGroup.mk' K)
  refine ⟨ψ,ne,fun x hx => ?_⟩
  have l : a + -x ∈ K := by simpa [sub_eq_add_neg,add_comm] using K.neg_mem hx
  rw [← ψ.map_add_eq_mul]
  change χ (QuotientAddGroup.mk' K (a + -x)) = 1
  rw [QuotientAddGroup.mk'_apply,(QuotientAddGroup.eq_zero_iff _).mpr l,χ.map_zero_eq_one]

lemma count_factors (hp : p.Prime) (c : I → ℂ) (hc : ∀ i, c i ≠ 1)
    (eq : ∀ i, c i^(p^m) = 1)
    (div : ∃ z : ℂ, IsIntegral ℤ z ∧ (∏ i, (1-c i)) = (↑p : ℂ)^e*z) :
    e*(p-1) ≤ Fintype.card I := by
  classical
  choose d hd ed using fun i => factor hp (hc i) (eq i)
  obtain ⟨z,hz,ez⟩ := div
  apply (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
  apply integral_quotient (pow_pos hp.pos _) ((hz.pow (p-1)).mul (IsIntegral.prod d
    (s := univ) (fun i _ => hd i)))
  push_cast
  calc
    _ = ∏ _ : I, (p : ℂ) := by simp
    _ = ∏ i : I, (1-c i)^(p-1)*d i := by exact prod_congr rfl (fun i _ => ed i)
    _ = _ := by rw [prod_mul_distrib,prod_pow,ez,mul_pow,pow_mul];ring

/-- The abelian p-group estimate with a distinguished subgroup. -/
theorem abelian_bound (hp : p.Prime) (size : Nat.card A = p^m)
    (D : AddSubgroup A) (index : D.index = p^e)
    (a : I → A) (K : I → AddSubgroup A) (avoid : ∀ i, a i ∉ K i)
    (cover : ∀ x ∉ D, ∃ i, x - a i ∈ K i) :
    e*(p-1) ≤ Fintype.card I := by
  classical
  let _ := Fintype.ofFinite A
  choose χ ne agree using fun i => character_avoid (K i) (a i) (avoid i)
  let c (i : I) := χ i (a i)
  have roots (i : I) : c i^(p^m) = 1 := by
    unfold c
    rw [← size,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero',AddChar.map_zero_eq_one]
  have ints (i : I) : IsIntegral ℤ (c i) :=
    IsIntegral.of_pow (pow_pos hp.pos m) (by rw [roots];exact isIntegral_one)
  let ξ (i : I) : AddChar A ℂ := (χ i).compAddMonoidHom negAddMonoidHom
  let P (x : A) := ∏ i, (1-c i*ξ i x)
  have van (x : A) (h : x ∉ D) : P x = 0 := by
    obtain ⟨i,hi⟩ := cover x h
    exact prod_eq_zero (mem_univ i) (sub_eq_zero.mpr (agree i x hi).symm)
  obtain ⟨z,hz,ev⟩ := fourier_division D P van (integral_mean univ ξ c ints)
  apply count_factors hp c ne roots
  exact ⟨z,hz,by simpa only [P,AddChar.map_zero_eq_one,mul_one,index,Nat.cast_pow] using ev⟩
end Pgroup

section Baer

variable {G : Type} [Group G]

/- A convenient form of the class-two law. Inner automorphisms commute.
We exhibit a new additive law on the same underlying set, with the same
subgroups and with all left cosets becoming affine cosets. -/
set_option maxHeartbeats 1000000 in
lemma baer_law (inner : ∀ x y : G, Commute (MulAut.conj x) (MulAut.conj y))
    (k : ℕ) (root : ∀ x : G, x^k*x^k = x) :
    ∃ ag : AddCommGroup G, let _ := ag
      (0 : G) = 1 ∧ (∀ x : G, -x = x⁻¹) ∧ (∀ x y : G, x+y = x^k*y*x^k) := by
  let op (x y : G) := x^k*y*x^k
  let φ (x : G) := (MulAut.conj (x^k))⁻¹
  have alt (x y : G) : op x y = x * φ x y := by
    unfold op φ
    rw [MulAut.conj_inv_apply]
    conv => rhs; lhs; rw [← root x]
    group
  have comp (x y : G) : φ (op x y) = φ x * φ y := by
    have e : MulAut.conj (op x y) = MulAut.conj x * MulAut.conj y := by
      unfold op
      rw [map_mul,map_mul,mul_assoc,(inner y (x^k)).eq,← mul_assoc,← map_mul,root]
    unfold φ
    rw [map_pow,e,(inner x y).mul_pow,← map_pow,← map_pow,mul_inv_rev,
      (inner (y^k) (x^k)).inv_left.inv_right.eq]
  have assoc (x y z : G) : op (op x y) z = op x (op y z) := by
    rw [alt (op x y),comp,alt,alt,alt,map_mul,mul_assoc]
    rfl
  have comm (x y : G) : op x y = op y x := by
    have exchange (a b : G) : a*b*(b*a) = b*a*(a*b) := by
      have e : MulAut.conj (a*b) = MulAut.conj (b*a) := by
        rw [map_mul,map_mul,(inner a b).eq]
      have c : MulAut.conj (a*b) (b*a) = b*a := by
        rw [e,MulAut.conj_apply]
        group
      rw [MulAut.conj_apply] at c
      exact mul_inv_eq_iff_eq_mul.mp c
    have c := exchange (x^k) (y^k)
    rwa [mul_assoc (x^k),← mul_assoc (y^k) (y^k),root,
      mul_assoc (y^k),← mul_assoc (x^k) (x^k),root,
      ← mul_assoc,← mul_assoc] at c
  have zero (x : G) : op 1 x = x := by simp [op]
  have cancel (x : G) : op x⁻¹ x = 1 := by
    unfold op
    conv => lhs; lhs; rhs; rw [← root x]
    rw [inv_pow]
    group
  let _ : Add G := ⟨op⟩
  let _ : Zero G := ⟨1⟩
  let _ : Neg G := ⟨Inv.inv⟩
  let ag := AddGroup.ofLeftAxioms (G := G) assoc zero cancel
  let law : AddCommGroup G := { ag with add_comm := comm }
  exact ⟨law,rfl,fun _ => rfl,fun _ _ => rfl⟩

set_option maxHeartbeats 1500000 in
theorem class_two [Finite G] (hp : p.Prime) (odd : Odd p)
    (hg : IsPGroup p G) (inner : ∀ x y : G, Commute (MulAut.conj x) (MulAut.conj y))
    (D : Subgroup G) {e : ℕ} (idx : D.index = p^e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i) (cover : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e*(p-1) ≤ Fintype.card I := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,sz⟩ := hg.exists_card_eq
  obtain ⟨r,hr⟩ := (odd.pow : Odd (p^m))
  let k := r+1
  have root (x : G) : x^k*x^k = x := by
    rw [← pow_add,show k+k=Nat.card G+1 by unfold k; omega,pow_succ,pow_card_eq_one',one_mul]
  obtain ⟨ag,zero,neg,add⟩ := baer_law inner k root
  let _ : AddCommGroup G := ag
  let sub (H : Subgroup G) : AddSubgroup G :=
    { carrier := H
      zero_mem' := by rw [zero]; exact H.one_mem
      neg_mem' := fun {x} hx => by rw [neg]; exact H.inv_mem hx
      add_mem' := fun {x y} hx hy => by
        rw [add]
        exact H.mul_mem (H.mul_mem (H.pow_mem hx _) hy) (H.pow_mem hx _) }
  have same : (sub D).index = p^e := by
    rw [← idx]
    apply Nat.mul_right_cancel (Nat.card_pos (α := D))
    exact (sub D).index_mul_card.trans D.index_mul_card.symm
  let T (i : I) := MulAut.conj ((a i)^k)⁻¹
  let H (i : I) := (K i).comap (T i).toMonoidHom
  apply abelian_bound hp sz (sub D) same a (fun i => sub (H i))
  · intro i h
    change T i (a i) ∈ K i at h
    have eq : T i (a i) = a i := by
      unfold T
      rw [MulAut.conj_apply, ((Commute.refl (a i)).pow_left k).inv_left.eq]
      group
    rw [eq] at h
    exact avoid i ((K i).inv_mem h)
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  refine ⟨i,?_⟩
  change T i (x - a i) ∈ K i
  have eq : x = a i * T i (x - a i) := by
    have start (y : G) : a i + y = a i * T i y := by
      rw [add]
      unfold T
      rw [MulAut.conj_apply]
      conv => rhs; lhs;rw [← root (a i)]
      group
    rw [← start,add_comm,sub_add_cancel]
  rwa [← mul_left_cancel (show (a i) * ((a i)⁻¹*x) = a i*T i (x-a i)
        from (mul_inv_cancel_left _ _).trans eq)]

end Baer

section Flag

variable {T A I : Type} [AddCommGroup T] [AddCommGroup A] [Fintype I]

lemma double_division [Fintype T] [Fintype A]
    (B : AddSubgroup T) (D : AddSubgroup A) (P : T × A → ℂ)
    (ht : ∀ t ∉ B, ∀ x, P (t,x) = 0)
    (ha : ∀ x ∉ D, P (0,x) = 0)
    (integral : ∀ ψ : AddChar (T × A) ℂ,
      IsIntegral ℤ ((∑ z, P z * ψ z) / Fintype.card (T × A))) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ P 0 = (B.index * D.index : ℕ) * z := by
  classical
  have pos : (B.index : ℂ) ≠ 0 := by
    rw [B.index_eq_card]
    exact_mod_cast (Nat.card_pos (α := T ⧸ B)).ne'
  let f (x : A) := P (0,x) / B.index
  have zD : ∀ x ∉ D, f x = 0 := fun x h => by simp [f,ha x h]
  have intD (ψ : AddChar A ℂ) :
      IsIntegral ℤ ((∑ x, f x * ψ x) / Fintype.card A) := by
    let Q (t : T) := (∑ x, P (t,x)*ψ x) / Fintype.card A
    have zB (t : T) (h : t ∉ B) : Q t = 0 := by simp [Q,ht t h]
    have intB (χ : AddChar T ℂ) :
        IsIntegral ℤ ((∑ t, Q t * χ t)/Fintype.card T) := by
      let θ : AddChar (T × A) ℂ :=
        χ.compAddMonoidHom (AddMonoidHom.fst T A) + ψ.compAddMonoidHom (AddMonoidHom.snd T A)
      have eq : (∑ t, Q t * χ t)/Fintype.card T =
          (∑ z, P z*θ z)/Fintype.card (T × A) := by
        rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
        unfold Q
        simp_rw [div_mul_eq_mul_div,← sum_div,div_div]
        rw [mul_comm (Fintype.card A : ℂ)]
        congr 1
        apply sum_congr rfl
        intro t _
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        change P (t,x)*ψ x*χ t = P (t,x)*(χ t*ψ x)
        ring
      rw [eq]
      exact integral θ
    obtain ⟨w,hw,eq⟩ := fourier_division B Q zB intB
    have e : (∑ x, f x*ψ x)/Fintype.card A = w := by
      unfold f
      simp_rw [div_mul_eq_mul_div,← sum_div]
      rw [div_right_comm]
      change Q 0 / B.index = w
      exact (div_eq_iff pos).mpr (eq.trans (mul_comm _ _))
    exact e.symm ▸ hw
  obtain ⟨z,hz,eq⟩ := fourier_division D f zD intD
  refine ⟨z,hz,?_⟩
  have e := (div_eq_iff pos).mp eq
  rw [Nat.cast_mul]
  change P (0,0) = _
  rw [e]; ring

/-- Cover all the fibers outside B, plus the single fiber above zero
except for D. Other fibers over B need no constraints. -/
theorem flag_bound [Finite T] [Finite A] (hp : p.Prime) {e : ℕ}
    (size : Nat.card (T × A) = p^m)
    (B : AddSubgroup T) (D : AddSubgroup A) (index : B.index * D.index = p^e)
    (a : I → T × A) (K : I → AddSubgroup (T × A)) (avoid : ∀ i, a i ∉ K i)
    (full : ∀ t ∉ B, ∀ x : A, ∃ i, (t,x) - a i ∈ K i)
    (base : ∀ x ∉ D, ∃ i, (0,x) - a i ∈ K i) :
    e*(p-1) ≤ Fintype.card I := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite T
  choose χ ne agree using fun i => character_avoid (K i) (a i) (avoid i)
  let c (i : I) := χ i (a i)
  have roots (i : I) : c i^(p^m) = 1 := by
    unfold c
    rw [← size,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero',AddChar.map_zero_eq_one]
  have ints (i : I) : IsIntegral ℤ (c i) :=
    IsIntegral.of_pow (pow_pos hp.pos m) (by rw [roots];exact isIntegral_one)
  let ξ (i : I) : AddChar (T × A) ℂ := (χ i).compAddMonoidHom negAddMonoidHom
  let P (x : T × A) := ∏ i, (1-c i*ξ i x)
  have van (x : T × A) (h : ∃ i, x - a i ∈ K i) : P x = 0 := by
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (sub_eq_zero.mpr (agree i x hi).symm)
  obtain ⟨z,hz,ev⟩ := double_division B D P
    (fun t h x => van _ (full t h x)) (fun x h => van _ (base x h)) (integral_mean univ ξ c ints)
  apply count_factors hp c ne roots
  exact ⟨z,hz,by simpa only [P,AddChar.map_zero_eq_one,mul_one,index,Nat.cast_pow] using ev⟩

end Flag

section Lift

variable {G : Type} [Group G] {K M D : Subgroup G}

/-- Any coset missing the identity enlarges to one whose representative
normalizes the subgroup. -/
lemma saturate [Finite G] (hp : p.Prime) (hg : IsPGroup p G) (a : G) (ha : a ∉ K) :
    ∃ H : Subgroup G, K ≤ H ∧ a ∉ H ∧ a ∈ Subgroup.normalizer H ∧
      ∀ L : Subgroup G, H < L → a ∈ L := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := hg.isNilpotent
  obtain ⟨H,le,out,mx⟩ := (Set.toFinite {H : Subgroup G | a ∉ H}).exists_le_maximal (a := K) ha
  have ne : H ≠ ⊤ := fun e => out (e.symm ▸ Subgroup.mem_top a)
  refine ⟨H,le,out,?_,?_⟩
  · by_contra miss
    have lt : H < Subgroup.normalizer H := Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr ne)
    exact lt.not_ge (mx miss lt.le)
  intro L h
  by_contra hn
  exact h.not_ge (mx hn h.le)

lemma coset_pow (H : Subgroup G) {a x : G} (n : ℕ) (norm : a ∈ Subgroup.normalizer H)
    (hx : a⁻¹*x ∈ H) : (a^n)⁻¹*x^n ∈ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := H.mul_mem ((Subgroup.mem_normalizer_iff''.mp norm _).mp ih) hx
    rw [pow_succ,pow_succ x]
    convert h using 1
    group

lemma scalar_hom {F : Type} [Group F] {N : ℕ} [NeZero N] (b : F) (z : b^N = 1) :
    ∃ f : ZMod N →+ Additive F, ∀ t, (f t).toMul = b^t.val := by
  let f : ZMod N →+ Additive F :=
    { toFun := fun t => Additive.ofMul (b^t.val)
      map_zero' := by change Additive.ofMul (b^(0 : ZMod N).val) = 0; simp
      map_add' := by
        intro x y
        change Additive.ofMul (b^(x+y).val) = Additive.ofMul (b^x.val*b^y.val)
        rw [ZMod.val_add,← pow_add,← pow_eq_pow_mod _ z] }
  exact ⟨f,fun _ => rfl⟩

lemma prime_layer (hp : p.Prime) (im : M.index = p) :
    IsCoatom M := by
  refine ⟨fun h => hp.ne_one (im.symm.trans (Subgroup.index_eq_one.mpr h)),?_⟩
  intro H lt
  have f := (Subgroup.relIndex_mul_index lt.le).trans im
  rcases (Nat.dvd_prime hp).mp (show H.index ∣ p from ⟨_,f.symm.trans (mul_comm ..)⟩) with one|eq
  · exact Subgroup.index_eq_one.mp one
  rw [eq] at f
  have e : M.relIndex H = 1 := Nat.mul_right_cancel hp.pos (f.trans (one_mul _).symm)
  exact (lt.not_ge (Subgroup.relIndex_eq_one.mp e)).elim

lemma top_image [M.Normal] (hp : p.Prime) (im : M.index = p)
    (hK : ¬ K ≤ M) : K.map (QuotientGroup.mk' M) = ⊤ := by
  have sz : Nat.card (G ⧸ M) = p := M.index_eq_card.symm.trans im
  let _ : Fact (Nat.card (G ⧸ M)).Prime := ⟨sz.symm ▸ hp⟩
  rcases (K.map (QuotientGroup.mk' M)).eq_bot_or_eq_top_of_prime_card with bot|top
  · refine (hK ?_).elim
    intro x hx
    have e : QuotientGroup.mk' M x ∈ K.map (QuotientGroup.mk' M) :=
      Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    rw [bot,Subgroup.mem_bot,QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at e
    exact e
  exact top

lemma crossing [M.Normal] (hp : p.Prime) (im : M.index = p)
    (hK : ¬ K ≤ M) (g : G) : ∃ b : M, b.val * g ∈ K := by
  have h : QuotientGroup.mk' M g ∈ K.map (QuotientGroup.mk' M) := by
    rw [top_image hp im hK]; trivial
  obtain ⟨u,hu,eq⟩ := Subgroup.mem_map.mp h
  have bu : u*g⁻¹ ∈ M := by
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,eq,mul_inv_cancel]
  exact ⟨⟨u*g⁻¹,bu⟩,by change u*g⁻¹*g ∈ K; simpa using hu⟩

lemma coordinate [Finite G] [NeZero (Nat.card G)] [M.Normal] (hp : p.Prime) (im : M.index = p)
    {g : G} (ng : g ∉ M) :
    ∃ V : ZMod (Nat.card G) →+ Additive (G ⧸ M), V.ker.index = p ∧ Function.Surjective V ∧
      ∀ t, (V t).toMul = QuotientGroup.mk' M g ^ t.val := by
  let π := QuotientGroup.mk' M
  have sz : Nat.card (Additive (G ⧸ M)) = p := M.index_eq_card.symm.trans im
  let _ : Fact (Nat.card (Additive (G ⧸ M))).Prime := ⟨sz.symm ▸ hp⟩
  let _ : Fact (1 < Nat.card G) := ⟨hp.one_lt.trans_le (im ▸ Nat.le_of_dvd Nat.card_pos M.index_dvd_card)⟩
  obtain ⟨V,hV⟩ := scalar_hom (π g) (show (π g)^Nat.card G = 1 by
    rw [← map_pow,pow_card_eq_one',map_one])
  refine ⟨V,?_⟩
  rcases V.range.eq_bot_or_eq_top_of_prime_card with bot|top
  · have h : V 1 ∈ V.range := ⟨1,rfl⟩
    rw [bot,AddSubgroup.mem_bot] at h
    have e := hV 1
    rw [h,ZMod.val_one,pow_one] at e
    exact (ng (QuotientGroup.eq_one_iff _ |>.mp e.symm)).elim
  exact ⟨by rw [AddSubgroup.index_ker,top,AddSubgroup.card_top,sz],
    AddMonoidHom.range_eq_top.mp top,hV⟩

lemma invpower [Finite G] [M.Normal] (hp : p.Prime) (hg : IsPGroup p G) (im : M.index = p)
    (g : G) {t : ZMod (Nat.card G)} (nz : QuotientGroup.mk' M g ^ t.val ≠ 1)
    (x : G) : (x^t.val)^(t⁻¹).val = x := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,sz⟩ := hg.exists_card_eq
  have nd : ¬ p ∣ t.val := by
    rintro ⟨k,hk⟩
    apply nz
    rw [hk,← im,M.index_eq_card,pow_mul,pow_card_eq_one',one_pow]
  have co : t.val.Coprime (Nat.card G) := by
    conv => rhs; rw [sz]
    exact (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right _
  rw [← pow_mul,pow_eq_pow_mod _ (pow_card_eq_one' (x := x)),
    ← ZMod.val_mul,ZMod.mul_inv_eq_gcd,co.gcd_eq_one,Nat.cast_one,ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ (pow_card_eq_one' (x := x)),pow_one]

lemma inverse_coordinate {t : ZMod (Nat.card G)}
    (rev : ∀ x : G, (x^t.val)^(t⁻¹).val = x) (x : M) :
    (x^(t⁻¹).val)^t.val = x := by
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_pow,← pow_mul,mul_comm,pow_mul,rev]

lemma inner_hit (comm : ∀ u v : M, Commute u v)
    {t : ZMod (Nat.card G)} (rev : ∀ x : G, (x^t.val)^(t⁻¹).val = x)
    {g : G} {u x b : M} (norm : u.val ∈ Subgroup.normalizer K)
    (line : (∃ d : M, d.val*g ∈ K) → b.val*g ∈ K)
    (hit : u.val⁻¹ * (↑(x^(t⁻¹).val) * g)^t.val ∈ K) :
    (x * (b^t.val)⁻¹ * u⁻¹) ∈ K.subgroupOf M := by
  have h := coset_pow K (t⁻¹).val norm hit
  rw [rev,← mul_assoc] at h
  have hb := line ⟨(u^(t⁻¹).val)⁻¹*x^(t⁻¹).val,by simpa only
      [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_pow] using h⟩
  have hm : (u^(t⁻¹).val)⁻¹*x^(t⁻¹).val*b⁻¹ ∈ K.subgroupOf M := by
    have d := K.mul_mem h (K.inv_mem hb)
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at d
    simpa only [Subgroup.mem_subgroupOf,Subgroup.coe_mul,Subgroup.coe_inv,
      Subgroup.coe_pow] using d
  have s := (K.subgroupOf M).pow_mem hm t.val
  rw [(comm _ _).mul_pow,(comm _ _).mul_pow,inv_pow,inv_pow,
    inverse_coordinate rev,inverse_coordinate rev,mul_assoc,(comm _ _).eq] at s
  exact s

variable [Finite G] [NeZero (Nat.card G)] [M.Normal]

set_option maxHeartbeats 900000 in
lemma take_line (hp : p.Prime) (hg : IsPGroup p G) (im : M.index = p)
    (comm : ∀ u v : M, Commute u v)
    (g : G) (V : ZMod (Nat.card G) →+ Additive (G ⧸ M))
    (onto : Function.Surjective V) (hV : ∀ t, (V t).toMul = QuotientGroup.mk' M g ^ t.val)
    (a : G) (ha : a ∉ K) (norm : a ∈ Subgroup.normalizer K) :
    ∃ (d : ZMod (Nat.card G) × Additive M)
      (L : AddSubgroup (ZMod (Nat.card G) × Additive M)), d ∉ L ∧
      (∀ (t : ZMod (Nat.card G)), t ∉ V.ker → ∀ x : Additive M,
        a⁻¹ * (↑(x.toMul^(t⁻¹).val) * g)^t.val ∈ K → (t,x)-d ∈ L) ∧
      (∀ x : Additive M, a⁻¹ * x.toMul.val ∈ K → (0,x)-d ∈ L) := by
  classical
  let T := ZMod (Nat.card G)
  let A := Additive M
  let π := QuotientGroup.mk' M
  by_cases meet : ∃ u : M, a⁻¹*u.val ∈ K
  · obtain ⟨u,hu⟩ := meet
    have nu : u.val ∈ Subgroup.normalizer K := by
      simpa only [mul_inv_cancel_left] using (Subgroup.normalizer (K : Set G)).mul_mem norm
        (Subgroup.le_normalizer hu)
    have mv (y : G) (hy : a⁻¹*y ∈ K) : u.val⁻¹*y ∈ K := by
      simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
        using K.mul_mem (K.inv_mem hu) hy
    obtain ⟨b,hb⟩ : ∃ b : M, (∃ d : M, d.val*g ∈ K) → b.val*g ∈ K := by
      by_cases hw : ∃ d : M, d.val*g ∈ K
      · exact ⟨hw.choose, fun _ => hw.choose_spec⟩
      exact ⟨1,fun h => (hw h).elim⟩
    obtain ⟨W,hW⟩ := scalar_hom b (N := Nat.card G) (by
      apply Subtype.ext;rw [Subgroup.coe_pow,pow_card_eq_one'];rfl)
    let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := fun x y => (comm x y).eq }
    let f : T × A →+ A := AddMonoidHom.snd T A - W.comp (AddMonoidHom.fst T A)
    let U := Subgroup.toAddSubgroup (K.subgroupOf M)
    have mem (t : T) (x : A) :
        (t,x)-(0,Additive.ofMul u) ∈ U.comap f ↔
        x.toMul * (b^t.val)⁻¹ * u⁻¹ ∈ K.subgroupOf M := by
      rw [AddSubgroup.mem_comap,map_sub]
      change (x - W t) - (Additive.ofMul u - W 0) ∈ U ↔ _
      rw [map_zero,sub_zero,sub_eq_add_neg,sub_eq_add_neg]
      change x.toMul * (W t).toMul⁻¹ * u⁻¹ ∈ K.subgroupOf M ↔ _
      rw [hW]
    refine ⟨(0,Additive.ofMul u),U.comap f,?_,?_,?_⟩
    · intro hd
      change Additive.ofMul u - W 0 ∈ U at hd
      rw [map_zero,sub_zero] at hd
      change u.val ∈ K at hd
      exact ha (by simpa using K.mul_mem hd (K.inv_mem hu))
    · intro t ht x hit
      have nz : π g^t.val ≠ 1 := by rw [← hV];exact ht
      exact (mem t x).mpr (inner_hit comm (invpower hp hg im g nz) nu hb (mv _ hit))
    intro x h
    apply (mem 0 x).mpr
    rw [ZMod.val_zero,pow_zero,inv_one,mul_one,(comm _ _).eq]
    exact mv _ h
  have sub : K ≤ M := by
    by_contra n
    obtain ⟨d,hd⟩ := crossing hp im n a
    exact meet ⟨d⁻¹, by simpa only [mul_inv_rev,Subgroup.coe_inv] using K.inv_mem hd⟩
  have na : π a ≠ 1 := fun e => meet ⟨⟨a,(QuotientGroup.eq_one_iff _).mp e⟩,by simp⟩
  let f : T × A →+ Additive (G ⧸ M) := V.comp (AddMonoidHom.fst T A)
  have ex : ∃ t, (V t).toMul = π a := by
    exact onto (Additive.ofMul (π a))
  obtain ⟨s,hs⟩ := ex
  refine ⟨(s,0), f.ker,fun e => na (hs.symm.trans e),?_,fun x h => (meet ⟨x.toMul,h⟩).elim⟩
  intro t _ x hit
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
  change (V t).toMul = (V s).toMul
  rw [hs,hV]
  have h := (QuotientGroup.eq_one_iff _).mpr (sub hit)
  rw [← QuotientGroup.mk'_apply,map_mul,map_inv,map_pow,map_mul,
      show QuotientGroup.mk' M (↑(x.toMul^(t⁻¹).val)) = 1 from
        (QuotientGroup.eq_one_iff _).mpr (x.toMul^(t⁻¹).val).property,one_mul,
      inv_mul_eq_one] at h
  exact h.symm

end Lift

set_option maxHeartbeats 1500000 in
theorem abelian_maximal {G : Type} [Group G] [Finite G] (hp : p.Prime)
    (hg : IsPGroup p G) (M : Subgroup G) (im : M.index = p)
    (comm : ∀ u v : M, Commute u v)
    (D : Subgroup G) (dm : D ≤ M) {e : ℕ} (idx : D.index = p^e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i) (cover : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e*(p-1) ≤ Fintype.card I := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := hg.isNilpotent
  let _ : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent (prime_layer hp im)
  let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨g,_,ng⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr (prime_layer hp im).1)
  obtain ⟨V,ind,onto,hV⟩ := coordinate hp im ng
  choose H le out norm _ using fun i => saturate hp hg (a i)
    (show a i ∉ K i from fun h => avoid i ((K i).inv_mem h))
  choose d L av full base using fun i =>
    take_line hp hg im comm g V onto hV (a i) (out i) (norm i)
  let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := fun x y => (comm x y).eq }
  let U := Subgroup.toAddSubgroup (D.subgroupOf M)
  obtain ⟨m,sz⟩ := hg.exists_card_eq
  obtain ⟨n,sm⟩ := (hg.to_subgroup M).exists_card_eq
  have size : Nat.card (ZMod (Nat.card G) × Additive M) = p^(m+n) := by
    rw [Nat.card_prod,Nat.card_zmod,pow_add,sz,← sm]
    rfl
  have index : V.ker.index * U.index = p^e := by
    rw [ind,← idx,← im,mul_comm]
    exact Subgroup.relIndex_mul_index dm
  apply flag_bound hp size V.ker U index d L av
  · intro t ht x
    let y : G := (↑(x.toMul^(t⁻¹).val)*g)^t.val
    have miss : y ∉ D := by
      intro hy
      have h := (QuotientGroup.eq_one_iff _).mpr (dm hy)
      unfold y at h
      rw [← QuotientGroup.mk'_apply,map_pow,map_mul,
          show QuotientGroup.mk' M (↑(x.toMul^(t⁻¹).val)) = 1 from
            (QuotientGroup.eq_one_iff _).mpr (x.toMul^(t⁻¹).val).property,one_mul,← hV] at h
      exact ht h
    obtain ⟨i,hi⟩ := cover y miss
    exact ⟨i,full i t ht x (le i hi)⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x.toMul.val hx
  exact ⟨i,base i x (le i hi)⟩

section Fill

variable {G : Type} [Group G] [Finite G] {D : Subgroup G}

/-- Fill the complement of the identity inside a subgroup by using the
nontrivial cosets at each step of a composition series. -/
lemma fill (hp : p.Prime) (hg : IsPGroup p G)
    {r : ℕ} (size : Nat.card D = p^r) :
    ∃ (I : Type) (_ : Fintype I) (a : I → G) (K : I → Subgroup G),
      Fintype.card I = r*(p-1) ∧ (∀ i, (a i)⁻¹ ∉ K i) ∧
      (∀ x ∈ D, x ≠ 1 → ∃ i, (a i)⁻¹*x ∈ K i) := by
  classical
  induction r generalizing D with
  | zero =>
    have bot := Subgroup.card_eq_one.mp (size.trans (pow_zero p))
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,fun i => i.elim,?_⟩
    exact fun x h hn => (hn (Subgroup.mem_bot.mp (bot ▸ h))).elim
  | succ r ih =>
    obtain ⟨H,hs⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card hp
      (hg.to_subgroup D) (n := r) (by rw [size]; exact Nat.pow_le_pow_right hp.pos (by omega))
    have index : H.index = p := by
      apply Nat.mul_left_cancel (Nat.card_pos (α := H))
      rw [H.card_mul_index,hs,size,pow_succ]
    let _ := Fact.mk hp
    let _ := (hg.to_subgroup D).isNilpotent
    let _ : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
      Group.normalizerCondition_of_isNilpotent (prime_layer hp index)
    let L := H.map D.subtype
    obtain ⟨I,fi,a,K,sz,out,cov⟩ := ih
      (D := L) ((Subgroup.card_map_of_injective D.subtype_injective).trans hs)
    let J := {x : D ⧸ H // x ≠ 1}
    let _ := Fintype.ofFinite (D ⧸ H)
    let _ := Fintype.ofFinite J
    have card : Fintype.card J = p-1 := by
      rw [← index,H.index_eq_card,Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_compl (fun (x : D ⧸ H) => x = 1) |>.trans (by simp)
    let b (j : J) : D := Quotient.out j.val
    have eq (j : J) : (↑(b j) : D ⧸ H) = j.val := Quotient.out_eq _
    refine ⟨I ⊕ J,inferInstance,Sum.elim a (fun j => (b j).val),
      Sum.elim K (fun _ => L),by rw [Fintype.card_sum,sz,card,Nat.succ_mul],?_,?_⟩
    · rintro (i|j)
      · exact out i
      intro h
      obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp (L.inv_mem h)
      have e : v = b j := D.subtype_injective (he.trans (inv_inv (b j).val))
      exact j.property ((eq j).symm.trans ((QuotientGroup.eq_one_iff _).mpr (e ▸ hv)))
    intro x hx xn
    let y : D := ⟨x,hx⟩
    by_cases h : (↑y : D ⧸ H) = 1
    · obtain ⟨i,hi⟩ := cov x (Subgroup.mem_map.mpr ⟨y,(QuotientGroup.eq_one_iff _).mp h,rfl⟩) xn
      exact ⟨Sum.inl i,hi⟩
    let j : J := ⟨↑y,h⟩
    exact ⟨Sum.inr j,Subgroup.mem_map.mpr ⟨(b j)⁻¹*y,QuotientGroup.eq.mp (eq j),rfl⟩⟩

end Fill

/-- Among p nonidentity entries hitting every nonidentity point of a p-element group,
one entry occurs twice. The product cannot be the product of the entire group. -/
lemma different_product {Z I : Type} [CommGroup Z] [Fintype I] [Fintype Z]
    (sz : Fintype.card I = Fintype.card Z) (a : I → Z)
    (hne : ∀ i, a i ≠ 1) (cov : ∀ z ≠ 1, ∃ i, a i = z) :
    ∏ i, a i ≠ ∏ z : Z, z := by
  classical
  have n : ¬ Function.Injective a := by
    intro inj
    obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,sz⟩).2 1
    exact hne i hi
  unfold Function.Injective at n
  push Not at n
  obtain ⟨i,j,e,ne⟩ := n
  let b (k : I) := if k = i then (1:Z) else a k
  have onto : Function.Surjective b := by
    intro z
    by_cases hz : z = 1
    · exact ⟨i,by simp [hz,b]⟩
    obtain ⟨k,hk⟩ := cov z hz
    by_cases h : k = i
    · subst k
      exact ⟨j,by simpa only [b,if_neg ne.symm] using e.symm.trans hk⟩
    exact ⟨k,by simpa only [b,if_neg h] using hk⟩
  let f := Equiv.ofBijective b ((Fintype.bijective_iff_surjective_and_card b).mpr ⟨onto,sz⟩)
  have he := Fintype.prod_equiv f b (fun z => z) (fun _ => rfl)
  have h : ∏ k ∈ univ.erase i, a k = ∏ k ∈ univ.erase i, b k :=
    prod_congr rfl fun k hk => (if_neg (mem_erase.mp hk).1).symm
  intro eq
  rw [← he,← prod_erase_mul _ a (mem_univ i),← prod_erase_mul _ b (mem_univ i),h] at eq
  exact hne i ((mul_left_cancel eq).trans (if_pos rfl))

section Fiber

variable {G : Type} [Group G] {Z : Subgroup G} {I : Type} [Fintype I]

lemma unique_hit (hp : (Nat.card Z).Prime)
    (a : G) (K : Subgroup G) (out : a⁻¹ ∉ K) (meet : ∃ z : Z, a⁻¹*z.val ∈ K)
    {x : G} {s t : Z} (hs : a⁻¹*(x*s.val) ∈ K) (ht : a⁻¹*(x*t.val) ∈ K) :
    s = t := by
  let _ := Fact.mk hp
  rcases (K.subgroupOf Z).eq_bot_or_eq_top_of_prime_card with bot|top
  · have d : s⁻¹*t ∈ K.subgroupOf Z := by
      change s.val⁻¹*t.val ∈ K
      convert K.mul_mem (K.inv_mem hs) ht using 1
      group
    rw [bot,Subgroup.mem_bot,inv_mul_eq_one] at d
    exact d
  obtain ⟨z,hz⟩ := meet
  have v : z ∈ K.subgroupOf Z := top.symm ▸ Subgroup.mem_top z
  exact (out (by simpa using K.mul_mem hz (K.inv_mem (show z.val ∈ K from v)))).elim

lemma complete_fiber [Fintype Z] (hp : (Nat.card Z).Prime)
    (a : I → G) (K : I → Subgroup G)
    (out : ∀ i, (a i)⁻¹ ∉ K i)
    (meet : ∀ i, ∃ z : Z, (a i)⁻¹*z.val ∈ K i)
    (small : Fintype.card I ≤ Fintype.card Z)
    {x : G} (full : ∀ z : Z, ∃ i, (a i)⁻¹*(x*z.val) ∈ K i) :
    ∃ e : I ≃ Z, ∀ i, (a i)⁻¹*(x*(e i).val) ∈ K i := by
  choose f hf using full
  have inj : Function.Injective f := by
    intro s t h
    exact unique_hit hp _ _ (out (f s)) (meet (f s)) (hf s) (h.symm ▸ hf t)
  have size := le_antisymm (Fintype.card_le_of_injective f inj) small
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩)
  refine ⟨e.symm,fun i => ?_⟩
  have he : f (e.symm i) = i := e.apply_symm_apply _
  simpa only [he] using hf (e.symm i)

lemma central_product [Fintype Z] (hp : (Nat.card Z).Prime)
    (cent : Z ≤ Subgroup.center G)
    (a : I → G) (K : I → Subgroup G)
    (out : ∀ i, (a i)⁻¹ ∉ K i)
    (meet : ∀ i, ∃ z : Z, (a i)⁻¹*z.val ∈ K i)
    (small : Fintype.card I ≤ Fintype.card Z)
    (base : ∀ z : Z, z ≠ 1 → ∃ i, (a i)⁻¹*z.val ∈ K i)
    {x : G} (full : ∀ z : Z, ∃ i, (a i)⁻¹*(x*z.val) ∈ K i) :
    ∃ J : Subgroup G, Z ≤ J ∧ x ∉ J ∧
      ∀ y : G, (∀ z : Z, ∃ i, (a i)⁻¹*(y*z.val) ∈ K i) → x⁻¹*y ∈ J := by
  classical
  have comm (z : Z) (g : G) : g*z.val = z.val*g := Subgroup.mem_center_iff.mp (cent z.property) _
  let _ : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun u v => Subtype.ext (comm v u.val) }
  obtain ⟨e,he⟩ := complete_fiber hp a K out meet small full
  have size := Fintype.card_congr e
  let J : Subgroup G :=
    { carrier := {g | ∃ d : I → Z, ∏ i, d i = 1 ∧ ∀ i, g*(d i).val ∈ K i}
      one_mem' := ⟨fun _ => 1,by simp,fun i => by simp⟩
      mul_mem' := by
        rintro u v ⟨d,hd,hu⟩ ⟨f,hf,hv⟩
        refine ⟨fun i => d i*f i,by rw [prod_mul_distrib,hd,hf,mul_one],fun i => ?_⟩
        rw [Subgroup.coe_mul,mul_assoc,← mul_assoc v,comm (d i) v]
        simpa only [mul_assoc] using (K i).mul_mem (hu i) (hv i)
      inv_mem' := by
        rintro u ⟨d,hd,hu⟩
        refine ⟨fun i => (d i)⁻¹,by rw [prod_inv_distrib,hd,inv_one],fun i => ?_⟩
        rw [comm,Subgroup.coe_inv,← mul_inv_rev]
        exact (K i).inv_mem (hu i) }
  refine ⟨J,?_,?_,?_⟩
  · intro z hz
    refine ⟨fun _ => (⟨z,hz⟩ : Z)⁻¹,?_,fun i => by simp⟩
    rw [prod_const,card_univ,size,pow_card_eq_one]
  · rintro ⟨d,hd,hx⟩
    let b (i : I) := e i * (d i)⁻¹
    have hb (i : I) : (a i)⁻¹*(b i).val ∈ K i := by
      have m := (K i).mul_mem (he i) ((K i).inv_mem (hx i))
      unfold b
      rw [Subgroup.coe_mul,Subgroup.coe_inv]
      rw [comm (e i) x,comm (d i) x] at m
      convert m using 1
      group
    have no (i : I) : b i ≠ 1 := fun h => out i (by simpa only [h,Subgroup.coe_one,mul_one] using hb i)
    have hit (z : Z) (h : z ≠ 1) : ∃ i, b i = z := by
      obtain ⟨i,hi⟩ := base z h
      exact ⟨i,unique_hit hp _ _ (out i) (meet i) (x := 1)
        (by simpa using hb i) (by simpa using hi)⟩
    apply different_product size b no hit
    unfold b
    rw [prod_mul_distrib,prod_inv_distrib,hd,inv_one,mul_one]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  intro y hy
  obtain ⟨f,hf⟩ := complete_fiber hp a K out meet small hy
  refine ⟨fun i => (e i)⁻¹*f i,?_,fun i => ?_⟩
  · rw [prod_mul_distrib,prod_inv_distrib,
      Fintype.prod_equiv e _ (fun z => z) (fun _ => rfl),
      Fintype.prod_equiv f _ (fun z => z) (fun _ => rfl),inv_mul_cancel]
  have h := (K i).mul_mem ((K i).inv_mem (he i)) (hf i)
  rw [Subgroup.coe_mul,← mul_assoc,comm ((e i)⁻¹) (x⁻¹*y),Subgroup.coe_inv]
  convert h using 1
  group

end Fiber

section Descent

variable {G : Type} [Group G] [Finite G] {I : Type} [Fintype I]

/- At most p cosets meeting a central subgroup of order p can be
replaced by at most one coset in the quotient, saving at least p−1. -/
set_option maxHeartbeats 1500000 in
lemma descend (hp : p.Prime) {n : ℕ} (Z : Subgroup G) [Z.Normal]
    (cent : Z ≤ Subgroup.center G) (order : Nat.card Z = p)
    (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i) (cover : ∀ x ≠ 1, ∃ i, (a i)⁻¹*x ∈ K i)
    (few : Nat.card {i // ∃ z : Z, (a i)⁻¹*z.val ∈ K i} ≤ p)
    (lower : ∀ (T : Type) [Fintype T] (b : T → G ⧸ Z) (L : T → Subgroup (G ⧸ Z)),
      (∀ j, (b j)⁻¹ ∉ L j) → (∀ y ≠ 1, ∃ j, (b j)⁻¹*y ∈ L j) →
      n*(p-1) ≤ Fintype.card T) :
    (n+1)*(p-1) ≤ Fintype.card I := by
  classical
  let _ := Fintype.ofFinite Z
  let π := QuotientGroup.mk' Z
  let meets (i : I) := ∃ z : Z, (a i)⁻¹*z.val ∈ K i
  let R := {i // meets i}
  let S := {i // ¬meets i}
  let b (i : S) := π (a i.val)
  let L (i : S) := (K i.val).map π
  have out (i : S) : (b i)⁻¹ ∉ L i := by
    intro h
    obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp h
    have hz : a i.val*v ∈ Z := by
      rw [← QuotientGroup.ker_mk' Z,MonoidHom.mem_ker,map_mul]
      exact (congrArg (π (a i.val) * ·) he).trans (mul_inv_cancel _)
    exact i.property ⟨⟨a i.val*v,hz⟩,by simpa using hv⟩
  let full (x : G) := ∀ z : Z, ∃ i : R, (a i.val)⁻¹*(x*z.val) ∈ K i.val
  have step (y : G ⧸ Z) (hy : y ≠ 1) :
      (∃ i : S, (b i)⁻¹*y ∈ L i) ∨ ∃ x : G, π x = y ∧ full x := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective Z y
    by_cases ok : ∃ i : S, (b i)⁻¹*π x ∈ L i
    · exact .inl ok
    refine .inr ⟨x,rfl,fun z => ?_⟩
    have hz : π z.val = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
    have hx : x*z.val ≠ 1 := fun e => hy (by
      change π x = 1
      simpa only [map_mul,hz,mul_one,map_one] using congrArg π e)
    obtain ⟨i,hi⟩ := cover _ hx
    by_cases hm : meets i
    · exact ⟨⟨i,hm⟩,hi⟩
    exact (ok ⟨⟨i,hm⟩,Subgroup.mem_map.mpr ⟨_,hi,by
      change π ((a i)⁻¹*(x*z.val)) = (π (a i))⁻¹*π x
      rw [map_mul,map_inv,map_mul,hz,mul_one]⟩⟩).elim
  have base (z : Z) (hz : z ≠ 1) : ∃ i : R, (a i.val)⁻¹*z.val ∈ K i.val := by
    obtain ⟨i,hi⟩ := cover z.val (fun e => hz (Subtype.ext e))
    exact ⟨⟨i,z,hi⟩,hi⟩
  have size : Fintype.card R ≤ Fintype.card Z := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,order]
    exact few
  have sz : Fintype.card Z = p := Nat.card_eq_fintype_card.symm.trans order
  have part : Fintype.card S = Fintype.card I - Fintype.card R :=
    Fintype.card_subtype_compl meets
  have sub : Fintype.card R ≤ Fintype.card I := Fintype.card_subtype_le _
  have pr : (Nat.card Z).Prime := order.symm ▸ hp
  rw [Nat.succ_mul]
  by_cases ex : ∃ x, full x
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨e,_⟩ := complete_fiber pr (fun i : R => a i.val) (fun i => K i.val)
      (fun i => avoid i.val) (fun i => i.property) size hx
    have card := Fintype.card_congr e
    obtain ⟨J,le,miss,all⟩ := central_product pr cent (fun i : R => a i.val)
      (fun i => K i.val) (fun i => avoid i.val) (fun i => i.property) size base hx
    have h := lower (Option S) (fun i => i.elim (π x) b) (fun i => i.elim (J.map π) L)
    have ho : ∀ i : Option S, (i.elim (π x) b)⁻¹ ∉ i.elim (J.map π) L := by
      rintro (_|i)
      · change (π x)⁻¹ ∉ J.map π
        intro h
        have v : x ∈ (J.map π).comap π := (J.map π).inv_mem_iff.mp h
        unfold π at v
        rw [QuotientGroup.comap_map_mk',sup_eq_right.mpr le] at v
        exact miss v
      exact out i
    have hc : ∀ y ≠ 1, ∃ i : Option S, (i.elim (π x) b)⁻¹*y ∈ i.elim (J.map π) L := by
      intro y hy
      rcases step y hy with ⟨i,hi⟩|⟨v,rfl,hv⟩
      · exact ⟨some i,hi⟩
      exact ⟨none,Subgroup.mem_map.mpr ⟨_,all v hv,by simp [map_mul]⟩⟩
    specialize h ho hc
    rw [Fintype.card_option] at h
    have := hp.pos
    omega
  have h := lower S b L out fun y hy => (step y hy).resolve_right
    (fun ⟨x,_,hx⟩ => ex ⟨x,hx⟩)
  choose f hf using fun z : {z : Z // z ≠ 1} => base z.val z.property
  have inj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    apply unique_hit pr _ _ (avoid (f u).val) (f u).property (x := 1)
    · simpa only [one_mul] using hf u
    simpa only [one_mul,he] using hf v
  have atLeast := Fintype.card_le_of_injective f inj
  have neq : Fintype.card {z : Z // z ≠ 1} = p-1 := by
    rw [Fintype.card_subtype_compl (fun z : Z => z = 1),sz]
    simp
  omega

end Descent

/-- Residual point covers in groups of exponent p. -/
def H1 : Prop := ∀ (p n : ℕ), p.Prime → 2 < p →
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → Nat.card G = p^n →
  (∀ x : G, x^p = 1) →
  (∃ x y : G, ¬ Commute (MulAut.conj x) (MulAut.conj y)) →
  (∀ M : Subgroup G, M.index = p → ∃ x y : M, ¬ Commute x y) →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ≠ 1, ∃ i, (a i)⁻¹*x ∈ K i) →
  (∀ i, a i ∈ Subgroup.normalizer (K i)) →
  (∀ i, ∀ L : Subgroup G, K i < L → a i ∈ L) →
  (∀ M : Subgroup G, M.index = p →
    Nat.card {i // ¬∃ x : M, (a i)⁻¹*x.val ∈ K i} < p-1) →
  (∀ Z : Subgroup G, Z ≤ Subgroup.center G → Nat.card Z = p →
    p < Nat.card {i // ∃ z : Z, (a i)⁻¹*z.val ∈ K i}) →
  n*(p-1) ≤ Fintype.card I

/-- Residual point covers in groups with elements of order greater than p. -/
def H2 : Prop := ∀ (p n : ℕ), p.Prime → 2 < p →
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → Nat.card G = p^n →
  (∃ x : G, x^p ≠ 1) →
  (∃ x y : G, ¬ Commute (MulAut.conj x) (MulAut.conj y)) →
  (∀ M : Subgroup G, M.index = p → ∃ x y : M, ¬ Commute x y) →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ≠ 1, ∃ i, (a i)⁻¹*x ∈ K i) →
  (∀ i, a i ∈ Subgroup.normalizer (K i)) →
  (∀ i, ∀ L : Subgroup G, K i < L → a i ∈ L) →
  (∀ M : Subgroup G, M.index = p →
    Nat.card {i // ¬∃ x : M, (a i)⁻¹*x.val ∈ K i} < p-1) →
  (∀ Z : Subgroup G, Z ≤ Subgroup.center G → Nat.card Z = p →
    p < Nat.card {i // ∃ z : Z, (a i)⁻¹*z.val ∈ K i}) →
  n*(p-1) ≤ Fintype.card I

set_option maxHeartbeats 1600000 in
lemma point_bound (h₁ : H1) (h₂ : H2) (hp : p.Prime) (odd : 2 < p) (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → Nat.card G = p^n →
    ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
    (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ≠ 1, ∃ i, (a i)⁻¹*x ∈ K i) →
    n*(p-1) ≤ Fintype.card I := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    intro G _ _ hg sz I _ a K out cov
    have idx : (⊥ : Subgroup G).index = p^(n+1) := Subgroup.index_bot.trans sz
    have co : ∀ x ∉ (⊥ : Subgroup G), ∃ i, (a i)⁻¹*x ∈ K i := by
      simpa only [Subgroup.mem_bot] using cov
    by_cases inner : ∀ x y : G, Commute (MulAut.conj x) (MulAut.conj y)
    · exact class_two hp (hp.odd_of_ne_two odd.ne') hg inner ⊥ idx a K out co
    push Not at inner
    by_cases am : ∃ M : Subgroup G, M.index = p ∧ ∀ x y : M, Commute x y
    · obtain ⟨M,im,h⟩ := am
      exact abelian_maximal hp hg M im h ⊥ bot_le idx a K out co
    push Not at am
    choose L le av norm mx using fun i =>
      saturate hp hg (a i) (show a i ∉ K i from fun h => out i ((K i).inv_mem h))
    have no (i : I) : (a i)⁻¹ ∉ L i := fun h => av i ((L i).inv_mem_iff.mp h)
    have cover (x : G) (hx : x ≠ 1) : ∃ i, (a i)⁻¹*x ∈ L i := by
      obtain ⟨i,hi⟩ := cov x hx
      exact ⟨i,le i hi⟩
    by_cases dense : ∀ Z : Subgroup G, Z ≤ Subgroup.center G → Nat.card Z = p →
        p < Nat.card {i // ∃ z : Z, (a i)⁻¹*z.val ∈ L i}
    swap
    · push Not at dense
      obtain ⟨Z,hz,order,few⟩ := dense
      let _ : Z.Normal := ⟨fun z h g => by
        rw [Subgroup.mem_center_iff.mp (hz h) g,mul_inv_cancel_right]
        exact h⟩
      have card : Nat.card (G ⧸ Z) = p^n := by
        apply Nat.mul_right_cancel hp.pos
        rw [← pow_succ,← sz,← Z.index_eq_card,← order,Z.index_mul_card]
      exact descend hp Z hz order a L no cover few (ih _ (hg.of_surjective _
        (QuotientGroup.mk'_surjective Z)) card)
    by_cases few : ∀ M : Subgroup G, M.index = p →
        Nat.card {i // ¬∃ x : M, (a i)⁻¹*x.val ∈ L i} < p-1
    · by_cases exp : ∀ x : G, x^p = 1
      · exact h₁ p (n+1) hp odd G hg sz exp inner am I a L no cover norm mx few dense
      push Not at exp
      exact h₂ p (n+1) hp odd G hg sz exp inner am I a L no cover norm mx few dense
    obtain ⟨M,hM⟩ := Classical.not_forall.mp few
    obtain ⟨im,hmiss⟩ := Classical.not_imp.mp hM
    replace hmiss := le_of_not_gt hmiss
    have card : Nat.card M = p^n := by
      apply Nat.mul_right_cancel hp.pos
      rw [← pow_succ,← sz,← im,M.card_mul_index]
    have coL : ∀ x ∉ (⊥ : Subgroup G), ∃ i, (a i)⁻¹*x ∈ L i := by
      simpa only [Subgroup.mem_bot] using cover
    have lower := OMA.R_mo_325358_R1.restrict_count ⊥ M a L no coL (n*(p-1)) (by
      intro J _ b H hb hc
      apply ih M (hg.to_subgroup M) card J b H hb
      intro x hx
      exact hc x (fun h => hx (Subtype.ext (Subgroup.mem_bot.mp h))))
    rw [Nat.card_eq_fintype_card] at lower
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl] at hmiss
    rw [Nat.succ_mul]
    have := Fintype.card_subtype_le (fun i => ∃ x : M, (a i)⁻¹*x.val ∈ L i)
    omega

theorem main : H1 → H2 → OMA.R_mo_325358_R1.H1 := by
  classical
  intro h₁ h₂ p e hp odd _ G _ _ hg D _ idx I _ a K out cov _
  let _ := Fact.mk hp
  obtain ⟨d,hD⟩ := (hg.to_subgroup D).exists_card_eq
  obtain ⟨J,fj,b,L,num,no,cover⟩ := fill hp hg hD
  have card : Nat.card G = p^(e+d) := by
    rw [pow_add,← idx,← hD,D.index_mul_card]
  have h := point_bound h₁ h₂ hp odd (e+d) G hg card (I ⊕ J) (Sum.elim a b) (Sum.elim K L)
    (by rintro (i|j); exact out i; exact no j) (by
      intro x hx
      by_cases h : x ∈ D
      · obtain ⟨j,hj⟩ := cover x h hx
        exact ⟨Sum.inr j,hj⟩
      obtain ⟨i,hi⟩ := cov x h
      exact ⟨Sum.inl i,hi⟩)
  rw [Fintype.card_sum,num,add_mul] at h
  exact Nat.le_of_add_le_add_right h

end OMA.R_mo_325358_R1_H1_R1
end

