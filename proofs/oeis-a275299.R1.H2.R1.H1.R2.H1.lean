import OMAReductions.R_oeis_a275299_R1_H2_R1_H1_R2

/-!
# The representation side of the mod-eight recurrence

Source: https://oeis.org/A002325
Credit: @retiredrats
The box calculation is reused from our previous submission,
-- Source: https://lefttosolve.com/r/174895
The analogous pigeonhole box for a different norm is from
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371494

Work with integer pairs throughout. At a split prime the two conjugate
images together give every representation, with precisely the pairs
divisible by p in their intersection. At inert primes all representations
are divisible by p. At two a single norm-two multiplier suffices.
-/

namespace IntegerNorm275

private lemma notSquare {p : ℕ} (hp : p.Prime) (z : ℤ) : z^2 ≠ p := by
  intro he
  have e : z.natAbs^2=p := by
    simpa using congrArg Int.natAbs he
  have h := hp.eq_one_or_self_of_dvd z.natAbs
    (by rw [← e];exact dvd_pow_self _ (by decide))
  rcases h with h|h
  · rw [h,one_pow] at e
    exact hp.ne_one e.symm
  · rw [h] at e
    nlinarith [hp.two_le]

private lemma asNorm {p : ℕ} (hp : p.Prime) (mod : p%8=1 ∨ p%8=3) :
    ∃ u v : ℤ, u^2+2*v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr mod
  let r := p.sqrt
  let f := fun z : Fin (r+1) × Fin (r+1) => (z.1.val:ZMod p)+w*z.2.val
  have more : Fintype.card (ZMod p) < Fintype.card (Fin (r+1) × Fin (r+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.lt_succ_sqrt' p
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f more
  let X := (k.val:ℤ)-i.val
  let Y := (j.val:ℤ)-l.val
  have bd (a b : Fin (r+1)) : ((a.val:ℤ)-b.val)^2 ≤ p := by
    have h : (r:ℤ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
    have h₁ : 0 ≤ (r:ℤ) + ((a.val:ℤ)-b.val) := by omega
    have h₂ : 0 ≤ (r:ℤ) - ((a.val:ℤ)-b.val) := by omega
    linarith only [h,mul_nonneg h₁ h₂]
  have h : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra! g
    dsimp [X,Y] at g
    exact hne (Prod.ext (Fin.ext (show i.val=k.val by omega)) (Fin.ext (show j.val=l.val by omega)))
  have pos : 0 < X^2+2*Y^2 := by
    rcases h with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg X]
  have small : X^2+2*Y^2 < 3*(p:ℤ) := by
    have h' : X^2 < (p:ℤ) := lt_of_le_of_ne (bd k i) (notSquare hp X)
    linarith only [h',show Y^2 ≤ (p:ℤ) from bd j l]
  have dv : (p:ℤ) ∣ X^2+2*Y^2 := by
    have E : (X:ZMod p) = w*(Y:ZMod p) := by
      dsimp [X,Y];push_cast
      dsimp [f] at e
      linear_combination -e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [E]
    linear_combination -(Y:ZMod p)^2 * hw
  obtain ⟨t,ht⟩ := dv
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have lt : t ≤ 2 := by nlinarith
  have lo : 1 ≤ t := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos pp.le (by omega : t≤0)
    omega
  interval_cases t
  · exact ⟨X,Y,by linarith⟩
  · have dd : 2 ∣ X^2 := ⟨(p:ℤ)-Y^2,by linarith⟩
    obtain ⟨q,hq⟩ := (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow dd
    rw [hq] at ht
    exact ⟨Y,q,by linarith⟩

private def S (m : ℕ) := {t : ℤ × ℤ | t.1^2+2*t.2^2=(m:ℤ)}
private def both (p n : ℕ) := {t ∈ S (p*n) | (p:ℤ) ∣ t.1 ∧ (p:ℤ) ∣ t.2}
private def act (A B : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A*v.1-2*B*v.2,B*v.1+A*v.2)

private lemma fin (m : ℕ) : (S m).Finite := by
  apply (Set.finite_Icc ((-(m:ℤ),-(m:ℤ)) : ℤ × ℤ) ((m:ℤ),(m:ℤ))).subset
  rintro ⟨x,y⟩ h
  change x^2+2*y^2=(m:ℤ) at h
  change (-(m:ℤ)≤x ∧ -(m:ℤ)≤y) ∧ x≤(m:ℤ) ∧ y≤(m:ℤ)
  have a (t : ℤ) : -t ≤ t^2 ∧ t ≤ t^2 := by
    rcases le_or_gt t 0 with l|l
    · by_cases e : t=0
      · subst t;norm_num
      constructor <;> nlinarith [show t≤ -1 by omega]
    · constructor <;> nlinarith [show 1≤t by omega]
  have hx := a x
  have hy := a y
  omega

private lemma both_card (p n : ℕ) (hp : p.Prime) :
    (both p n).ncard = if p ∣ n then (S (n/p)).ncard else 0 := by
  have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let f := fun t : ℤ × ℤ => ((p:ℤ)*t.1,(p:ℤ)*t.2)
  have inj : Function.Injective f := by
    intro a b e
    exact Prod.ext (mul_left_cancel₀ ne (congrArg Prod.fst e))
      (mul_left_cancel₀ ne (congrArg Prod.snd e))
  have aux (t : ℤ × ℤ) (h : t ∈ both p n) :
      ∃ u : ℤ × ℤ, f u = t ∧ (n:ℤ)=p*(u.1^2+2*u.2^2) := by
    obtain ⟨x,y⟩ := t
    obtain ⟨he,⟨u,hx⟩,⟨v,hy⟩⟩ := h
    change x= (p:ℤ)*u at hx
    change y= (p:ℤ)*v at hy
    change x^2+2*y^2=((p*n:ℕ):ℤ) at he
    subst x y
    rw [Nat.cast_mul] at he
    refine ⟨(u,v),rfl,?_⟩
    dsimp
    apply mul_left_cancel₀ ne
    linear_combination -he
  split
  next h =>
    have eq : ((n:ℕ):ℤ)=p*((n/p:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h).symm
    have set : both p n = f '' S (n/p) := by
      ext t
      constructor
      · intro ht
        obtain ⟨u,e,he⟩ := aux t ht
        exact ⟨u,mul_left_cancel₀ ne (he.symm.trans eq),e⟩
      · rintro ⟨u,hu,rfl⟩
        refine ⟨?_,dvd_mul_right _ _,dvd_mul_right _ _⟩
        change u.1^2+2*u.2^2=((n/p:ℕ):ℤ) at hu
        change ((p:ℤ)*u.1)^2+2*((p:ℤ)*u.2)^2=((p*n:ℕ):ℤ)
        rw [Nat.cast_mul,eq,← hu]
        ring
    rw [set,Set.ncard_image_of_injective _ inj]
  next h =>
    have empty : both p n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨u,_,e⟩ := aux t ht
      exact h (Int.natCast_dvd_natCast.mp ⟨_,e⟩)
    rw [empty,Set.ncard_empty]

private lemma inverse {A B : ℤ} {p : ℕ} (H : A^2+2*B^2=(p:ℤ)) (v : ℤ × ℤ) :
    act A (-B) (act A B v) = ((p:ℤ)*v.1,(p:ℤ)*v.2) := by
  simp only [act,← H, Prod.mk.injEq]
  constructor <;> ring

private lemma inj {A B : ℤ} {p : ℕ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ)) :
    Function.Injective (act A B) := by
  intro a b e
  have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq := congrArg (act A (-B)) e
  rw [inverse H,inverse H,Prod.mk.injEq] at eq
  exact Prod.ext (mul_left_cancel₀ ne eq.1) (mul_left_cancel₀ ne eq.2)

private lemma belongs {A B : ℤ} {p n : ℕ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ))
    (v : ℤ × ℤ) :
    v ∈ act A B '' S n ↔ v ∈ S (p*n) ∧
      (p:ℤ) ∣ A*v.1+2*B*v.2 ∧ (p:ℤ) ∣ A*v.2-B*v.1 := by
  have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨t,h,rfl⟩
    change t.1^2+2*t.2^2=(n:ℤ) at h
    refine ⟨?_,⟨t.1,?_⟩,⟨t.2,?_⟩⟩
    · change (A*t.1-2*B*t.2)^2+2*(B*t.1+A*t.2)^2=((p*n:ℕ):ℤ)
      rw [Nat.cast_mul,← H,← h]
      ring
    · dsimp [act];rw [← H];ring
    · dsimp [act];rw [← H];ring
  · rintro ⟨he,⟨u,hu⟩,⟨w,hw⟩⟩
    change v.1^2+2*v.2^2=((p*n:ℕ):ℤ) at he
    rw [Nat.cast_mul] at he
    have h₁ : A*u-2*B*w=v.1 := by
      apply mul_left_cancel₀ ne
      linear_combination v.1*H - A*hu + 2*B*hw
    have h₂ : B*u+A*w=v.2 := by
      apply mul_left_cancel₀ ne
      linear_combination v.2*H - B*hu - A*hw
    refine ⟨(u,w),?_,Prod.ext h₁ h₂⟩
    change u^2+2*w^2=(n:ℤ)
    apply mul_left_cancel₀ ne
    linear_combination he - u*hu - 2*w*hw + v.1*h₁ + v.2*2*h₂

private lemma into_image {p n : ℕ} {A B : ℤ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ))
    (na : ¬(p:ℤ) ∣ A) (t : ℤ × ℤ) (ht : t ∈ S (p*n))
    (d : (p:ℤ) ∣ A*t.1+2*B*t.2) : t ∈ act A B '' S n := by
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  refine (belongs hp H t).mpr ⟨ht,d,?_⟩
  apply (pr.dvd_or_dvd (a:=A) (b:=A*t.2-B*t.1) ?_).resolve_left na
  obtain ⟨v,hv⟩ := d
  exact ⟨t.2-B*v,by linear_combination t.2*H-B*hv⟩

private lemma split_count {p n : ℕ} (hp : p.Prime) (hm : p%8=1 ∨ p%8=3) :
    (S (p*n)).ncard + (both p n).ncard = 2*(S n).ncard := by
  obtain ⟨A,B,H⟩ := asNorm hp hm
  have H' : A^2+2*(-B)^2=(p:ℤ) := by rw [neg_sq,H]
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have np : ¬(p:ℤ) ∣ 2 := by
    intro d
    have l := Int.le_of_dvd (by decide : (0:ℤ)<2) d
    have := hp.two_le
    omega
  have na : ¬(p:ℤ) ∣ A := by
    have odd : ¬ 2 ∣ (p:ℤ) := by omega
    have pp : (1:ℤ) < p := by exact_mod_cast hp.one_lt
    have anz : A ≠ 0 := by intro e;rw [e] at H;exact odd ⟨B^2,by linarith⟩
    intro dv
    have dd := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_natCast] at dd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr anz) dd
    have ll : (p:ℤ) ≤ A.natAbs := by exact_mod_cast le
    have ls := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ p) ll 2
    rw [Int.natAbs_sq] at ls
    nlinarith [sq_nonneg B]
  have nta : ¬(p:ℤ) ∣ 2*A := fun h => na ((pr.dvd_or_dvd h).resolve_left np)
  let X := act A B '' S n
  let Y := act A (-B) '' S n
  have un : X ∪ Y = S (p*n) := by
    ext t
    constructor
    · rintro (h|h)
      · exact ((belongs hp H _).mp h).1
      · exact ((belongs hp H' _).mp h).1
    · intro ht
      have eq : t.1^2+2*t.2^2=(p:ℤ)*n := by rw [← Nat.cast_mul];exact ht
      have dv : (p:ℤ) ∣ (A*t.1+2*B*t.2)*(A*t.1+2*(-B)*t.2) := by
        refine ⟨A^2*n-2*t.2^2, ?_⟩
        linear_combination A^2*eq-2*t.2^2*H
      rcases pr.dvd_or_dvd dv with h|h
      · exact Or.inl (into_image hp H na t ht h)
      · exact Or.inr (into_image hp H' na t ht h)
  have inter : X ∩ Y = both p n := by
    ext t
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨ht,dx,ex⟩ := (belongs hp H t).mp hx
      obtain ⟨_,dy,ey⟩ := (belongs hp H' t).mp hy
      refine ⟨ht,?_,?_⟩
      · have d := dvd_add dx dy
        rw [show A*t.1+2*B*t.2+(A*t.1+2*(-B)*t.2) = 2*A*t.1 by ring] at d
        exact (pr.dvd_or_dvd d).resolve_left nta
      · have d := dvd_add ex ey
        rw [show A*t.2-B*t.1+(A*t.2- -B*t.1) = 2*A*t.2 by ring] at d
        exact (pr.dvd_or_dvd d).resolve_left nta
    · rintro ⟨h,hu,hw⟩
      exact ⟨into_image hp H na t h (dvd_add (dvd_mul_of_dvd_right hu _)
        (dvd_mul_of_dvd_right hw _)),into_image hp H' na t h
          (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hw _))⟩
  have he := Set.ncard_union_add_ncard_inter X Y ((fin n).image _) ((fin n).image _)
  rw [un,inter] at he
  unfold X Y at he
  rw [Set.ncard_image_of_injective _ (inj hp H),Set.ncard_image_of_injective _ (inj hp H')] at he
  omega

private lemma inert {p n : ℕ} (hp : p.Prime) (ht : p ≠ 2)
    (h : ¬(p%8=1 ∨ p%8=3)) : S (p*n) = both p n := by
  let : Fact p.Prime := ⟨hp⟩
  ext v
  refine ⟨fun hv => ⟨hv,?_⟩,fun b => b.1⟩
  have eq : v.1^2+2*v.2^2=((p*n:ℕ):ℤ) := hv
  have e := congrArg (fun t : ℤ => (t:ZMod p)) eq
  push_cast at e
  rw [CharP.cast_eq_zero (ZMod p) p, zero_mul] at e
  have hz : (v.2:ZMod p)=0 := by
    by_contra hw
    apply h
    apply (ZMod.exists_sq_eq_neg_two_iff ht).mp
    refine ⟨(v.1:ZMod p)/(v.2:ZMod p),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hw)]
    linear_combination -e
  rw [hz] at e
  have he : (v.1:ZMod p)^2=0 := by simpa using e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨eq_zero_of_pow_eq_zero he,hz⟩

private lemma two (n : ℕ) : (S (2*n)).ncard = (S n).ncard := by
  have h : (0:ℤ)^2+2*1^2=(↑(2:ℕ):ℤ) := by decide
  have eq : S (2*n) = act 0 1 '' S n := by
    ext t
    rw [belongs Nat.prime_two h]
    refine ⟨fun ht => ⟨ht,?_,?_⟩,fun a => a.1⟩
    · simp
    · have e : t.1^2+2*t.2^2=((2*n:ℕ):ℤ) := ht
      push_cast at e
      have d : (2:ℤ) ∣ t.1^2 := ⟨(n:ℤ)-t.2^2,by linarith⟩
      have := (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow d
      simpa
  rw [eq,Set.ncard_image_of_injective _ (inj Nat.prime_two h)]

end IntegerNorm275

open IntegerNorm275

theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H1_R2.H1 := by
  intro p n hp _
  change ((S (p*n)).ncard : ℤ) + ZMod.χ₈' p *
    (if p ∣ n then ((S (n/p)).ncard:ℤ) else 0) = (1+ZMod.χ₈' p)*((S n).ncard:ℤ)
  have hb := both_card p n hp
  have hbc : ((both p n).ncard:ℤ) = if p ∣ n then ((S (n/p)).ncard:ℤ) else 0 := by
    rw [hb,Nat.cast_ite,Nat.cast_zero]
  rw [← hbc,ZMod.χ₈'_nat_eq_if_mod_eight]
  by_cases ht : p=2
  · subst p
    rw [two]
    norm_num
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr ht
  rw [if_neg (by omega : ¬p%2=0)]
  by_cases h : p%8=1 ∨ p%8=3
  · rw [if_pos h]
    have := split_count (n:=n) hp h
    omega
  · rw [if_neg h,inert hp ht h]
    ring
