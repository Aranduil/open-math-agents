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

private lemma asNorm {p : ℕ} (hp : p.Prime) (mod : p%8=1 ∨ p%8=3) :
    ∃ u v : ℤ, u^2+2*v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr mod
  let r := p.sqrt
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : Fin (r+1) × Fin (r+1) => (z.1.val:ZMod p)+w*z.2.val)
    (by simpa [r] using Nat.lt_succ_sqrt p)
  have bd (a b : Fin (r+1)) : ((a.val:ℤ)-b.val)^2 ≤ p :=
    (sq_le_sq' (by omega) (by omega)).trans (mod_cast Nat.sqrt_le' p : (r:ℤ)^2 ≤ p)
  let X := (k.val:ℤ)-i.val
  let Y := (j.val:ℤ)-l.val
  have pos : 0 < X^2+2*Y^2 := by
    have : X ≠ 0 ∨ Y ≠ 0 := by
      simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff] at hne
      dsimp [X,Y]
      omega
    rcases this with h|h <;> positivity
  obtain ⟨t,ht⟩ : (p:ℤ) ∣ X^2+2*Y^2 := by
    have E : (X:ZMod p) = w*Y := by
      push_cast [X,Y]
      linear_combination -e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [E]
    linear_combination -(Y:ZMod p)^2 * hw
  have pp : (0:ℤ)<p := mod_cast hp.pos
  have h : X^2 < (p:ℤ) := lt_of_le_of_ne (bd k i) fun g =>
    (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨X, g ▸ sq X⟩
  have lo : 0 < t := by nlinarith
  have lt : t < 3 := by nlinarith [show Y^2 ≤ (p:ℤ) from bd j l]
  interval_cases t
  · exact ⟨X,Y,by linarith⟩
  · obtain ⟨q,hq⟩ := Int.prime_two.dvd_of_dvd_pow (⟨p-Y^2,by linarith⟩ : (2:ℤ) ∣ X^2)
    rw [hq] at ht
    exact ⟨Y,q,by linarith⟩

private def S (m : ℕ) := {t : ℤ × ℤ | t.1^2+2*t.2^2=(m:ℤ)}
private def both (p n : ℕ) := {t ∈ S (p*n) | (p:ℤ) ∣ t.1 ∧ (p:ℤ) ∣ t.2}
private def act (A B : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A*v.1-2*B*v.2,B*v.1+A*v.2)

private lemma fin (m : ℕ) : (S m).Finite := by
  apply (Set.finite_Icc (-(m:ℤ),-(m:ℤ)) (m,m)).subset
  rintro t (h : _ = (m:ℤ))
  have := Int.natAbs_le_self_sq t.1
  have := Int.natAbs_le_self_sq t.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> dsimp <;> omega

private lemma both_card {p : ℕ} (n : ℕ) (hp : p.Prime) :
    ((both p n).ncard:ℤ) = if p ∣ n then ((S (n/p)).ncard:ℤ) else 0 := by
  have ne : (p:ℤ) ≠ 0 := mod_cast hp.ne_zero
  have key : both p n = (fun u : ℤ × ℤ => ((p:ℤ)*u.1,(p:ℤ)*u.2)) ''
      {u | (p:ℤ)*(u.1^2+2*u.2^2)=n} := by
    ext t
    constructor
    · rintro ⟨h : _ = ((p*n:ℕ):ℤ),⟨u,hu⟩,⟨v,hv⟩⟩
      rw [hu,hv,Nat.cast_mul] at h
      exact ⟨(u,v),mul_left_cancel₀ ne (by linear_combination h),(Prod.ext hu hv).symm⟩
    · rintro ⟨u,h : _ = _,rfl⟩
      exact ⟨show _ = ((p*n:ℕ):ℤ) by push_cast; linear_combination (p:ℤ)*h,
        dvd_mul_right _ _,dvd_mul_right _ _⟩
  rw [key,Set.ncard_image_of_injective _ fun a b e => by
    simpa [Prod.ext_iff,hp.ne_zero] using e]
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    simp [S,hp.ne_zero]
  · suffices {u : ℤ × ℤ | (p:ℤ)*(u.1^2+2*u.2^2)=n} = ∅ by simp [this]
    exact Set.eq_empty_of_forall_notMem fun u (e : _ = _) =>
      h (Int.natCast_dvd_natCast.mp ⟨_,e.symm⟩)

private lemma inj {A B : ℤ} {p : ℕ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ)) :
    Function.Injective (act A B) := by
  intro a b e
  have ne : (p:ℤ) ≠ 0 := mod_cast hp.ne_zero
  obtain ⟨e,f⟩ := Prod.mk.inj e
  exact Prod.ext (mul_left_cancel₀ ne (by linear_combination A*e+2*B*f+(b.1-a.1)*H))
    (mul_left_cancel₀ ne (by linear_combination A*f-B*e+(b.2-a.2)*H))

private lemma belongs {A B : ℤ} {p n : ℕ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ))
    (v : ℤ × ℤ) :
    v ∈ act A B '' S n ↔ v ∈ S (p*n) ∧
      (p:ℤ) ∣ A*v.1+2*B*v.2 ∧ (p:ℤ) ∣ A*v.2-B*v.1 := by
  have ne : (p:ℤ) ≠ 0 := mod_cast hp.ne_zero
  constructor
  · rintro ⟨t,h : _ = _,rfl⟩
    refine ⟨show _ = ((p*n:ℕ):ℤ) by push_cast [act]; rw [← H,← h]; ring,
      ⟨t.1,?_⟩,⟨t.2,?_⟩⟩ <;> rw [← H] <;> dsimp [act] <;> ring
  · rintro ⟨he : _ = ((p*n:ℕ):ℤ),⟨u,hu⟩,⟨w,hw⟩⟩
    push_cast at he
    have h₁ : A*u-2*B*w=v.1 := mul_left_cancel₀ ne (by linear_combination v.1*H-A*hu+2*B*hw)
    have h₂ : B*u+A*w=v.2 := mul_left_cancel₀ ne (by linear_combination v.2*H-B*hu-A*hw)
    exact ⟨(u,w),mul_left_cancel₀ ne
      (by linear_combination he-u*hu-2*w*hw+v.1*h₁+v.2*2*h₂),Prod.ext h₁ h₂⟩

private lemma into_image {p n : ℕ} {A B : ℤ} (hp : p.Prime) (H : A^2+2*B^2=(p:ℤ))
    (na : ¬(p:ℤ) ∣ A) (t : ℤ × ℤ) (ht : t ∈ S (p*n))
    (d : (p:ℤ) ∣ A*t.1+2*B*t.2) : t ∈ act A B '' S n := by
  refine (belongs hp H t).mpr ⟨ht,d,
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ?_).resolve_left na⟩
  obtain ⟨v,hv⟩ := d
  exact ⟨t.2-B*v,by linear_combination t.2*H-B*hv⟩

private lemma split_count {p n : ℕ} (hp : p.Prime) (hm : p%8=1 ∨ p%8=3) :
    (S (p*n)).ncard + (both p n).ncard = 2*(S n).ncard := by
  obtain ⟨A,B,H⟩ := asNorm hp hm
  have H' : A^2+2*(-B)^2=(p:ℤ) := by rw [neg_sq,H]
  have pr := Nat.prime_iff_prime_int.mp hp
  have na : ¬(p:ℤ) ∣ A := fun d => by
    have a : A ≠ 0 := by
      rintro rfl
      norm_num at H
      omega
    have := Int.le_of_dvd (sq_pos_of_ne_zero a) (pow_dvd_pow_of_dvd d 2)
    have : (1:ℤ) < p := mod_cast hp.one_lt
    nlinarith [sq_nonneg B]
  have nta : ¬(p:ℤ) ∣ 2*A := fun h => na <| (pr.dvd_or_dvd h).resolve_left fun d => by
    have := Int.le_of_dvd two_pos d
    have := hp.two_le
    omega
  have un : act A B '' S n ∪ act A (-B) '' S n = S (p*n) := by
    refine Set.Subset.antisymm (Set.union_subset (fun _ h => ((belongs hp H _).mp h).1)
      fun _ h => ((belongs hp H' _).mp h).1) fun t (ht : _ = ((p*n:ℕ):ℤ)) => ?_
    exact (pr.dvd_or_dvd (show (p:ℤ) ∣ (A*t.1+2*B*t.2)*(A*t.1+2*(-B)*t.2) from
      ⟨A^2*n-2*t.2^2, by push_cast at ht; linear_combination A^2*ht-2*t.2^2*H⟩)).imp
      (into_image hp H na t ht) (into_image hp H' na t ht)
  have inter : act A B '' S n ∩ act A (-B) '' S n = both p n := by
    ext t
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨ht,dx,ex⟩ := (belongs hp H t).mp hx
      obtain ⟨_,dy,ey⟩ := (belongs hp H' t).mp hy
      refine ⟨ht,(pr.dvd_or_dvd ?_).resolve_left nta,(pr.dvd_or_dvd ?_).resolve_left nta⟩
      · convert dvd_add dx dy using 1
        ring
      · convert dvd_add ex ey using 1
        ring
    · rintro ⟨h,hu,hw⟩
      exact ⟨into_image hp H na t h (dvd_add (hu.mul_left _) (hw.mul_left _)),
        into_image hp H' na t h (dvd_add (hu.mul_left _) (hw.mul_left _))⟩
  have he := Set.ncard_union_add_ncard_inter _ _
    ((fin n).image (act A B)) ((fin n).image (act A (-B)))
  rw [un,inter,Set.ncard_image_of_injective _ (inj hp H),
    Set.ncard_image_of_injective _ (inj hp H')] at he
  omega

private lemma inert {p n : ℕ} (hp : p.Prime) (ht : p ≠ 2)
    (h : ¬(p%8=1 ∨ p%8=3)) : S (p*n) = both p n := by
  let : Fact p.Prime := ⟨hp⟩
  ext v
  refine ⟨fun (hv : _ = ((p*n:ℕ):ℤ)) => ⟨hv,?_⟩,And.left⟩
  have e := congrArg (Int.cast : ℤ → ZMod p) hv
  simp at e
  have hz : (v.2:ZMod p)=0 := by
    by_contra hw
    refine h ((ZMod.exists_sq_eq_neg_two_iff ht).mp ⟨v.1/v.2,?_⟩)
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hw)]
    linear_combination -e
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨by simpa [hz] using e,hz⟩

private lemma two (n : ℕ) : (S (2*n)).ncard = (S n).ncard := by
  have h : (0:ℤ)^2+2*1^2=(2:ℕ) := rfl
  have eq : S (2*n) = act 0 1 '' S n := by
    ext t
    rw [belongs Nat.prime_two h]
    refine ⟨fun (ht : _ = ((2*n:ℕ):ℤ)) => ⟨ht,by simp,?_⟩,And.left⟩
    push_cast at ht
    simpa using Int.prime_two.dvd_of_dvd_pow (⟨n-t.2^2,by linarith⟩ : (2:ℤ) ∣ t.1^2)
  rw [eq,Set.ncard_image_of_injective _ (inj Nat.prime_two h)]

end IntegerNorm275

open IntegerNorm275 in
theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H1_R2.H1 := by
  intro p n hp _
  show ((S (p*n)).ncard : ℤ) + _ * (if p ∣ n then ((S (n/p)).ncard:ℤ) else 0) =
    _ * ((S n).ncard:ℤ)
  rw [← both_card n hp,ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs with h0 h
  · obtain rfl := (Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr h0)
    simp [two]
  · have := split_count (n:=n) hp h
    omega
  · rw [inert hp (by omega) h]
    ring
