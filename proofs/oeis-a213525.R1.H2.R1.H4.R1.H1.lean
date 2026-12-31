import OMAReductions.R_oeis_a213525_R1_H2_R1_H4_R1

/-!
# A213525: Eisenstein norm sieve and unbounded delays
Credit: @retiredrats
Source: https://oeis.org/A213525

The box argument is adapted from our earlier A003679 proof, with a
related argument by @StarrySky123123 at
https://github.com/lefttosolve2/open-math-agents/pull/371494 .
The final construction prescribes the exact number of upper levels
that fail the norm test on arbitrarily large representable inputs.
-/
namespace Delay213

private theorem pair (d w : ℕ) (hd : 0 < d) (hw : d ∣ w^2+w+1) :
    ∃ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) ∧ X^2 ≤ (d:ℤ) ∧ Y^2 ≤ (d:ℤ) ∧
      (d:ℤ) ∣ X^2+X*Y+Y^2 := by
  let : NeZero d := ⟨hd.ne'⟩
  let r := d.sqrt
  let F : Fin (r+1) × Fin (r+1) → ZMod d := fun t => t.1.val + (w : ZMod d)*t.2.val
  have more : Fintype.card (ZMod d) < Fintype.card (Fin (r+1) × Fin (r+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact Nat.lt_succ_sqrt' d
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F more
  let X := (k.val : ℤ) - i.val
  let Y := (j.val : ℤ) - l.val
  have bound (a b : Fin (r+1)) : ((a.val:ℤ)-b.val)^2 ≤ d := by
    have h : (r:ℤ)^2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
    have h₁ : 0 ≤ (r:ℤ) + ((a.val:ℤ)-b.val) := by omega
    have h₂ : 0 ≤ (r:ℤ) - ((a.val:ℤ)-b.val) := by omega
    linarith only [h, mul_nonneg h₁ h₂]
  refine ⟨X,Y,?_,bound _ _,bound _ _,?_⟩
  · by_contra! h
    dsimp [X,Y] at h
    exact ne (Prod.ext (Fin.ext (show i.val = k.val by omega)) (Fin.ext (show j.val = l.val by omega)))
  · have he : (X : ZMod d) = (w : ZMod d) * (Y : ZMod d) := by
      dsimp [X,Y]
      push_cast
      dsimp [F] at e
      linear_combination -e
    have hw' := (ZMod.natCast_eq_zero_iff _ d).mpr hw
    push_cast at hw'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he]
    linear_combination (Y : ZMod d)^2 * hw'

private theorem notTwo (d w : ℕ) (hw : d ∣ w^2+w+1) (x y : ℤ) :
    x^2+x*y+y^2 ≠ 2*(d:ℤ) := by
  have odd : ¬ 2 ∣ d := by
    intro h
    have he := (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_trans h hw)
    push_cast at he
    exact (by decide : ∀ a : ZMod 2, a^2+a+1 ≠ 0) w he
  have nd : (d:ZMod 4) ≠ 0 ∧ (d:ZMod 4) ≠ 2 := by
    have he : d%4 = 1 ∨ d%4 = 3 := by omega
    rcases he with h|h
    · have hh : (d:ZMod 4) = (1:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [hh]; decide
    · have hh : (d:ZMod 4) = (3:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [hh]; decide
  intro h
  have hh := congrArg (fun t : ℤ => (t : ZMod 4)) h
  push_cast at hh
  exact (by decide : ∀ a b c : ZMod 4, (c ≠ 0 ∧ c ≠ 2) → a^2 + a*b + b^2 ≠ 2*c) x y d nd hh

private theorem fromRoot (d w : ℕ) (hd : 0 < d) (hw : d ∣ w^2+w+1) :
    ∃ v u : ℤ, (d:ℤ)=v^2+v*u+u^2 := by
  obtain ⟨x,y,h,hx,hy,k,e⟩ := pair d w hd hw
  have pos : 0 < x^2+x*y+y^2 := by
    rcases h with h|h
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg (x+2*y)]
    · linarith only [sq_pos_of_ne_zero h, sq_nonneg (2*x+y)]
  have up : x^2+x*y+y^2 ≤ 3*(d:ℤ) := by linarith only [hx,hy,sq_nonneg (x-y)]
  have h₁ : 1 ≤ k := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℤ) by omega) (show k ≤ 0 by omega)
    omega
  have h₃ : k ≤ 3 := by
    by_contra! h'
    nlinarith [show (0:ℤ)<d by omega]
  interval_cases k
  · exact ⟨x,y,by linarith⟩
  · exact (notTwo d w hw x y (by linarith)).elim
  · exact ⟨x,0,by linarith only [e, hx, hy, sq_nonneg (x-y)]⟩

theorem splitPrime (p : ℕ) (hp : p.Prime) (hm : p%3 ≠ 2) :
    ∃ v w : ℤ, (p:ℤ)=v^2+v*w+w^2 := by
  by_cases h : p = 3
  · exact ⟨1,1,by rw [h];norm_num⟩
  have h3 : p%3 ≠ 0 :=
    fun e => h ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero e))
  let : Fact p.Prime := ⟨hp⟩
  have dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units];omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 dvd
  have hu3 : (u : ZMod p)^3=1 := by
    rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp (by rw [hu])]
    rfl
  have hne : (u : ZMod p) ≠ 1 := by
    intro e
    have : u = 1 := Units.ext e
    simp [this] at hu
  have eq : (u:ZMod p)^2 + u + 1 = 0 := by
    apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*(u^2+(u:ZMod p)+1)=0 by
      linear_combination hu3)).resolve_left
    exact sub_ne_zero.mpr hne
  apply fromRoot p (u : ZMod p).val hp.pos
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rwa [ZMod.natCast_zmod_val]

theorem inert (p : ℕ) (hp : p.Prime) (hm : p%3=2) (v w : ℤ)
    (hd : (p:ℤ) ∣ v^2+v*w+w^2) : (p:ℤ) ∣ v ∧ (p:ℤ) ∣ w := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  have eq : (v:ZMod p)^3 = (w:ZMod p)^3 := by
    linear_combination ((v:ZMod p)-w)*hd
  have restore (x : ZMod p) : (x^3)^(2*(p/3)+1) = x := by
    rw [← pow_mul,show 3*(2*(p/3)+1)=p-1+p by omega,pow_add,ZMod.pow_card]
    by_cases h : x = 0
    · simp [h]
    · rw [ZMod.pow_card_sub_one_eq_one h,one_mul]
  have same : (v:ZMod p) = (w:ZMod p) := by
    calc
      _ = _ := (restore (v:ZMod p)).symm
      _ = _ := by rw [eq, restore]
  rw [same] at hd
  have nd : (3:ZMod p) ≠ 0 := by
    have h0 : ¬ p ∣ 3 := fun h =>
      (show (3:ℕ) ≠ p by omega) ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have ez : (3:ZMod p)*(w:ZMod p)^2 = 0 := by linear_combination hd
  have zw : (w:ZMod p)=0 := by simpa using (mul_eq_zero.mp ez).resolve_left nd
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (same.trans zw),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zw⟩

theorem products (m : ℕ) (pos : 0 < m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → p%3 ≠ 2) : ∃ v w : ℤ, (m:ℤ)=v^2+v*w+w^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=1
    · exact ⟨1,0,by rw [hm];norm_num⟩
    obtain ⟨p,hp,t,rfl⟩ := Nat.exists_prime_and_dvd hm
    obtain ⟨a,b,e⟩ := splitPrime p hp (good p hp (dvd_mul_right _ _))
    have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
    obtain ⟨v,w,f⟩ := ih t (lt_mul_of_one_lt_left ht hp.one_lt) ht
      (fun q hq h => good q hq (dvd_mul_of_dvd_right h p))
    exact ⟨a*v-b*w,a*w+b*v+b*w,by rw [Nat.cast_mul,e,f];ring⟩

theorem criterion : OMA.R_oeis_a213525_R1_H2_R1_H4_R1.H1 := by
  intro m
  constructor
  · induction m using Nat.strong_induction_on with
    | h m ih =>
      rintro ⟨v,w,e⟩
      by_cases hm : m = 0
      · exact ⟨0,1,by decide,by simp [hm],fun p hp h => (hp.not_dvd_one h).elim⟩
      by_cases hg : ∀ p : ℕ, p.Prime → p ∣ m → p%3 ≠ 2
      · exact ⟨1,m,by omega,by simp,hg⟩
      push Not at hg
      obtain ⟨p,hp,hd,he⟩ := hg
      have dv : (p:ℤ) ∣ v^2+v*w+w^2 := e ▸ Int.natCast_dvd_natCast.mpr hd
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert p hp he v w dv
      let k := a^2+a*b+b^2
      have hk : 0 ≤ k := by unfold k;nlinarith [sq_nonneg (a+b)]
      have eq : m = p^2*k.toNat := by
        zify
        rw [Int.toNat_of_nonneg hk]
        unfold k
        linear_combination e
      have st : 0 < k.toNat := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at eq
        contradiction
      have lt : k.toNat < m := by
        rw [eq]
        exact lt_mul_of_one_lt_left st (by nlinarith [hp.two_le])
      obtain ⟨d,t,ht,et,hf⟩ := ih _ lt ⟨a,b,Int.toNat_of_nonneg hk⟩
      exact ⟨p*d,t,ht,by rw [eq,et];ring,hf⟩
  · rintro ⟨d,t,ht,rfl,h⟩
    obtain ⟨a,b,e⟩ := products t ht h
    exact ⟨d*a,d*b,by rw [Nat.cast_mul,Nat.cast_pow,e];ring⟩

/-- Choose one independent prime square per forbidden level. -/
theorem assign (L : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ j : ℕ, 1 ≤ j → j ≤ L →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p%3=2 ∧ p^2 ∣ M ∧
        84*j*r+49*j^2 ≡ 15*j+p [MOD p^2] := by
  induction L with
  | zero => exact ⟨1,0,by decide,by intro j hl hu;omega⟩
  | succ L ih =>
    obtain ⟨M,r,hm,f⟩ := ih
    let j := L+1
    obtain ⟨p,large,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq
      (M+84*j+3) (by decide : 3 ≠ 0) (by decide : Nat.Coprime 2 3)
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have cop : (84*j).Coprime (p^2) :=
      (Nat.coprime_of_lt_prime (by unfold j;omega) (by omega) hp).symm.pow_right _
    let a := ZMod.unitOfCoprime _ cop
    let b : ZMod (p^2) := ((15*j+p:ℕ) : ZMod (p^2)) - ((49*j^2:ℕ) : ZMod (p^2))
    let c : ZMod (p^2) := (↑a⁻¹ : ZMod (p^2)) * b
    have hc : 84*j*c.val + 49*j^2 ≡ 15*j+p [MOD p^2] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
      change (a : ZMod (p^2)) * (↑a⁻¹ * b) + ((49*j^2:ℕ) : ZMod (p^2)) = _
      rw [← mul_assoc,Units.mul_inv,one_mul]
      exact sub_add_cancel _ _
    have co : M.Coprime (p^2) :=
      (Nat.coprime_of_lt_prime hm.ne' (by omega) hp).symm.pow_right _
    obtain ⟨t,ht,hs⟩ := Nat.chineseRemainder co r c.val
    refine ⟨M*p^2,t,mul_pos hm (pow_pos hp.pos _),?_⟩
    intro i hi hL
    by_cases top : i=j
    · subst i
      exact ⟨p,hp,by omega,he,dvd_mul_left _ _,((hs.mul_left _).add_right _).trans hc⟩
    obtain ⟨q,hq,lo,eq,dq,ev⟩ := f i hi (by unfold j at top;omega)
    exact ⟨q,hq,lo,eq,dvd_mul_of_dvd_left dq _,
      (((ht.of_dvd dq).mul_left _).add_right _).trans ev⟩

theorem obstruction {p j t a : ℕ} (hp : p.Prime) (lo : 2 < p) (hm : p%3=2)
    (ha : p^2 ∣ a) (he : 84*j*t+49*j^2 ≡ 15*j+p [MOD p^2]) (v w : ℤ)
    (e : 2*(v^2+v*w+w^2)+84*(j:ℤ)*t+49*(j:ℤ)^2 = 2*(a:ℤ)^2+15*j) : False := by
  have d := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr he)
  push_cast at d
  have da : (p:ℤ)^2 ∣ (a:ℤ) := by exact_mod_cast ha
  have dz : (p:ℤ)^2 ∣ 2*(v^2+v*w+w^2)+p := by
    have dd := dvd_add d (dvd_mul_of_dvd_right (dvd_pow da (by decide : (2:ℕ) ≠ 0)) 2)
    rw [show 2*(v^2+v*w+w^2)+(p:ℤ) =
      15*(j:ℤ)+p-(84*(j:ℤ)*t+49*(j:ℤ)^2)+2*(a:ℤ)^2 by linarith only [e]]
    exact dd
  have dv : (p:ℤ) ∣ 2*(v^2+v*w+w^2) :=
    (dvd_add_left (dvd_refl (p:ℤ))).mp (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ)≠0)) dz)
  have nd : ¬(p:ℤ) ∣ 2 := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide) lo
  have dp := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp dv).resolve_left nd
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := inert p hp hm v w dp
  have dn : (p:ℤ)^2 ∣ 2*((p*x)^2+(p*x)*(p*y)+(p*y)^2) :=
    ⟨2*(x^2+x*y+y^2),by ring⟩
  have bad : (p:ℤ)^2 ∣ (p:ℤ) := (dvd_add_right dn).mp dz
  have h : p^2 ∣ p := by exact_mod_cast bad
  nlinarith [Nat.le_of_dvd hp.pos h]

/- For any L and lower bound B we get a solution at level s,
the top admissible level is s+7L, and all L higher levels fail even
before the sign and positivity checks. Thus no fixed lookback works. -/
set_option maxHeartbeats 1200000 in
theorem delay (L B : ℕ) :
    ∃ n : ℕ, B < n ∧ ∃ s a : ℤ, 0 ≤ a ∧ a ≤ s ∧ 3 ∣ s-a ∧
      6*(n:ℤ)+15*s = 7*s^2+14*a^2 ∧
      7*(s+7*L)^2 ≤ 6*(n:ℤ)+15*(s+7*L) ∧
      6*(n:ℤ)+15*(s+7*L+7) < 7*(s+7*L+7)^2 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ L → ¬ ∃ v w : ℤ,
        6*(n:ℤ)+15*(s+7*j) = 7*(s+7*j)^2+14*(v^2+v*w+w^2) := by
  obtain ⟨M,r,hm,crt⟩ := assign L
  let z := M*(B+84*L*r+49*L^2+42*r+1)
  let b := 7*(2*L+1)*z
  let a := 3*b
  let t := a*z+r
  let n := 42*t^2+21*b^2-15*t
  have big : B+84*L*r+49*L^2+42*r+1 ≤ z :=
    Nat.le_mul_of_pos_left _ hm
  have zpos : 1 ≤ z := by omega
  have za : z ≤ a := by
    unfold a b
    have le := Nat.le_mul_of_pos_left z (show 0 < 7*(2*L+1) by positivity)
    omega
  have tt : a ≤ t := by
    have le := Nat.le_mul_of_pos_right a zpos
    unfold t
    omega
  have pos : 0 < t := by omega
  have lower : 15*t ≤ 42*t^2+21*b^2 := by nlinarith
  have bn : B < n := by
    unfold n
    have : B < t := by omega
    nlinarith [Nat.sub_add_cancel lower]
  have en : (n:ℤ)+15*(t:ℤ)=42*(t:ℤ)^2+21*(b:ℤ)^2 := by
    exact_mod_cast Nat.sub_add_cancel lower
  have ea : (a:ℤ) = 3*b := by unfold a;push_cast;rfl
  have eq : 6*(n:ℤ)+15*(6*(t:ℤ)) = 7*(6*(t:ℤ))^2+14*(a:ℤ)^2 := by
    rw [ea]
    linear_combination 6*en
  have balance : 2*(a:ℤ)^2 = 42*(2*(L:ℤ)+1)*((t:ℤ)-r) := by
    unfold t a b
    push_cast
    ring
  refine ⟨n,bn,6*t,a,by omega,by omega,by omega,eq,?_,?_,?_⟩
  · have gap : (84:ℤ)*L*r+49*(L:ℤ)^2+42*r+1 ≤ t := by
      exact_mod_cast (show 84*L*r+49*L^2+42*r+1 ≤ t by omega)
    linarith only [eq,balance,gap,show (0:ℤ)≤L by omega,show (0:ℤ)≤t by omega]
  · linarith only [eq,balance,show (0:ℤ)≤L by omega,show (0:ℤ)≤t by omega,
      show (0:ℤ) ≤ r by omega,show (0:ℤ) ≤ (L:ℤ)*r by positivity,sq_nonneg (L:ℤ)]
  · rintro j jl ju ⟨v,w,e⟩
    obtain ⟨p,hp,lo,mod3,pM,hc⟩ := crt j jl ju
    have mz : M ∣ z := dvd_mul_right _ _
    have ma : M ∣ a := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right mz _) _
    have tr : t ≡ r [MOD M] := by
      have h : a*z ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right mz _)
      simpa only [zero_add] using h.add_right r
    have ht : 84*j*t+49*j^2 ≡ 15*j+p [MOD p^2] :=
      (((tr.of_dvd pM).mul_left _).add_right _).trans hc
    exact obstruction hp lo mod3 (dvd_trans pM ma) ht v w (by linarith only [eq,e])

end Delay213

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1_H4_R1.H1 := Delay213.criterion
