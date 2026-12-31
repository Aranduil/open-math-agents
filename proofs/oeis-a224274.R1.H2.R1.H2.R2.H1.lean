import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R2

/-
# A224274: cubic-precision cancellation, including p=3

Credit: @retiredrats
Source: https://oeis.org/A224274
For a(n) as a single binomial coefficient, after @EuclidesPinheiro:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a224274.R1.H2.R1.lean#L16-L26 (via LTS Wiki)
For the stripping target, see @teamwong111:
-- Source: https://lefttosolve.com/p/oeis-a224274 (via LTS Wiki)

Pair i with n-i in the p-free part of the factorial ratio. The
denominator i(n-i) then changes by exactly 12n^2. Quadratic terms
in this perturbation vanish modulo r^3 for r=p^e dividing n.
Doubling permutes the summation set, so 3n^2 times the inverse sum
vanishes. The factor 12 avoids having to invert 3.
-/
namespace Strip224274
open Finset OMA.S_oeis_a224274

theorem closed_form (n : ℕ) (hn : 0 < n) :
    a n = (4*n-1).choose (n-1) := by
  have h := Nat.add_one_mul_choose_eq (4*n-1) (n-1)
  rw [show 4*n-1+1=4*n by omega,show n-1+1=n by omega] at h
  have e : (4*n).choose n=4*(4*n-1).choose (n-1) := by
    apply Nat.eq_of_mul_eq_mul_left hn
    nlinarith only [h]
  rw [a,e,Nat.mul_div_cancel_left _ (by decide)]

theorem prod_formula (n : ℕ) (hn : 0 < n) :
    (∏ i ∈ Ico 1 n, (3*n+i)) = (∏ i ∈ Ico 1 n, i)*a n := by
  rw [closed_form n hn,prod_Ico_eq_prod_range,prod_Ico_eq_prod_range]
  have t := Nat.ascFactorial_eq_factorial_mul_choose (3*n) (n-1)
  rw [Nat.ascFactorial_eq_prod_range,Nat.factorial_eq_prod_range_add_one,
    show 3*n+(n-1)=4*n-1 by omega] at t
  simpa [add_comm,add_left_comm,add_assoc] using t

theorem divisible_block (p m t : ℕ) (hp : 0 < p) :
   (∏ i ∈ (Ico 1 (p*m)).filter (fun i => p ∣ i), (p*t+i)) =
     p^(m-1) * ∏ j ∈ Ico 1 m, (t+j) := by
  have s : (Ico 1 (p*m)).filter (fun i => p ∣ i) =
      (Ico 1 m).image (fun j => p*j) := by
    ext i
    simp only [mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,j,rfl⟩
      exact ⟨j,⟨by by_contra! l;rw [show j=0 by omega,mul_zero] at a;omega,
          (Nat.mul_lt_mul_left hp).mp b⟩,rfl⟩
    · rintro ⟨j,⟨l,u⟩,rfl⟩
      exact ⟨⟨by exact Nat.mul_pos hp l,Nat.mul_lt_mul_of_pos_left u hp⟩,dvd_mul_right _ _⟩
  rw [s,prod_image]
  · simp_rw [← Nat.mul_add]
    rw [prod_mul_distrib,prod_const,Nat.card_Ico]
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp

theorem ratio (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    let s := (Ico 1 (p*m)).filter (fun i => ¬p ∣ i)
    (∏ i ∈ s, i)*a (p*m) = (∏ i ∈ s, (3*(p*m)+i))*a m := by
  intro s
  have h := prod_formula (p*m) (Nat.mul_pos hp hm)
  have g := divisible_block p m 0 hp
  simp only [Nat.mul_zero,zero_add] at g
  rw [← prod_filter_mul_prod_filter_not (Ico 1 (p*m)) (fun i => p ∣ i) (fun i => 3*(p*m)+i),
      ← prod_filter_mul_prod_filter_not (Ico 1 (p*m)) (fun i => p ∣ i) (fun i => i),g] at h
  have f := divisible_block p m (3*m) hp
  rw [show p*(3*m)=3*(p*m) by ring,prod_formula _ hm] at f
  rw [f] at h
  have t : 0 < p^(m-1)*(∏ i ∈ Ico 1 m, i) := by
    exact Nat.mul_pos (by positivity) (prod_pos fun i hi => (mem_Ico.mp hi).1)
  apply Nat.eq_of_mul_eq_mul_left t
  unfold s
  nlinarith only [h]

theorem perturb {m : ℕ} (s : Finset ℕ) (f : ℕ → ZMod m) (c : ZMod m)
    (unit : ∀ i ∈ s, IsUnit (f i)) (nil : c^2=0) :
    (∏ i ∈ s, (f i+c)) = (∏ i ∈ s, f i)*(1+c*∑ i ∈ s, (f i)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have u := ZMod.mul_inv_of_unit (f x) (unit x (mem_insert_self _ _))
    rw [prod_insert hx,prod_insert hx,sum_insert hx,ih (fun i hi => unit i (mem_insert_of_mem hi))]
    let P := ∏ i ∈ s, f i
    let S := ∑ i ∈ s, (f i)⁻¹
    change (f x+c)*(P*(1+c*S))=f x*P*(1+c*((f x)⁻¹+S))
    linear_combination P*S*nil-P*c*u

theorem doubled {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 0 < n)
    (dvd : p ∣ n) (co : n.Coprime 2) :
    let s := (Ico 1 n).filter (fun i => ¬ p ∣ i)
    Set.BijOn (fun i => (2*i)%n) (↑s : Set ℕ) (↑s : Set ℕ) := by
  intro s
  have hm : Set.MapsTo (fun i => (2*i)%n) (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i h
    have ni := (mem_filter.mp h).2
    have nz : ¬ p ∣ ((2*i)%n) := fun u => ni ((hp.dvd_mul.mp ((Nat.dvd_mod_iff dvd).mp u)).resolve_left
      (fun d => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)))
    have pos : 0 < ((2*i)%n) := Nat.pos_of_ne_zero (fun e => nz (by rw [e];exact dvd_zero _))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,Nat.mod_lt _ hn⟩,nz⟩
  apply (s.finite_toSet.injOn_iff_bijOn_of_mapsTo hm).mp
  intro i hi j hj e
  have mod : 2*i ≡ 2*j [MOD n] := e
  exact (Nat.ModEq.cancel_left_of_coprime co mod).eq_of_lt_of_lt
    (mem_Ico.mp (mem_filter.mp hi).1).2 (mem_Ico.mp (mem_filter.mp hj).1).2

theorem reflection {p n : ℕ} (dvd : p ∣ n) :
    let s := (Ico 1 n).filter (fun i => ¬ p ∣ i)
    ∀ i ∈ s, n-i ∈ s := by
  intro s i hi
  obtain ⟨j,k⟩ := mem_filter.mp hi
  obtain ⟨a,b⟩ := mem_Ico.mp j
  refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),fun d => k ?_⟩
  have f := Nat.dvd_sub dvd d
  rwa [show n-(n-i)=i by omega] at f

theorem square_sum (n r : ℕ) (dr : r ∣ n) (s : Finset ℕ)
    (maps : Set.BijOn (fun i => (2*i)%n) (↑s : Set ℕ) (↑s : Set ℕ))
    (unit : ∀ i ∈ s, IsUnit (i : ZMod (r^3)))
    (ref : ∀ i ∈ s, n-i ∈ s) (lt : ∀ i ∈ s, i<n) :
    let z : ZMod (r^3) := n
    let f := fun i : ℕ => (i:ZMod (r^3))*(z-(i:ZMod (r^3)))
    12*z^2*(∑ i ∈ s, (f i)⁻¹) = 0 := by
  intro z f
  have nz : z^3=0 := by change (n:ZMod (r^3))^3=0;rw [← Nat.cast_pow];exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd dr 3)
  have fu (i : ℕ) (h : i ∈ s) : IsUnit (f i) := by
    have u := unit _ (ref i h)
    rw [Nat.cast_sub (lt _ h).le] at u
    exact (unit i h).mul u
  have scaled (j i : ℕ) (hj : j ≡ 2*i [MOD n]) : z^2*f j=4*z^2*f i := by
    have zt : z^2*(j:ZMod (r^3))^2 = z^2*(2*(i:ZMod (r^3)))^2 := by
      have t := (hj.pow 2).mul_left' (n^2)
      rw [show n^2*n=n^3 by ring] at t
      have t := t.of_dvd (pow_dvd_pow_of_dvd dr 3)
      have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr t
      push_cast at e
      exact e
    unfold f
    linear_combination -zt+((j:ZMod (r^3))-4*i)*nz
  have eq (i : ℕ) (hi : i ∈ s) : z^2*(f i)⁻¹=4*z^2*(f ((2*i)%n))⁻¹ := by
    let j := (2*i)%n
    have hj : j ∈ s := maps.mapsTo hi
    have t := scaled j i (Nat.mod_modEq _ _)
    have u := ZMod.mul_inv_of_unit _ (fu i hi)
    have v := ZMod.mul_inv_of_unit _ (fu j hj)
    change z^2*(f i)⁻¹=4*z^2*(f j)⁻¹
    linear_combination (f i)⁻¹*(f j)⁻¹*t-z^2*(f i)⁻¹*v+4*z^2*(f j)⁻¹*u
  have tot : z^2*(∑ i ∈ s, (f i)⁻¹)=(4*z^2)*(∑ i ∈ s, (f i)⁻¹) := by
    rw [mul_sum,mul_sum]
    exact sum_nbij _ maps.mapsTo maps.injOn maps.surjOn eq
  linear_combination -4*tot

theorem product_step {p n r : ℕ} (dr : r ∣ n) (hp : p.Prime) (ho : p ≠ 2) (hn : 0 < n)
    (dvd : p ∣ n) (co : n.Coprime 2)
    (cycle : ∀ i : ℕ, ¬p ∣ i → i.Coprime r) :
    let s := (Ico 1 n).filter (fun i => ¬p ∣ i)
    (∏ i ∈ s, (3*n+i)) ≡ (∏ i ∈ s, i) [MOD r^3] := by
  intro s
  let z : ZMod (r^3) := n
  let f := fun i : ℕ => (i:ZMod (r^3))*(z-(i:ZMod (r^3)))
  have lt (i : ℕ) (h : i ∈ s) : i<n := (mem_Ico.mp (mem_filter.mp h).1).2
  have unit (i : ℕ) (h : i ∈ s) : IsUnit (i:ZMod (r^3)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((cycle i (mem_filter.mp h).2).pow_right _)
  have ref : ∀ i ∈ s, n-i ∈ s := reflection dvd
  have fu (i : ℕ) (h : i ∈ s) : IsUnit (f i) := by
    have u := unit _ (ref i h)
    rw [Nat.cast_sub (lt _ h).le] at u
    exact (unit i h).mul u
  have zero : z^3=0 := by change (n:ZMod (r^3))^3=0;rw [← Nat.cast_pow];exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd dr 3)
  have nil : (12*z^2)^2=0 := by linear_combination 144*z*zero
  have sym (x : ZMod (r^3)) :
      (∏ i ∈ s, (x+(i:ZMod (r^3))))^2 = ∏ i ∈ s, ((x+(i:ZMod (r^3)))*(x+(z-(i:ZMod (r^3))))) := by
    rw [pow_two,prod_mul_distrib]
    congr 1
    have inv (i : ℕ) (h : i ∈ s) : n-(n-i)=i := by have := lt i h;omega
    symm
    exact prod_nbij' (fun i => n-i) (fun i => n-i) ref ref inv inv
      (fun i hi => by rw [Nat.cast_sub (lt _ hi).le])
  have sq : (∏ i ∈ s, (3*n+i))^2 ≡ (∏ i ∈ s, i)^2 [MOD r^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    change (∏ i ∈ s, (3*z+(i:ZMod (r^3))))^2=(∏ i ∈ s, (i:ZMod (r^3)))^2
    have bot := sym 0
    simp only [zero_add] at bot
    rw [sym,bot]
    have f1 (i : ℕ) : (3*z+(i:ZMod (r^3)))*(3*z+(z-(i:ZMod (r^3))))=f i+12*z^2 := by unfold f;ring
    simp_rw [f1]
    have t : 12*z^2*(∑ i ∈ s, (f i)⁻¹)=0 :=
      square_sum n r dr s (doubled hp ho hn dvd co) unit ref lt
    rw [perturb s f _ fu nil,t,add_zero,mul_one]
  let U := ∏ i ∈ s, i
  let V := ∏ i ∈ s, (3*n+i)
  have uco : p.Coprime U := Nat.Coprime.prod_right
    (fun i h => hp.coprime_iff_not_dvd.mpr (mem_filter.mp h).2)
  have base : V ≡ U [MOD p] := Nat.ModEq.prod fun i _ => by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd 3)).add_right i
  have twos : V+U ≡ 2*U [MOD p] := by simpa only [two_mul] using base.add_right U
  have can : r.Coprime (V+U) := by
    apply Nat.Coprime.symm
    apply cycle
    intro d
    rcases hp.dvd_mul.mp ((twos.dvd_iff (dvd_refl p)).mp d) with bad|bad
    · exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp bad)
    · exact hp.coprime_iff_not_dvd.mp uco bad
  apply Nat.ModEq.cancel_left_of_coprime (can.pow_left 3)
  change (V+U)*V ≡ (V+U)*U [MOD r^3]
  rw [show (V+U)*V=V^2+U*V by ring,show (V+U)*U=U^2+U*V by ring]
  exact sq.add_right _


theorem strip {p k e : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hk : 0 < k) (odd : Odd k) (dr : p^e ∣ p*k) :
    a (p*k) ≡ a k [MOD (p^e)^3] := by
  let n := p*k
  let s := (Ico 1 n).filter (fun i => ¬p ∣ i)
  have pos := hp.pos
  have co : n.Coprime 2 := Nat.coprime_two_right.mpr ((hp.odd_of_ne_two ho).mul odd)
  have cycle (i : ℕ) (h : ¬p ∣ i) : i.Coprime (p^e) :=
    (hp.coprime_iff_not_dvd.mpr h).symm.pow_right _
  have z := product_step dr hp ho (show 0<n by unfold n;positivity)
    (dvd_mul_right _ _) co cycle
  have b : (p^e).Coprime (∏ i ∈ s, i) :=
    Nat.Coprime.prod_right fun i h => (cycle i (mem_filter.mp h).2).symm
  apply Nat.ModEq.cancel_left_of_coprime (b.pow_left 3)
  have eq := ratio p k pos hk
  change (∏ i ∈ s, i) * a n = (∏ i ∈ s, (3*n+i))*a k at eq
  change (∏ i ∈ s, i) * a n ≡ (∏ i ∈ s, i)*a k [MOD (p^e)^3]
  rw [eq]
  exact z.mul_right _

end Strip224274

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H2_R2.H1 :=
  fun _ _ _ hp ho hk odd dr => Strip224274.strip hp ho hk odd dr
