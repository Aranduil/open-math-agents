import OMAStatements.S_oeis_a333592

/-! The original proof specializes A003162, based on Wentao Li's
LeanOeisProofs/NewFormalization/A003161.lean at
41f7b2ba762827a74f1651e76a2ad6d77be6a021, with a binomial helper
from Epoch Research's A141057 (Claude Opus 4.8, adapted by Wentao Li).
This version uses the shifted-binomial recurrence and summation by
parts directly. For the scaling step pair reciprocal factors by
reflection before expanding. This avoids a separate central term
and a general binomial congruence.

The elementary rational divisibility lemmas come from the approach
of A333564, based on A119259 and A375180.R1.H4. The unit permutation
follows A333715. -/

namespace Square333592
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
private def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

private lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
private lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

private lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

private lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

private lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
private lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

private lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

private lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

private lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

private lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

private lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

omit hp in
private lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

private lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

private lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

private lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1

private lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    have h4 := Nat.isCoprime_iff_coprime.mpr h3
    simpa using h4
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

private lemma multiplier {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : M ≠ 0) :
    ∃ c, M.Coprime c ∧ ¬ p ∣ c^2-1 := by
  have := Fact.mk hp
  obtain ⟨u,hu⟩ : p^padicValNat p M ∣ M := pow_padicValNat_dvd
  have co : p.Coprime u := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨z,hz⟩
    have := (padicValNat_dvd_iff_le hm).mp (show p^(padicValNat p M + 1) ∣ M from
      ⟨z,by rw [pow_succ, mul_assoc, ← hz, ← hu]⟩)
    omega
  obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder co 2 1
  have h : c.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one, hc.gcd_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm
  have h' : c.Coprime u := by rw [Nat.coprime_iff_gcd_eq_one, hd.gcd_eq, Nat.gcd_one_left]
  refine ⟨c,by rw [hu, Nat.coprime_comm, Nat.coprime_mul_iff_right]; exact ⟨h.pow_right _,h'⟩, ?_⟩
  have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have v := (hc.pow 2).sub (one_le_pow₀ cp) (by decide : 1 ≤ 2^2) (Nat.ModEq.refl 1)
  exact fun x => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2^2-1) (by omega)
    ((v.dvd_iff (dvd_refl p)).mp x)

/-- Unit indices up to and including L. -/
private def U (p L : ℕ) := (range (L+1)).filter fun i => ¬p ∣ i
private lemma memU {p L i : ℕ} : i ∈ U p L ↔ i ≤ L ∧ ¬p ∣ i := by simp [U]

private def S (p L : ℕ) := ∑ i ∈ U p L, ((i:ℚ)⁻¹)^2
private def R (p L : ℕ) (x : ℚ) := ∏ i ∈ U p L, (1+x/i)

private lemma D.of_dvd {t n : ℕ} (h : p^t ∣ n) : D p t (n:ℚ) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,1,hp.out.not_dvd_one,by simp⟩

omit hp in
private lemma nz {p i : ℕ} (h : ¬p ∣ i) : (i:ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun e => h (e ▸ dvd_zero _)

omit hp in
private lemma D.eq {p e : ℕ} {x y : ℚ} (h : D p e x) (z : x = y) : D p e y := z ▸ h

/-- Multiplying the units by c permutes them modulo L and multiplies
the sum of inverse squares by c⁻² modulo the p-part of L. -/
private lemma Sdiv (h5 : 5 ≤ p) {t L : ℕ} (hl : p^t ∣ L) :
    D p t (S p L) := by
  by_cases l : L = 0
  · simpa [S,U,l,filter_singleton] using D.zero (p:=p) t
  by_cases b : t=0
  · subst t
    exact D.sum _ _ fun i hi => ((D.inv (memU.mp hi).2).pow 2).le (by omega)
  have hd := (dvd_pow_self p b).trans hl
  obtain ⟨c,co,hc⟩ := multiplier hp.out h5 l
  let f i := c*i%L
  have h (i : ℕ) (hi : i ∈ U p L) : i < L ∧ ¬p ∣ f i := by
    obtain ⟨a,u⟩ := memU.mp hi
    refine ⟨lt_of_le_of_ne a (by rintro rfl; exact u hd),fun v => ?_⟩
    exact u ((co.of_dvd_left hd).dvd_of_dvd_mul_left
      (((Nat.mod_modEq (c*i) L).dvd_iff hd).mp v))
  have inj : Set.InjOn f ↑(U p L) := by
    intro i hi j hj e
    exact (Nat.ModEq.cancel_left_of_coprime co (show c*i ≡ c*j [MOD L] from e)).eq_of_lt_of_lt
      (h i hi).1 (h j hj).1
  have perm : (U p L).image f = U p L := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hi => memU.mpr ⟨(Nat.mod_lt _ (Nat.pos_of_ne_zero l)).le,(h i hi).2⟩)
    (card_image_of_injOn inj).ge
  have term (i : ℕ) (hi : i ∈ U p L) :
      D p t ((c:ℚ)^2*((f i:ℚ)⁻¹)^2-((i:ℚ)⁻¹)^2) := by
    have u := (memU.mp hi).2
    have v := (h i hi).2
    have e : f i ^ 2 ≡ (c*i)^2 [MOD L] := (Nat.mod_modEq _ _).pow 2
    obtain ⟨w,hw⟩ := (e.of_dvd hl).dvd
    refine ⟨w,(i*f i)^2,fun a => (hp.out.dvd_mul.mp (hp.out.dvd_of_dvd_pow a)).elim u v,?_⟩
    have e' := congrArg (Int.cast : ℤ → ℚ) hw
    have ni := nz u
    have nj := nz v
    push_cast at e' ⊢
    field_simp
    linear_combination e'
  have r := D.sum _ _ term
  rw [sum_sub_distrib,← Finset.mul_sum,← sum_image (f:=fun i : ℕ => ((i:ℚ)⁻¹)^2) inj,perm,← sub_one_mul] at r
  apply D.ucancel hc
  rw [Nat.cast_sub (by by_contra! a; exact hc (by simp [Nat.sub_eq_zero_of_le a.le])),
    Nat.cast_pow,Nat.cast_one]
  exact r

private lemma linear_prod {ι : Type*} [DecidableEq ι] {s : ℕ} (I : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p s x) (h : ∀ i ∈ I, D p 0 (a i)) :
    D p (s+s) ((∏ i ∈ I, (1+x*a i)) - 1 - x*(∑ i ∈ I, a i)) := by
  induction I using Finset.induction_on with
  | empty => simpa using D.zero (p:=p) (s+s)
  | @insert i I hi ih =>
    have u := h i (mem_insert_self i I)
    have v : ∀ j ∈ I, D p 0 (a j) := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi]
    exact (((ih v).mul0 (D.one.add ((hx.le (Nat.zero_le _)).mul0 u))).add
      ((hx.mul hx).mul0 (u.mul0 (D.sum _ _ v)))).eq (by ring)

/-- Reflecting i to L-i before expanding pairs the factors exactly.
The first-order term is x(L+x) times a sum divisible by p^t. -/
private lemma R2 (h5 : 5 ≤ p) {r t L : ℕ} (ht : 0 < t) (tr : t ≤ r)
    (hL : p^t ∣ L) {x : ℚ} (hx : D p r x) :
    D p (r+2*t) (R p L x ^ 2 - 1) := by
  have d := (dvd_pow_self p ht.ne').trans hL
  let I := U p L
  have step (i : ℕ) (hi : i ∈ I) : L-i ∈ I ∧ L-(L-i)=i := by
    obtain ⟨a,b⟩ := memU.mp hi
    exact ⟨memU.mpr ⟨Nat.sub_le _ _, (Nat.dvd_sub_iff_right a d).not.mpr b⟩, by omega⟩
  let a (i : ℕ) := (i:ℚ)⁻¹*((L-i:ℕ):ℚ)⁻¹
  have da : ∀ i ∈ I, D p 0 (a i) := fun i hi =>
    (D.inv (memU.mp hi).2).mul0 (D.inv (memU.mp (step i hi).1).2)
  have ds : D p t (∑ i ∈ I, a i) := by
    have e (i : ℕ) (hi : i ∈ I) : D p t (a i + ((i:ℚ)⁻¹)^2) := by
      obtain ⟨u,v⟩ := memU.mp hi
      have l := nz v
      have b := nz (memU.mp (step i hi).1).2
      refine ((D.of_dvd hL).mul0 ((da i hi).mul0 (D.inv v))).eq ?_
      unfold a
      field_simp
      rw [Nat.cast_sub u]
      ring
    have q := D.sum I _ e
    rw [sum_add_distrib] at q
    exact (q.sub (Sdiv h5 hL)).eq (by unfold S I; ring)
  have hR : R p L x = ∏ i ∈ I, (1+x/((L-i:ℕ):ℚ)) := by
    symm
    exact prod_nbij' (fun i => L-i) (fun i => L-i) (fun i h => (step i h).1)
      (fun i h => (step i h).1) (fun i h => (step i h).2) (fun i h => (step i h).2) (fun _ _ => rfl)
  let y := x*(L+x)
  have dy : D p (r+t) y := hx.mul ((D.of_dvd hL).add (hx.le tr))
  have eq : R p L x ^ 2 = ∏ i ∈ I, (1+y*a i) := by
    rw [sq]
    conv_lhs => rhs; rw [hR]
    rw [R,← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨u,v⟩ := memU.mp hi
    have l := nz v
    have b := nz (memU.mp (step i hi).1).2
    unfold y a
    field_simp
    rw [Nat.cast_sub u]
    ring
  rw [eq]
  exact (((linear_prod I a y dy da).le (by omega : r+2*t ≤ r+t+(r+t))).add
    ((dy.mul ds).le (by omega))).eq (by ring)

private def T (N j : ℕ) : ℕ := (N+j-1).choose j
private def B (N j : ℕ) : ℕ := (N+j).choose j

private lemma shift (N j : ℕ) : T N (j+1) * (j+1) = N*B N j := by
  simpa [T,B,Nat.add_sub_cancel,mul_comm] using Nat.choose_succ_right_eq (N+j) j

private lemma step (N j : ℕ) : B N (j+1) = B N j + T N (j+1) := by
  simp only [B,T]
  exact Nat.choose_succ_succ (N+j) j

private lemma top (N j : ℕ) : T N j * (N+j) = N*B N j := by
  cases j with
  | zero => simp [T,B]
  | succ j => rw [step,mul_add,shift]; ring

private lemma Bprod (N j : ℕ) : (B N j:ℚ) =
    ∏ i ∈ range (j+1), (1+(N:ℚ)/i) := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    rw [prod_range_succ,← ih,step,Nat.cast_add]
    have h : ((T N (j+1):ℕ):ℚ)*((j+1:ℕ):ℚ) = (N:ℚ)*B N j := by
      exact_mod_cast shift N j
    field_simp
    linear_combination h

private lemma multiples (j : ℕ) :
    (range (j*p+1)).filter (p ∣ ·) = (range (j+1)).image (· * p) := by
  ext i
  simp only [mem_filter,mem_image,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨v,k,rfl⟩
    rw [mul_comm p k] at *
    exact ⟨k,Nat.le_of_mul_le_mul_right v hp.out.pos,rfl⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨Nat.mul_le_mul_right _ h,dvd_mul_left _ _⟩

private lemma mul_inj (s : Finset ℕ) : Set.InjOn (· * p) ↑s :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.out.pos h

private lemma scale_B (N j : ℕ) :
    (B (N*p) (j*p):ℚ) = (B N j:ℚ)*R p (j*p) (↑(N*p:ℕ)) := by
  rw [Bprod,Bprod,← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i),
    multiples,prod_image (mul_inj _)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have u : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast
  rw [mul_div_mul_right _ _ u]

private lemma scaled {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (T (N*p) (j*p) : ℚ) = (T N j:ℚ)*R p (j*p) (↑(N*p:ℕ)) := by
  have u := congrArg (Nat.cast : ℕ → ℚ) (top (N*p) (j*p))
  have v := congrArg (Nat.cast : ℕ → ℚ) (top N j)
  rw [Nat.cast_mul, Nat.cast_mul (N*p),scale_B] at u
  have pos := hp.out.pos
  apply mul_left_cancel₀ (show (p:ℚ)*(N+j) ≠ 0 by positivity)
  push_cast at u v ⊢
  linear_combination u - (p:ℚ)*R p (j*p) ((N:ℚ)*p)*v

private lemma td {r N j : ℕ} (hN : 0 < N) (d : p^r ∣ N) (hj : 0 < j) :
    D p (r-padicValNat p j) (T N j : ℚ) := by
  apply D.of_dvd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have a : T N (k+1) ≠ 0 := Nat.choose_ne_zero (by omega)
  have b : B N k ≠ 0 := Nat.choose_ne_zero (by omega)
  have h := congrArg (padicValNat p) (shift N k)
  rw [padicValNat.mul a hj.ne',padicValNat.mul hN.ne' b] at h
  have := (padicValNat_dvd_iff_le hN.ne').mp d
  apply (padicValNat_dvd_iff_le a).mpr
  omega

private lemma scale_sq (h5 : 5 ≤ p) (r N j : ℕ) (hN : 0 < N) (d : p^r ∣ N) :
    D p (3*(r+1)) ((T (N*p) (j*p):ℚ)^2-(T N j:ℚ)^2) := by
  by_cases hj : j=0
  · simpa [T,hj] using D.zero (p:=p) (3*(r+1))
  let t := min r (padicValNat p j) + 1
  have dj : p^t ∣ j*p := by
    rw [show t = _+1 from rfl,pow_succ]
    exact mul_dvd_mul ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd) (dvd_refl p)
  have dn : p^(r+1) ∣ N*p := by rw [pow_succ]; exact mul_dvd_mul d (dvd_refl p)
  have h := ((td hN d (Nat.pos_of_ne_zero hj)).pow 2).mul
    (R2 h5 (by unfold t; omega : 0 < t) (by unfold t; omega) dj (D.of_dvd dn))
  rw [scaled hN]
  exact (h.le (by unfold t; omega)).eq (by ring)

/-- Summation by parts. Every jump of the squared prefix has
divisibility complementary to that of the partial reciprocal sum. -/
private lemma unit_sq (h5 : 5 ≤ p) {N r : ℕ} (hN : 0 < N) (d : p^r ∣ N) :
    D p (3*r) (∑ i ∈ U p N, (T N i:ℚ)^2) := by
  have nn := (D.of_dvd d).pow 2
  have aux (m : ℕ) : D p (3*r) ((∑ i ∈ U p m, (T N i:ℚ)^2)
      - (N:ℚ)^2*(B N m:ℚ)^2*S p m) := by
    induction m with
    | zero => simpa [U,S,filter_singleton] using D.zero (p:=p) (3*r)
    | succ m ih =>
      have a := td hN d (show 0 < m+1 by omega)
      have b := Sdiv h5 (show p^padicValNat p (m+1) ∣ m+1 from pow_padicValNat_dvd)
      have c := (nn.mul (a.mul b)).mul0
        ((D.nat (B N (m+1))).add (D.nat (B N m)))
      have e : (B N (m+1):ℚ) = B N m + (T N (m+1):ℚ) := by
        rw [step,Nat.cast_add]
      refine (ih.sub (c.le (by omega))).eq ?_
      simp only [S,U,sum_filter,sum_range_succ,e]
      by_cases qd : p ∣ m+1
      · simp only [qd,not_true_eq_false,if_false]; ring
      · simp only [qd,not_false_eq_true,if_true]
        have q : (T N (m+1):ℚ) = (N:ℚ)*B N m/((m+1:ℕ):ℚ) := by
          rw [eq_div_iff (by positivity)]
          exact_mod_cast shift N m
        rw [q]
        ring
  have h := (nn.mul0 (((D.nat (B N N)).pow 2).le (by omega))).mul (Sdiv h5 d)
  exact ((aux N).add (h.le (by omega))).eq (by ring)

private lemma adjacent (h5 : 5 ≤ p) (r N : ℕ) (hN : 0 < N) (d : p^r ∣ N) :
    (p:ℤ)^(3*(r+1)) ∣ OMA.S_oeis_a333592.a (N*p) - OMA.S_oeis_a333592.a N := by
  apply D.dvd
  simp only [OMA.S_oeis_a333592.a,Int.cast_sub,Int.cast_sum,Nat.cast_pow]
  let f (j : ℕ) := (T (N*p) j:ℚ)^2
  change D p _ ((∑ i ∈ range (N*p+1), f i) - ∑ j ∈ range (N+1), (T N j:ℚ)^2)
  have h := D.sum (range (N+1)) _ (fun j _ => scale_sq h5 r N j hN d)
  have t := unit_sq h5 (Nat.mul_pos hN hp.out.pos)
    (show p^(r+1) ∣ N*p by rw [pow_succ]; exact mul_dvd_mul d (dvd_refl p))
  rw [← sum_filter_add_sum_filter_not _ (fun i => p ∣ i) f,multiples,sum_image (mul_inj _),add_sub_right_comm]
  rw [sum_sub_distrib] at h
  exact h.add t

end Square333592

open Square333592 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333592.main := by
  rintro p hp h5 n (_|s) hn hr
  · omega
  have := Fact.mk hp
  have h := hp.pos
  rw [Nat.add_sub_cancel,pow_succ,← mul_assoc]
  exact adjacent h5 s _ (by positivity) (dvd_mul_left _ _)
