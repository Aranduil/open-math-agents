import OMAStatements.S_oeis_a333560

-- Credit: @yongukpark

/-! Express each column as a convolution and symmetrize.
Reflecting the unit factors in each binomial ratio gives the squared
congruence, as in A333592. Three quotients account for the remaining
valuation of terms whose indices have fewer factors of the prime.
Base arithmetic adapted from A119259 and A375180.R1.H4. -/

namespace ColumnRatios
open Finset hiding mk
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

private def ratio (p i j : ℕ) := R p (i*p) ((j*p:ℕ):ℚ)

private lemma scale (i j n : ℕ) (h : i+j=n) :
    ((p*n).choose (p*i):ℚ) = (n.choose i:ℚ)*ratio p i j := by
  subst n
  simpa only [B,ratio,← add_mul,mul_comm p,add_comm j i] using scale_B (p:=p) j i

/-- The squared ratio is 1 to order 3s. Since 2 is a unit, two
applications of 2(R-1) = R²-1-(R-1)² give the same for R. -/
private lemma close (h5 : 5 ≤ p) {s i j : ℕ} (hi : p^s ∣ i) (hj : p^s ∣ j) :
    D p (3*(s+1)) (ratio p i j-1) := by
  have u := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
  have d : p^(s+1) ∣ i*p := by rw [pow_succ]; exact mul_dvd_mul hi (dvd_refl p)
  let x := ((j*p:ℕ):ℚ)
  have dx : D p (s+1) x := D.of_dvd (by rw [pow_succ]; exact mul_dvd_mul hj (dvd_refl p))
  have h : D p (3*(s+1)) (ratio p i j^2-1) :=
    (R2 h5 (Nat.succ_pos s) le_rfl d dx).le (by omega)
  have up {a b : ℕ} (z : D p a (ratio p i j-1)) (l : b ≤ a+a) (e : b ≤ 3*(s+1)) :
      D p b (ratio p i j-1) :=
    D.ucancel u (((h.le e).sub ((z.mul z).le l)).eq (by norm_num; ring))
  have f : ∀ k ∈ U p (i*p), D p 0 ((k:ℚ)⁻¹) := fun _ hl => D.inv (memU.mp hl).2
  have a : D p (s+1) (ratio p i j-1) :=
    (((linear_prod _ _ x dx f).le (by omega : s+1 ≤ s+1+(s+1))).add (dx.mul0 (D.sum _ _ f))).eq
      (by simp [ratio,R,x,div_eq_mul_inv])
  exact up (up a (b:=2*(s+1)) (by omega) (by omega)) (by omega) le_rfl

end ColumnRatios

/-! The convolution follows the A333562 argument in merged OMA PR 32592
(Claude Code / claude-opus-5-5) and its all-column generalization in
A333560. See also rbajaj5/a183068-supercongruence, commit
3ddc87b944a96bf7a38b5ae5f6c679c4dddd6d9c,
related-results/BalaAugustCoefficientPacket.md, equations 8–10. -/
namespace A333560P
open Finset ColumnRatios

/-- The upper limit m is allowed to vary independently of n. -/
private def F (n m : ℕ) := ∑ j ∈ range (m+1), T n j * 2^j
private def G (n m : ℕ) := ∑ x ∈ antidiagonal m, (n+m).choose x.1 * T n x.2

private lemma t0 (d : ℕ) : T d 0 = 1 := by simp [T]

private lemma tstep (n j : ℕ) : T (n+1) (j+1) = T n (j+1) + T (n+1) j := by
  simpa [T,B,add_right_comm,add_comm,add_left_comm,add_assoc] using step n j

private lemma frec (n m : ℕ) : F (n+1) (m+1) = F n (m+1) + 2*F (n+1) m := by
  rw [F,F,F,sum_range_succ' (fun j => T (n+1) j * 2^j),
    sum_range_succ' (fun j => T n j * 2^j)]
  simp only [tstep,t0,add_mul,pow_succ',sum_add_distrib,mul_left_comm _ 2,← mul_sum]
  ring

private lemma grec (n m : ℕ) : G (n+1) (m+1) = G n (m+1) + 2*G (n+1) m := by
  let k := n+1+m
  have a : ∑ x ∈ antidiagonal (m+1), (k+1).choose x.1 * T (n+1) x.2 =
      G (n+1) m + ∑ x ∈ antidiagonal (m+1), k.choose x.1 * T (n+1) x.2 := by
    unfold G
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ]
    simp only [k,Nat.choose_succ_succ',add_mul,sum_add_distrib,Nat.choose_zero_right]
    ring
  have b : ∑ x ∈ antidiagonal (m+1), k.choose x.1 * T (n+1) x.2 =
      G (n+1) m + G n (m+1) := by
    unfold G
    rw [show n+(m+1)=k by unfold k; omega,Nat.sum_antidiagonal_succ',Nat.sum_antidiagonal_succ']
    simp only [k,tstep,t0,mul_add,sum_add_distrib]
    ring
  change ∑ x ∈ antidiagonal (m+1), (k+1).choose x.1 * T (n+1) x.2 = _
  rw [a,b]
  ring

private lemma fg : ∀ n m, F n m = G n m
  | n, 0 => by simp [F,G,t0]
  | 0, m+1 => by
    have z (j : ℕ) : T 0 (j+1) = 0 := by simp [T]
    rw [F,G,sum_range_succ',Nat.sum_antidiagonal_succ']
    simp [z,t0]
  | n+1, m+1 => by rw [frec,grec,fg n (m+1),fg (n+1) m]

private def a (col n : ℕ) : ℤ := F n (col*n)

private lemma a_eq (col n : ℕ) :
    a col n = ((∑ x ∈ antidiagonal (col*n), ((col+1)*n).choose x.1 * T n x.2 : ℕ) : ℤ) := by
  rw [a,fg,G,show n+col*n=(col+1)*n by ring]

private lemma H_mul (n j : ℕ) : T n j * (n+j) = (n+j).choose j * n := by
  cases j with
  | zero => simp [t0]
  | succ j =>
    change T n (j+1) * _ = B n (j+1) * _
    rw [step,mul_add,shift]
    ring

private lemma choose_prod (col : ℕ) (n i j : ℕ) (h : i + j = col * n) :
    ((col+1) * n).choose i * (n + j).choose j = ((col+1) * n).choose n * (col * n).choose i := by
  have c1 := Nat.choose_mul (n := (col+1) * n) (k := n + j) (s := n) (by omega)
  rw [show (col+1) * n - n = col * n by rw [Nat.add_mul, Nat.one_mul]; omega, show n + j - n = j by omega] at c1
  have c2 : ((col+1) * n).choose (n + j) = ((col+1) * n).choose i := Nat.choose_symm_of_eq_add (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have c3 : (n + j).choose n = (n + j).choose j := Nat.choose_symm_of_eq_add (by omega)
  have c4 : (col * n).choose j = (col * n).choose i := Nat.choose_symm_of_eq_add (by omega)
  rw [c2, c3, c4] at c1
  exact c1

private lemma term (col n i j : ℕ) (hn : 1 ≤ n) (h : i+j=col*n) :
    ((((col+1)*n).choose i * T n j : ℕ) : ℚ) =
      (((col+1)*n).choose n : ℚ) * (col*n).choose i * n / ((n:ℚ)+j) := by
  rw [eq_div_iff (by positivity)]
  have z : ((col+1)*n).choose i * T n j * (n+j) = ((col+1)*n).choose n * (col*n).choose i * n := by
    rw [mul_assoc,H_mul,← mul_assoc,choose_prod col n i j h]
  exact_mod_cast z

private def Bq (col n i j : ℕ) : ℚ :=
  (col+2) * (((col+1)*n).choose n : ℚ) * (col*n).choose i * (n:ℚ)^2 / (((n:ℚ)+i)*((n:ℚ)+j))

private lemma pair (col n i j : ℕ) (hn : 1 ≤ n) (h : i+j=col*n) :
    ((((col+1)*n).choose i * T n j : ℕ) : ℚ) + ((((col+1)*n).choose j * T n i : ℕ) : ℚ) =
      Bq col n i j := by
  rw [term col n i j hn h,term col n j i hn (by omega),
    show (col*n).choose j = (col*n).choose i from Nat.choose_symm_of_eq_add (by omega),Bq]
  have e : (i:ℚ)+j=col*n := by exact_mod_cast h
  field_simp
  linear_combination (((col+1)*n).choose n : ℚ) * (col*n).choose i * e

private lemma two_a (col n : ℕ) (hn : 1 ≤ n) :
    2 * (a col n : ℚ) = ∑ x ∈ antidiagonal (col*n), Bq col n x.1 x.2 := by
  rw [two_mul,a_eq,Int.cast_natCast,Nat.cast_sum]
  conv_lhs => rhs; rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x hx => pair col n x.1 x.2 hn (HasAntidiagonal.mem_antidiagonal.mp hx)

private lemma Bq_D0 (col : ℕ) {p : ℕ} [Fact p.Prime] (n i j : ℕ) (hn : 1 ≤ n) (h : i + j = col * n) :
    D p 0 (Bq col n i j) := by
  rw [← pair col n i j hn h]
  exact (D.nat _).add (D.nat _)

private lemma split_sum (p n : ℕ) (hp : 0 < p) (f : ℕ × ℕ → ℚ) :
    ∑ x ∈ antidiagonal (p*n), f x =
      ∑ y ∈ antidiagonal n, f (p*y.1,p*y.2) +
      ∑ x ∈ (antidiagonal (p*n)).filter (fun x => ¬ p ∣ x.1), f x := by
  rw [← sum_filter_add_sum_filter_not _ (fun x => p ∣ x.1)]
  congr 1
  symm
  apply sum_bij (fun x _ => (p*x.1,p*x.2))
  · intro x hx
    rw [mem_filter,HasAntidiagonal.mem_antidiagonal,← mul_add,HasAntidiagonal.mem_antidiagonal.mp hx]
    exact ⟨rfl,dvd_mul_right _ _⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (Prod.mk.inj h).1)
      (Nat.eq_of_mul_eq_mul_left hp (Prod.mk.inj h).2)
  · rintro ⟨a,b⟩ h
    obtain ⟨e,da⟩ := mem_filter.mp h
    have v : a+b=p*n := HasAntidiagonal.mem_antidiagonal.mp e
    obtain ⟨j,rfl⟩ := (Nat.dvd_add_right (show p ∣ a from da)).mp
      (v.symm ▸ dvd_mul_right p n : p ∣ a+b)
    obtain ⟨i,rfl⟩ : p ∣ a := da
    exact ⟨(i,j),HasAntidiagonal.mem_antidiagonal.mpr
      (Nat.eq_of_mul_eq_mul_left hp (by rw [mul_add]; exact v)),rfl⟩
  · exact fun _ _ => rfl

variable {p : ℕ} [hp : Fact p.Prime]

/-- When i has fewer factors of p than n, so do n+i and n+j.
Writing the binomial as (col*n / i) times its predecessor exhibits
three copies of the difference in valuations. -/
private lemma weight {col n i j s t : ℕ} (h : i+j=col*n)
    (d : p^s ∣ n) (lt : t < s) (a : ¬ p^(t+1) ∣ i) :
    D p (3*(s-t)) (Bq col n i j) := by
  have dn := (pow_dvd_pow p lt).trans d
  have dj : ¬ p^(t+1) ∣ j := fun v => a ((Nat.dvd_add_left v).mp
    (h.symm ▸ dn.mul_left col : p^(t+1) ∣ i+j))
  have f (q : ℕ) (hq : ¬ p^(t+1) ∣ q) : D p (s-t) ((n:ℚ)/q) := by
    have z : q ≠ 0 := fun a => hq (a ▸ dvd_zero _)
    obtain ⟨v,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p hp.out.ne_one
    have hv : v ≤ t := Nat.le_of_not_gt fun a => hq ((pow_dvd_pow p a).mul_right u)
    obtain ⟨m,e⟩ := d
    apply D.le _ (show s-t ≤ s-v by omega)
    refine ⟨m,u,hu,?_⟩
    have nu := nz hu
    have np : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [e]
    push_cast
    field_simp
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : v ≤ s),mul_comm]
  have hi : 0 < i := Nat.pos_of_ne_zero fun v => a (v ▸ dvd_zero _)
  have e : ((col*n).choose i:ℚ) =
      (col:ℚ)*((col*n-1).choose (i-1):ℚ)*(n/i) := by
    have m := Nat.add_one_mul_choose_eq (col*n-1) (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ col*n), Nat.sub_add_cancel hi] at m
    have eq : (col:ℚ)*n*((col*n-1).choose (i-1):ℚ) = ((col*n).choose i:ℚ)*i := by
      exact_mod_cast m
    field_simp
    linear_combination -eq
  have g := ((f i a).mul (f (n+i) ((Nat.dvd_add_right dn).not.mpr a))).mul
    (f (n+j) ((Nat.dvd_add_right dn).not.mpr dj))
  refine (((D.nat (p:=p) (col+2)).mul0 (D.nat (((col+1)*n).choose n))).mul0
    ((D.nat col).mul0 (D.nat ((col*n-1).choose (i-1))))).mul0' (g.le (by omega)) |>.eq ?_
  rw [Bq,e]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private lemma difference (h5 : 5 ≤ p) {col n i j s : ℕ} (hn : 1 ≤ n)
    (h : i+j=col*n) (d : p^s ∣ n) :
    D p (3*(s+1)) (Bq col (p*n) (p*i) (p*j) - Bq col n i j) := by
  have db : D p 0 (Bq col n i j) := Bq_D0 col n i j hn h
  obtain ⟨t,lt,di,b⟩ : ∃ t ≤ s, p^t ∣ i ∧ D p (3*(s-t)) (Bq col n i j) := by
    by_cases v : p^s ∣ i
    · exact ⟨s,le_rfl,v,by simpa using db⟩
    have z : i ≠ 0 := fun e => v (e ▸ dvd_zero _)
    have l := lt_of_not_ge (mt (padicValNat_dvd_iff_le z).mpr v)
    exact ⟨_,l.le,pow_padicValNat_dvd,weight h d l
      (fun q => Nat.not_succ_le_self _ ((padicValNat_dvd_iff_le z).mp q))⟩
  have dj : p^t ∣ j := (Nat.dvd_add_right di).mp (by
    rw [h]; exact ((pow_dvd_pow p lt).trans d).mul_left col)
  have f := close h5 di dj
  have g := close h5 d (d.mul_left col)
  have eq : Bq col (p*n) (p*i) (p*j) = Bq col n i j * ratio p i j * ratio p n (col*n) := by
    rw [Bq,Bq,mul_left_comm (col+1) p,mul_left_comm col p,scale _ _ _ h,
      scale n (col*n) _ (by ring)]
    have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast
    field_simp
  have a : D p 0 (ratio p i j) := ((f.le (Nat.zero_le _)).add D.one).eq (by ring)
  rw [eq]
  exact (((db.mul0 a).mul0' g).add ((b.mul f).le (by omega))).eq (by ring)

private lemma one_step (col : ℕ) (h5 : 5 ≤ p) {s n : ℕ} (hn : 1 ≤ n) (d : p^s ∣ n) :
    (p:ℤ)^(3*(s+1)) ∣ a col (p*n) - a col n := by
  apply D.dvd
  apply D.ucancel (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  rw [Nat.cast_ofNat,Int.cast_sub,mul_sub,two_a col _ (Nat.mul_pos hp.out.pos hn),two_a col _ hn,
    mul_left_comm col p,split_sum p (col*n) hp.out.pos (fun x => Bq col (p*n) x.1 x.2),
    add_sub_right_comm,← sum_sub_distrib]
  apply D.add
  · exact D.sum _ _ fun _ hy => difference h5 hn (HasAntidiagonal.mem_antidiagonal.mp hy) d
  apply D.sum
  intro x hx
  rw [mem_filter,HasAntidiagonal.mem_antidiagonal] at hx
  exact weight (s:=s+1) (t:=0) (by rw [hx.1,mul_left_comm])
    (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p d) (by omega) (by simpa using hx.2)

end A333560P

open A333560P ColumnRatios in
theorem OMA.solution : type_of% @OMA.S_oeis_a333560.main := by
  rintro k p hp h5 n (_|s) hn hs
  · omega
  have := Fact.mk hp
  have h := one_step k h5 (s:=s) (Nat.mul_pos hn (pow_pos hp.pos s)) (dvd_mul_left _ _)
  rw [show p*(n*p^s) = n*p^(s+1) by ring] at h
  simpa [OMA.S_oeis_a333560.T,a,F,T,Nat.mul_comm] using h
