import OMAReductions.R_oeis_a271169_R1
import Mathlib

/-!
# A271169: uniform local solubility and an exact finite Fourier criterion

Reduction of oeis-a271169.R1.H1 by @kumagi. The coefficients and the
ordering convention come from https://oeis.org/A271169.

The first six variables suffice modulo every positive integer. At primes
above 5 we set the first variable to 1 and use Cauchy-Davenport on five
sets, each containing at least (p+4)/5 residues by the polynomial root
bound. At 5 we start modulo 25. The same binomial calculation lifts the
first variable in both the ordinary and singular cases. CRT then leaves
the last two variables completely free, giving at least m² ordered solutions
in a box of side m modulo m.

At full modulus K*m greater than 37*m^5 there is no wraparound. Expanding
the product of eight short sums and applying character orthogonality on
the subgrid K*i shows that this grid contributes at least m³. Thus the
remaining real part need only exceed -m³. The reverse_bound lemma proves
necessity too, since we allow a bounded choice of K. The remaining
estimate on fifth-power-free inputs and the finite prefix are open.
-/

namespace OMA.R_oeis_a271169_R1_H1_R2
open Finset
open scoped Pointwise


/-- The finite range, restricted to arguments with no fifth power factor. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000000 → (∀ d : ℕ, 1 < d → ¬ d^5 ∣ n) →
    ∃ s t u v w x y z : ℕ,
      s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 = n

/-- One-sided Fourier estimate off the grid of frequencies divisible by K.
Here m is the least integer whose fifth power exceeds the target. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → (∀ d : ℕ, 1 < d → ¬ d^5 ∣ n) →
    ∃ (m K : ℕ) (ζ : ℂ), 0 < m ∧ (m-1)^5 ≤ n ∧ n < m^5 ∧
    37*m^5 < K*m ∧ K ≤ 38*m^4+m^8 ∧ IsPrimitiveRoot ζ (K*m) ∧
    let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
    let R := range (K*m) \ (range m).image (fun i => K*i)
    (-((m:ℝ)^3) < (∑ j ∈ R, T j).re)

lemma fifth_card {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    p+4 ≤ 5 * #(univ.image fun x : ZMod p => c*x^5) := by
  let f : ZMod p → ZMod p := fun x => c*x^5
  let s := (univ : Finset (ZMod p)).erase 0
  have hl : #s ≤ 5 * #(s.image f) := by
    apply card_le_mul_card_image
    intro y _
    have sub : {x ∈ s | f x = y} ⊆ (Polynomial.nthRoots 5 (y/c)).toFinset := by
      intro x hx
      have h := (mem_filter.mp hx).2
      simp only [Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0 < 5)]
      rw [eq_div_iff hc,mul_comm];exact h
    exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  have ht : (0:ZMod p) ∉ s.image f := by
    simp [s,f,hc]
  have hsub : insert (0:ZMod p) (s.image f) ⊆ univ.image f := by
    apply insert_subset
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [f]⟩
    · exact image_mono f (subset_univ _)
  have hi := card_le_card hsub
  rw [card_insert_of_notMem ht] at hi
  have hh : #s = p-1 := by simp [s,ZMod.card]
  change p+4 ≤ 5 * #(univ.image f)
  omega

lemma cover_prime {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (n : ZMod p) :
    ∃ t u v w x : ZMod p, t^5+2*u^5+3*v^5+4*w^5+5*x^5=n := by
  let : Fact p.Prime := ⟨hp⟩
  let S := fun c : ZMod p => univ.image fun x : ZMod p => c*x^5
  have pos (c) : (S c).Nonempty := univ_nonempty.image _
  have lb (a : ℕ) (ha : 0<a) (hb : a≤5) : p+4 ≤ 5 * #(S a) :=
    fifth_card (by rw [Ne,ZMod.natCast_eq_zero_iff];intro h;have := Nat.le_of_dvd ha h;omega)
  have h1 := lb 1 (by decide) (by decide)
  have h2 := lb 2 (by decide) (by decide)
  have h3 := lb 3 (by decide) (by decide)
  have h4 := lb 4 (by decide) (by decide)
  have h6 := lb 5 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h6
  have a := ZMod.cauchy_davenport hp (pos 1) (pos 2)
  have b := ZMod.cauchy_davenport hp (pos 3) (pos 4)
  have c := ZMod.cauchy_davenport hp ((pos 1).add (pos 2)) ((pos 3).add (pos 4))
  have d := ZMod.cauchy_davenport hp (((pos 1).add (pos 2)).add ((pos 3).add (pos 4))) (pos 5)
  have he : S 1 + S 2 + (S 3 + S 4) + S 5 = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ZMod.card]
    omega
  have hh := he.symm ▸ mem_univ n
  simp only [mem_add, S, mem_image,mem_univ,true_and,one_mul] at hh
  obtain ⟨_,⟨_,⟨_,⟨t,rfl⟩,_,⟨u,rfl⟩,rfl⟩,_,⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩,rfl⟩,_,⟨x,rfl⟩,rfl⟩ := hh
  exact ⟨t,u,v,w,x,by ring⟩

lemma binom_step {r c p M : ℕ} (hrc : r*c=5) (hr : r ∣ p) (hm : p ∣ M)
    (s t C : ℕ) :
    (s+M*t)^5+C ≡ s^5+C + r*M*(c*s^4*t) [MOD r*M*p] := by
  obtain ⟨b,rfl⟩ := hm
  obtain ⟨h,rfl⟩ := hr
  have eq : (s+r*h*b*t)^5+C = s^5+C + r*(r*h*b)*(c*s^4*t) +
      r*(r*h*b)*(r*h)*(2*c*s^3*b*t^2 + 2*c*s^2*(r*h)*b^2*t^3 +
        c*s*(r*h)^2*b^3*t^4 + h*(r*h)^2*b^4*t^5) := by
    have : r ∣ 5 := ⟨c,hrc.symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp this with h|h <;>
      subst r <;> norm_num at hrc <;> subst c <;> ring
  rw [eq]
  exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

lemma raise_step {r c p M s C n : ℕ} (hp : p.Prime) (hrc : r*c=5)
    (hr : r ∣ p) (hc : ¬p ∣ c) (hm : p ∣ M) (hM : 0 < M)
    (hs : ¬p ∣ s) (hn : s^5+C ≡ n [MOD r*M]) :
    ∃ u : ℕ, ¬p ∣ u ∧ u^5+C ≡ n [MOD r*M*p] := by
  let : Fact p.Prime := ⟨hp⟩
  let A := s^5+C
  have hrp : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hrc;omega)
  have hl : A ≤ n+r*M*(p*A) := by
    have : A ≤ r*M*p*A := Nat.le_mul_of_pos_left _ (by have := hp.pos;positivity)
    rw [← mul_assoc];omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hl).mp (Nat.modEq_add_modulus_mul_iff.mpr hn)
  have hi : (↑(c*s^4) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hs (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hc))
  let t := ((k : ZMod p)/↑(c*s^4)).val
  have ht : c*s^4*t ≡ k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    unfold t
    rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ hi]
  refine ⟨s+M*t,fun he => hs ((Nat.dvd_add_left (dvd_mul_of_dvd_left hm t)).mp he),?_⟩
  apply (binom_step hrc hr hm s t C).trans
  apply ((ht.mul_left' (r*M)).add_left A).trans
  rw [← hk,← mul_assoc]
  exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

lemma start (p n : ℕ) (hp : p.Prime) :
    ∃ r c t u v w x : ℕ, r*c=5 ∧ r ∣ p ∧ ¬p ∣ c ∧
      1^5+(t^5+2*u^5+3*v^5+4*w^5+5*x^5) ≡ n [MOD r*p] := by
  by_cases h : 5 < p
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨t,u,v,w,x,he⟩ := cover_prime hp h (n-1)
    refine ⟨1,5,t.val,u.val,v.val,w.val,x.val,rfl,one_dvd _,by intro hd;have := Nat.le_of_dvd (by decide : 0<5) hd;omega,?_⟩
    rw [one_mul,← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val,he,add_sub_cancel]
  have lo := hp.two_le
  have hh : p=2 ∨ p=3 ∨ p=5 := by
    have : p ≠ 4 := by intro h;subst p;norm_num at hp
    omega
  rcases hh with rfl|rfl|rfl
  · have test : ∀ i : Fin 2, ∃ t : Fin 2, 1^5+(t.val^5+2*0^5+3*0^5+4*0^5+5*0^5) ≡ i.val [MOD 1*2] := by decide
    obtain ⟨t,ht⟩ := test ⟨n%2,by omega⟩
    exact ⟨1,5,t,0,0,0,0,rfl,by decide,by decide,ht.trans (Nat.mod_modEq n 2)⟩
  · have test : ∀ i : Fin 3, ∃ t : Fin 3, 1^5+(t.val^5+2*0^5+3*0^5+4*0^5+5*0^5) ≡ i.val [MOD 1*3] := by decide
    obtain ⟨t,ht⟩ := test ⟨n%3,by omega⟩
    exact ⟨1,5,t,0,0,0,0,rfl,by decide,by decide,ht.trans (Nat.mod_modEq n 3)⟩
  · have test : ∀ i : Fin 25, ∃ a b : Fin 5,
        1^5+((a.val%2)^5+2*(a.val/2%2)^5+3*0^5+4*(a.val/4)^5+5*b.val^5) ≡ i.val [MOD 5*5] := by
      decide +kernel
    obtain ⟨a,b,he⟩ := test ⟨n%25,by omega⟩
    exact ⟨5,1,a.val%2,a.val/2%2,0,a.val/4,b.val,rfl,by decide,by decide,he.trans (Nat.mod_modEq n 25)⟩

theorem prime_power (p e n : ℕ) (hp : p.Prime) :
    ∃ s t u v w x : ℕ, s^5+(t^5+2*u^5+3*v^5+4*w^5+5*x^5) ≡ n [MOD p^e] := by
  obtain ⟨r,c,t,u,v,w,x,hrc,hr,hc,hi⟩ := start p n hp
  let C := t^5+2*u^5+3*v^5+4*w^5+5*x^5
  have step (a : ℕ) : ∃ s : ℕ, ¬ p ∣ s ∧ s^5+C ≡ n [MOD r*p^(a+1)] := by
    induction a with
    | zero => exact ⟨1,hp.not_dvd_one,by rw [zero_add,pow_one];exact hi⟩
    | succ a ih =>
      obtain ⟨s,hs,hh⟩ := ih
      rw [pow_succ p (a+1),← mul_assoc]
      exact raise_step hp hrc hr hc (dvd_pow_self p (by omega)) (pow_pos hp.pos _) hs hh
  obtain ⟨s,_,hs⟩ := step e
  exact ⟨s,t,u,v,w,x,hs.of_dvd ((pow_dvd_pow p (by omega : e ≤ e+1)).trans (dvd_mul_left _ _))⟩

lemma six_congr {m s t u v w x s' t' u' v' w' x' : ℕ}
    (hs : s ≡ s' [MOD m])
    (ht : t ≡ t' [MOD m])
    (hu : u ≡ u' [MOD m])
    (hv : v ≡ v' [MOD m])
    (hw : w ≡ w' [MOD m])
    (hx : x ≡ x' [MOD m]) :
    s^5+(t^5+2*u^5+3*v^5+4*w^5+5*x^5) ≡ s'^5+(t'^5+2*u'^5+3*v'^5+4*w'^5+5*x'^5) [MOD m] := by
  exact (hs.pow 5).add (((((ht.pow 5).add ((hu.pow 5).mul_left 2)).add
    ((hv.pow 5).mul_left 3)).add ((hw.pow 5).mul_left 4)).add ((hx.pow 5).mul_left 5))

theorem six_universal (m n : ℕ) : 0 < m →
    ∃ s t u v w x : ℕ, s^5+(t^5+2*u^5+3*v^5+4*w^5+5*x^5) ≡ n [MOD m] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h;omega
  | one => intro _;exact ⟨0,0,0,0,0,0,Nat.modEq_one⟩
  | prime_pow p e hp _ => intro _;exact prime_power p e n hp
  | coprime a b ha hb hco ih jh =>
    intro _
    obtain ⟨s,t,u,v,w,x,h⟩ := ih (by omega)
    obtain ⟨s',t',u',v',w',x',h'⟩ := jh (by omega)
    refine ⟨(Nat.chineseRemainder hco s s').val,
      (Nat.chineseRemainder hco t t').val,
      (Nat.chineseRemainder hco u u').val,
      (Nat.chineseRemainder hco v v').val,
      (Nat.chineseRemainder hco w w').val,
      (Nat.chineseRemainder hco x x').val,?_⟩
    apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    exact ⟨(six_congr (Nat.chineseRemainder hco s s').property.1
      (Nat.chineseRemainder hco t t').property.1
      (Nat.chineseRemainder hco u u').property.1
      (Nat.chineseRemainder hco v v').property.1
      (Nat.chineseRemainder hco w w').property.1
      (Nat.chineseRemainder hco x x').property.1).trans h,
      (six_congr (Nat.chineseRemainder hco s s').property.2
        (Nat.chineseRemainder hco t t').property.2
        (Nat.chineseRemainder hco u u').property.2
        (Nat.chineseRemainder hco v v').property.2
        (Nat.chineseRemainder hco w w').property.2
        (Nat.chineseRemainder hco x x').property.2).trans h'⟩

lemma local_box (m n y z : ℕ) (hm : 0 < m) :
    ∃ s t u v w x : ℕ, s < m ∧ t < m ∧ u < m ∧ v < m ∧ w < m ∧ x < m ∧
      s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 ≡ n [MOD m] := by
  let C := 7*y^5+14*z^5
  have hle : C ≤ n+m*C := le_trans (Nat.le_mul_of_pos_left _ hm) (Nat.le_add_left _ _)
  obtain ⟨s,t,u,v,w,x,h⟩ := six_universal m (n+m*C-C) hm
  have hh := (six_congr (Nat.mod_modEq s m) (Nat.mod_modEq t m) (Nat.mod_modEq u m)
    (Nat.mod_modEq v m) (Nat.mod_modEq w m) (Nat.mod_modEq x m)).trans h
  have he := hh.add_right C
  rw [Nat.sub_add_cancel hle] at he
  refine ⟨s%m,t%m,u%m,v%m,w%m,x%m,Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm,
    Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm,?_⟩
  have hfinal := Nat.modEq_add_modulus_mul_iff.mp he
  simpa only [C,add_assoc] using hfinal

lemma ortho {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (l : ℕ) :
    (∑ j ∈ range m, ζ^(j*l)) = if m ∣ l then (m:ℂ) else 0 := by
  simp_rw [mul_comm _ l,pow_mul]
  split
  next hd => simp [(hζ.pow_eq_one_iff_dvd l).mpr hd]
  next hd =>
    apply (mul_eq_zero.mp (show (∑ j ∈ range m, (ζ^l)^j)*(ζ^l-1)=0 by
      rw [geom_sum_mul,← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd l).mp hd)

lemma shift {m M n u : ℕ} (hd : m ∣ M) (hn : n ≤ M) :
    m ∣ u+(M-n) ↔ u ≡ n [MOD m] := by
  rw [← Nat.modEq_zero_iff_dvd]
  have he : u+(M-n)+n ≡ u [MOD m] := by
    rw [add_assoc,Nat.sub_add_cancel hn]
    simpa using (Nat.ModEq.refl u).add (Nat.modEq_zero_iff_dvd.mpr hd)
  constructor
  · intro h
    have hh := h.add_right n
    rw [zero_add] at hh
    exact he.symm.trans hh
  · intro h
    apply Nat.ModEq.add_right_cancel' n
    rw [zero_add]
    exact he.trans h

lemma coarse_count (m n : ℕ) (hm : 0 < m) :
    let B := range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m
    let F := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      a.1^5+a.2.1^5+2*a.2.2.1^5+3*a.2.2.2.1^5+4*a.2.2.2.2.1^5+
      5*a.2.2.2.2.2.1^5+7*a.2.2.2.2.2.2.1^5+14*a.2.2.2.2.2.2.2^5
    m^2 ≤ #(B.filter fun a => F a ≡ n [MOD m]) := by
  intro B F
  let π := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.2.2.2
  have hsub : range m ×ˢ range m ⊆ (B.filter fun a => F a ≡ n [MOD m]).image π := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨s,t,u,v,w,x,hs,ht,hu,hv,hw,hx,h⟩ := local_box m n y z hm
    refine mem_image.mpr ⟨(s,t,u,v,w,x,y,z),mem_filter.mpr ⟨?_,h⟩,rfl⟩
    simp only [B,mem_product,mem_range] at hyz ⊢
    exact ⟨hs,ht,hu,hv,hw,hx,hyz⟩
  simpa [sq] using (card_le_card hsub).trans card_image_le

set_option maxHeartbeats 1200000 in
lemma expand (m K n j : ℕ) (ζ : ℂ) :
    let B := range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m
    let F := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      a.1^5+a.2.1^5+2*a.2.2.1^5+3*a.2.2.2.1^5+4*a.2.2.2.2.1^5+
      5*a.2.2.2.2.2.1^5+7*a.2.2.2.2.2.2.1^5+14*a.2.2.2.2.2.2.2^5
    let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
    T j = ∑ a ∈ B, ζ^(j*(F a+(K*m-n))) := by
  intro B F T
  dsimp only [B,F,T]
  simp only [sum_product,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro w _
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro z _
  simp only [← pow_add]
  congr 1
  ring

lemma sample {α : Type} (B : Finset α) (F : α → ℕ) (T : ℕ → ℂ) (ζ : ℂ) (M n : ℕ)
    (h : ∀ j, T j = ∑ a ∈ B, ζ^(j*(F a+(M-n)))) (hn : n ≤ M)
    {k r : ℕ} (hr : IsPrimitiveRoot (ζ^k) r) (hd : r ∣ M) :
    (∑ i ∈ range r, T (k*i)).re = (r:ℝ) * #(B.filter fun a => F a ≡ n [MOD r]) := by
  simp_rw [h,mul_assoc k,pow_mul ζ k]
  rw [sum_comm]
  simp_rw [ortho hr,shift hd hn]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp [mul_comm]

lemma split_samples {m K n : ℕ} (hm : 0 < m) (hK : 0 < K) (hn : n ≤ K*m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (K*m)) :
    let B := range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m
    let F := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      a.1^5+a.2.1^5+2*a.2.2.1^5+3*a.2.2.2.1^5+4*a.2.2.2.2.1^5+
      5*a.2.2.2.2.2.1^5+7*a.2.2.2.2.2.2.1^5+14*a.2.2.2.2.2.2.2^5
    let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
    let R := range (K*m) \ (range m).image (fun i => K*i)
    (∑ j ∈ R, T j).re + (m:ℝ)* #(B.filter fun a => F a ≡ n [MOD m]) =
      ((K*m:ℕ):ℝ) * #(B.filter fun a => F a ≡ n [MOD K*m]) := by
  intro B F T R
  have hx : ∀ j, T j = ∑ a ∈ B, ζ^(j*(F a+(K*m-n))) := fun j => expand m K n j ζ
  have hfull := sample B F T ζ (K*m) n hx hn (k:=1) (r:=K*m)
    (by rw [pow_one];exact hζ) (dvd_refl _)
  simp only [one_mul] at hfull
  have hpart := sample B F T ζ (K*m) n hx hn (k:=K) (r:=m)
    (IsPrimitiveRoot.pow (by positivity) hζ rfl) (dvd_mul_left _ _)
  have hsub : (range m).image (fun i => K*i) ⊆ range (K*m) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hK)
  have hi : Set.InjOn (fun i => K*i) (range m) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  have hh := sum_sdiff hsub (f:=T)
  rw [sum_image hi] at hh
  rw [← hpart,← hfull,← Complex.add_re]
  exact congrArg Complex.re hh

set_option maxHeartbeats 800000 in
lemma bridge {m K n : ℕ} (hm : 0 < m) (hM : 37*m^5 < K*m) (hn : n < m^5)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (K*m))
    (hres : let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
    let R := range (K*m) \ (range m).image (fun i => K*i)
    (-((m:ℝ)^3) < (∑ j ∈ R, T j).re)) :
    ∃ s t u v w x y z : ℕ,
      s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 = n := by
  let B := range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m
  let F := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      a.1^5+a.2.1^5+2*a.2.2.1^5+3*a.2.2.2.1^5+4*a.2.2.2.2.1^5+
      5*a.2.2.2.2.2.1^5+7*a.2.2.2.2.2.2.1^5+14*a.2.2.2.2.2.2.2^5
  let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
  let R := range (K*m) \ (range m).image (fun i => K*i)
  have hK : 0 < K := Nat.pos_of_mul_pos_right (by omega : 0 < K*m)
  have he : (∑ j ∈ R, T j).re + (m:ℝ) * #(B.filter fun a => F a ≡ n [MOD m]) =
      ((K*m:ℕ):ℝ) * #(B.filter fun a => F a ≡ n [MOD K*m]) :=
    split_samples hm hK (by omega) hζ
  have hh : (m:ℝ)^2 ≤ (#(B.filter fun a => F a ≡ n [MOD m]) : ℝ) := by
    have ht : m^2 ≤ #(B.filter fun a => F a ≡ n [MOD m]) := coarse_count m n hm
    exact_mod_cast ht
  change -((m:ℝ)^3) < (∑ j ∈ R, T j).re at hres
  have hp : 0 < #(B.filter fun a => F a ≡ n [MOD K*m]) := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc,Nat.cast_zero,mul_zero] at he
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m),
      show (m:ℝ)^3=(m:ℝ)*m^2 by ring]
  obtain ⟨⟨s,t,u,v,w,x,y,z⟩,h⟩ := card_pos.mp hp
  obtain ⟨hb,hc⟩ := mem_filter.mp h
  simp only [B,mem_product,mem_range] at hb
  obtain ⟨hs,ht,hu,hv,hw,hx,hy,hz⟩ := hb
  have le (i) (hi : i < m) : i^5 ≤ m^5 := Nat.pow_le_pow_left hi.le _
  have hfi : F (s,t,u,v,w,x,y,z) < K*m := by
    dsimp [F]
    linarith [le s hs,le t ht,le u hu,le v hv,le w hw,le x hx,le y hy,le z hz]
  refine ⟨s,t,u,v,w,x,y,z,?_⟩
  exact Nat.ModEq.eq_of_lt_of_lt hc hfi (by omega)

set_option maxHeartbeats 800000 in
theorem reverse_bound {m n : ℕ} (hm : 0 < m) (hn : n < m^5)
    (h : ∃ s t u v w x y z : ℕ,
      s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 = n) :
    ∃ (K : ℕ) (ζ : ℂ), 37*m^5 < K*m ∧ K ≤ 38*m^4+m^8 ∧ IsPrimitiveRoot ζ (K*m) ∧
    let T := fun j : ℕ =>
      let W := fun c : ℕ => ∑ t ∈ range m, ζ^(j*(c*t^5))
      ζ^(j*(K*m-n)) * W 14 * W 7 * W 5 * W 4 * W 3 * W 2 * W 1 * W 1
    let R := range (K*m) \ (range m).image (fun i => K*i)
    (-((m:ℝ)^3) < (∑ j ∈ R, T j).re) := by
  let B := range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m
  let F := fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      a.1^5+a.2.1^5+2*a.2.2.1^5+3*a.2.2.2.1^5+4*a.2.2.2.2.1^5+
      5*a.2.2.2.2.2.1^5+7*a.2.2.2.2.2.2.1^5+14*a.2.2.2.2.2.2.2^5
  let K := 38*m^4+m^8
  have hM : K*m = 38*m^5+m^9 := by unfold K;ring
  have hK : 0<K := by unfold K;positivity
  have hm' : 0 < m^5 := by positivity
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (K*m) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (by positivity)⟩
  refine ⟨K,ζ,by omega,le_rfl,hζ,?_⟩
  intro T R
  have he : (∑ j ∈ R, T j).re + (m:ℝ) * #(B.filter fun a => F a ≡ n [MOD m]) =
      ((K*m:ℕ):ℝ) * #(B.filter fun a => F a ≡ n [MOD K*m]) :=
    split_samples hm hK (by omega) hζ
  obtain ⟨s,t,u,v,w,x,y,z,hwit⟩ := h
  have hw (i) (hi : i^5 ≤ n) : i < m := by
    by_contra! hle
    exact hn.not_ge ((Nat.pow_le_pow_left hle 5).trans hi)
  have hpos : 1 ≤ #(B.filter fun a => F a ≡ n [MOD K*m]) := by
    apply card_pos.mpr
    refine ⟨(s,t,u,v,w,x,y,z),mem_filter.mpr ⟨?_,?_⟩⟩
    · simp only [B,mem_product,mem_range]
      exact ⟨hw s (by omega),hw t (by omega),hw u (by omega),hw v (by omega),
        hw w (by omega),hw x (by omega),hw y (by omega),hw z (by omega)⟩
    · dsimp [F];rw [hwit]
  have hub : #(B.filter fun a => F a ≡ n [MOD m]) ≤ m^8 := by
    refine le_trans (card_filter_le _ _) ?_
    simp only [B,card_product,card_range]
    exact le_of_eq (by ring)
  have hh : K*m ≤ K*m * #(B.filter fun a => F a ≡ n [MOD K*m]) :=
    Nat.le_mul_of_pos_right _ hpos
  have hlarge : (m:ℝ) * #(B.filter fun a => F a ≡ n [MOD m]) ≤
      ((K*m:ℕ):ℝ) * #(B.filter fun a => F a ≡ n [MOD K*m]) := by
    exact_mod_cast (Nat.mul_le_mul_left m hub).trans ((show m*m^8 ≤ K*m by nlinarith).trans hh)
  linarith [show 0 < (m:ℝ)^3 by positivity]

lemma represents (h1 : H1) (h2 : H2) (n : ℕ) :
    ∃ s t u v w x y z : ℕ,
      s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0,0,0,0,0,0,0,0,by simp [hz]⟩
    by_cases hf : ∀ d : ℕ, 1 < d → ¬ d^5 ∣ n
    · by_cases hsmall : n ≤ 1000000
      · exact h1 n hsmall hf
      obtain ⟨m,K,ζ,hm,_,hn,hM,_,hζ,hr⟩ := h2 n (by omega) hf
      exact bridge hm hM hn hζ hr
    push Not at hf
    obtain ⟨d,hd,b,he⟩ := hf
    have hb : 0 < b := Nat.pos_of_mul_pos_left (he ▸ (by omega : 0 < n) : 0 < d^5*b)
    have hlt : b < n := by
      rw [he]
      exact lt_mul_of_one_lt_left hb (one_lt_pow₀ hd (by decide))
    obtain ⟨s,t,u,v,w,x,y,z,h⟩ := ih b hlt
    refine ⟨d*s,d*t,d*u,d*v,d*w,d*x,d*y,d*z,?_⟩
    rw [he,← h]
    ring


open OMA.S_oeis_a271169

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354372
-- The final finiteness and sorting argument follows @Zihanbubu's positive lemma.
theorem main : H1 → H2 → OMA.R_oeis_a271169_R1.H1 := by
  intro h1 h2 n
  obtain ⟨s,t,u,v,w,x,y,z,he⟩ := represents h1 h2 n
  unfold a
  refine (Set.ncard_pos ?_).mpr ?_
  · apply (Set.finite_Iic (n,n,n,n,n,n,n,n)).subset
    rintro ⟨i,j,k,l,o,p,q,r⟩ hm
    change P n i j k l o p q r at hm
    have hh := hm.2
    change i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ l ≤ n ∧ o ≤ n ∧ p ≤ n ∧ q ≤ n ∧ r ≤ n
    have low (b : ℕ) : b ≤ b^5 := Nat.le_self_pow (by decide) b
    have := low i
    have := low j
    have := low k
    have := low l
    have := low o
    have := low p
    have := low q
    have := low r
    omega
  · rcases le_total s t with h|h
    · exact ⟨(s,t,u,v,w,x,y,z),h,he⟩
    · exact ⟨(t,s,u,v,w,x,y,z),h,by simpa only [add_comm (s^5) (t^5)] using he⟩

end OMA.R_oeis_a271169_R1_H1_R2
