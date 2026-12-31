import OMAReductions.R_oeis_a373610_R1_H2_R2_H2_R1

-- Reduction oeis-a373610.R1.H2.R2.H2.R1.H2.R1 of step oeis-a373610.R1.H2.R2.H2.R1.H2
-- Credit: @PythonProgrammer77


/-!
# Practical plus octagonal numbers, n = 4 modulo 8

Work at the unique scale d = 3^a for which 12d² ≤ n < 108d².
The largest residue J in the argument is the index in [0,6d)
given by the ternary root modulo 6d. An exception forces J=i+4d,
where i is even and 0 ≤ i < 2d. The two preceding indices
i and i+2d give differences 4dq and 4dp with p,q prime.
Theorem prime_pair proves all of this without either hypothesis.

Theorem congruence_classes excludes 27 of the 35 residue classes
modulo 35 for the entire branch from n=972. For the remaining
pairs we distinguish a repeated octagonal root modulo seven (H1)
from no root modulo seven (H2). Both steps remain open.

The ternary root theorem is in the earlier R2 reduction. The
practicality lemmas mul_small, mul_digits, digits, extra_digits,
practical_modulus and octagonal identities are from the parent.
-/

namespace OMA.R_oeis_a373610_R1_H2_R2_H2_R1_H2_R1
open OMA.S_oeis_a373610 OctagonalTernary Finset

/-- With t = 4d practical, a composite multiplier up to 24d is harmless.
Put the smaller factor first. -/
theorem composite_mul {d q : ℕ} (hd : 0 < d) (hp : IsPractical (4*d))
    (lo : 2 ≤ q) (hi : q ≤ 24*d) (h : ¬q.Prime) : IsPractical (4*d*q) := by
  obtain ⟨a,⟨b,e⟩,ha,ha'⟩ := (Nat.not_prime_iff_exists_dvd_lt lo).mp h
  have hb : 2 ≤ b := by
    by_contra! hh
    interval_cases b <;> norm_num at e <;> omega
  have bounds : a ≤ 8*d ∨ b ≤ 8*d := by
    by_contra! hh
    nlinarith [hh.1, hh.2, Nat.mul_le_mul_left d hd]
  have step (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hu' : u ≤ 8*d)
      (eq : q = u*v) : IsPractical (4*d*q) := by
    have hv' : v ≤ 12*d := by nlinarith
    have e' : v ≤ 2*(4*d*u) := by nlinarith
    rw [eq,← mul_assoc]
    exact mul_small (mul_small hp (by omega) (by omega)) (by omega) e'
  rcases bounds with h|h
  · exact step a b ha hb h e
  · exact step b a hb ha h (by rw [e,mul_comm])

private theorem double_mod {n k d : ℕ} (hn : n%8=4) (hd : d%2=1)
    (h : k*(3*k-2) ≡ n [MOD 2*d]) : k*(3*k-2) ≡ n [MOD 4*d] := by
  have co : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)).pow_left 2
  refine (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_,h.of_dvd (dvd_mul_left d 2)⟩
  have h2 := h.of_dvd (dvd_mul_right 2 d)
  have := parity k
  rw [Nat.ModEq] at h2 ⊢
  omega

private theorem gap {n k a : ℕ} (hs : n ∈ S) (hn : n%8=4)
    (ha : 0 < a) (h : k*(3*k-2) ≡ n [MOD 2*3^a]) (hl : k*(3*k-2) < n) :
    ∃ q : ℕ, n = k*(3*k-2) + 4*3^a*q ∧
      9*3^a < q ∧ (q ≤ 24*3^a → q.Prime) := by
  have odd : 3^a%2=1 := by rw [Nat.pow_mod]; simp
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hl.le).mp (double_mod hn odd h)
  have hp := practical_modulus a
  have he : n = k*(3*k-2) + 4*3^a*q := by omega
  have hf : ¬ IsPractical (4*3^a*q) := fun hq => hs.2 ⟨_,k,hq,by omega⟩
  have qp : 0 < q := by by_contra! h; rw [show q=0 by omega,mul_zero] at hq; omega
  have hbig : 9*3^a < q := by
    by_contra! hsmall
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have he' : 4*3^b.succ=12*3^b := by rw [pow_succ];ring
    apply hf
    apply mul_digits hp qp
    intro m hm
    apply extra_digits hp he'
    rw [pow_succ] at hsmall
    omega
  refine ⟨q,he,hbig,?_⟩
  intro hhi
  by_contra hc
  have : 0 < 3^a := by positivity
  exact hf (composite_mul this hp (by omega) hhi hc)

private theorem prev {n k l d : ℕ} (hl : l=k+2*d)
    (h : l*(3*l-2) ≡ n [MOD 2*d]) : k*(3*k-2) ≡ n [MOD 2*d] := by
  have a : l ≡ k [MOD 2*d] := by rw [hl,Nat.ModEq,Nat.add_mod_right]
  have c := (a.pow 2).mul_left 3
  rw [←oct_plus,←oct_plus] at c
  exact (Nat.ModEq.add_right_cancel (a.mul_left 2) c).symm.trans h

private theorem below {n k d : ℕ} (lo : 12*d^2 ≤ n) (h : k < 2*d) :
    k*(3*k-2) < n := by
  nlinarith [oct_plus k, Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]

set_option maxHeartbeats 500000 in
/-- An exceptional n forces a pair of primes at the preceding two
indices in the same residue class modulo 2d. -/
theorem prime_pair {a n : ℕ} (ha : 0<a) (hs : n ∈ S) (hn : n%8=4)
    (lo : 12*(3^a)^2 ≤ n) (hi : n < 108*(3^a)^2) :
    ∃ i p q : ℕ, i < 2*3^a ∧ i%2=0 ∧ p.Prime ∧ q.Prime ∧
      9*3^a < p ∧ p < 15*3^a ∧ q < 24*3^a ∧ q+1=p+3*i+3*3^a ∧
      n = i*(3*i-2)+4*3^a*q ∧
      n = (i+2*3^a)*(3*(i+2*3^a)-2)+4*3^a*p ∧
      n < (i+4*3^a)*(3*(i+4*3^a)-2) ∧
      (i+4*3^a)*(3*(i+4*3^a)-2) ≡ n [MOD 12*3^a] := by
  let d := 3^a
  have hd : 0 < d := by unfold d; positivity
  change 12*d^2 ≤ n at lo
  change n < 108*d^2 at hi
  obtain ⟨j,⟨hj,h⟩,_⟩ := OMA.R_oeis_a373610_R1_H2_R2.unique_ternary_root n (a+1)
  change j < 2*3^(a+1)*1 at hj
  change j*(3*j-2) ≡ n [MOD 2*3^(a+1)*1] at h
  rw [mul_one] at h hj
  have jlt : j < 6*d := by rw [pow_succ] at hj; unfold d;omega
  have hp : j*(3*j-2) ≡ n [MOD 12*d] := by
    have he := double_mod hn (by rw [Nat.pow_mod];simp : 3^(a+1)%2=1) h
    rwa [show 4*3^(a+1)=12*d by unfold d;ring] at he
  have high : n < j*(3*j-2) := by
    rcases lt_trichotomy (j*(3*j-2)) n with lt|eq|gt
    · obtain ⟨r,er,hr,_⟩ := gap hs hn (by omega) h lt
      rw [pow_succ] at er hr
      change n = _+4*(d*3)*r at er
      change 9*(d*3)<r at hr
      nlinarith only [er,hi,hr,hd,Nat.zero_le (j*(3*j-2))]
    · have := parity j
      omega
    · exact gt
  have jlo : 2*d ≤ j := by by_contra! hh;exact (not_lt.mpr high.le) (below lo hh)
  have hjd := h.of_dvd (show 2*d ∣ 2*3^(a+1) by rw [pow_succ];exact ⟨3, by unfold d;ring⟩)
  let k := j-2*d
  have ej : j=k+2*d := by unfold k;omega
  have hk := prev ej hjd
  have kl : 2*d ≤ k := by
    by_contra! hh
    obtain ⟨r,er,hr,_⟩ := gap hs hn ha hk (below lo hh)
    change n = _+4*d*r at er
    change 9*d<r at hr
    rw [ej] at high
    nlinarith only [hd,hh,hr,er,high,oct_plus k,oct_plus (k+2*d)]
  let i := k-2*d
  have ek : k=i+2*d := by unfold i;omega
  have il : i < 2*d := by omega
  have hix := prev ek hk
  have ie : i%2=0 := by
    have h2 := hix.of_dvd (dvd_mul_right 2 d)
    have := parity i
    unfold Nat.ModEq at h2
    omega
  obtain ⟨q,eq,hq,hqp⟩ := gap hs hn ha hix (below lo il)
  change n = _+4*d*q at eq
  change 9*d<q at hq
  have lk : k*(3*k-2) < n := by
    rw [ek]
    nlinarith only [hd,il,hq,eq,oct_plus i,oct_plus (i+2*d)]
  obtain ⟨p,ep,hp9,hpp⟩ := gap hs hn ha hk lk
  change n = _+4*d*p at ep
  change 9*d<p at hp9
  have hj4 : j=i+4*d := by omega
  have kl4 : k < 4*d := by omega
  have p15 : p < 15*d := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*d by omega)
    rw [ej] at high
    nlinarith only [hd,kl4,ep,high,oct_plus k,oct_plus (k+2*d)]
  have qe : q+1=p+3*i+3*d := by
    apply mul_left_cancel₀ (by positivity : 4*d ≠ 0)
    rw [ek] at ep
    linarith only [eq,ep,oct_plus i,oct_plus (i+2*d)]
  have q24 : q < 24*d := by omega
  rw [hj4] at high hp
  rw [ek] at ep
  exact ⟨i,p,q,il,ie,hpp (show p≤24*d by omega),hqp q24.le,hp9,p15,q24,qe,eq,ep,high,hp⟩

private theorem sixty (m : ℕ) (hm : m < 168) :
    ∃ s ⊆ (60:ℕ).divisors, ∑ d ∈ s, d = m := by
  have p : IsPractical 60 :=
    mul_small (practical_modulus 1) (show 0 < 5 by decide) (by decide)
  by_cases small : m < 120
  · exact digits p m small
  obtain ⟨s,hs,he⟩ := p.2 (168-m) (by omega)
  refine ⟨_,sdiff_subset (s:=(60:ℕ).divisors) (t:=s),?_⟩
  have ht : ∑ d ∈ (60:ℕ).divisors,d = 168 := by decide +kernel
  have he' := sum_sdiff hs (f:=fun d : ℕ => d)
  simp only [he,ht] at he'
  omega

/-- A full block of digits at scale h, disjoint from the remainder. -/
theorem sixty_scaled (h : ℕ) (p : IsPractical (60*h)) (m : ℕ) (hm : m < 168*h) :
    ∃ s ⊆ (60*h).divisors, ∑ d ∈ s, d = m := by
  have hh : 0 < h := by omega
  obtain ⟨s,hs,es⟩ := sixty (m/h) ((Nat.div_lt_iff_lt_mul hh).mpr hm)
  have lo := Nat.mod_lt m hh
  obtain ⟨r,hr,er⟩ := p.2 (m%h) (by omega)
  have inj : Function.Injective (fun i : ℕ => i*h) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_right hh e
  have dis : Disjoint r (s.image fun i => i*h) := by
    rw [disjoint_left]
    intro d hd hi
    obtain ⟨i,hmem,rfl⟩ := mem_image.mp hi
    have sum : i*h ≤ ∑ d ∈ r,d :=
      single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hd
    have := Nat.le_mul_of_pos_left h (Nat.pos_of_mem_divisors (hs hmem))
    omega
  refine ⟨r ∪ (s.image fun i => i*h), union_subset hr ?_,?_⟩
  · intro d hd
    obtain ⟨i,hmem,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hs hmem)).1 (dvd_refl h),p.1.ne'⟩
  · rw [sum_union dis,sum_image inj.injOn,er,← Finset.sum_mul,es,
      mul_comm (m/h),Nat.mod_add_div]

private theorem oct_congr {m k l : ℕ} (h : k ≡ l [MOD m]) :
    k*(3*k-2) ≡ l*(3*l-2) [MOD m] := by
  have t := (h.pow 2).mul_left 3
  rw [←oct_plus,←oct_plus] at t
  exact Nat.ModEq.add_right_cancel (h.mul_left 2) t

private theorem get_residue {m c j n : ℕ}
    (test : ∀ u v : Fin m, u.val ≠ 0 →
      ∃ i : Fin c, (v.val+u.val*i.val)*(3*(v.val+u.val*i.val)-2)%m=n%m)
    (hm : 0< m) (h : j%m ≠ 0) (k : ℕ) :
    ∃ i : ℕ, i< c ∧ (k+j*i)*(3*(k+j*i)-2) ≡ n [MOD m] := by
  obtain ⟨i,hi⟩ := test ⟨j%m,Nat.mod_lt _ hm⟩ ⟨k%m,Nat.mod_lt _ hm⟩ h
  have hk : k ≡ k%m [MOD m] := (Nat.mod_mod k m).symm
  have hj : j ≡ j%m [MOD m] := (Nat.mod_mod j m).symm
  exact ⟨i.val,i.isLt,(oct_congr (hk.add (hj.mul_right i.val))).trans hi⟩

private theorem crt_index {a m c n : ℕ} (hm : 1< m) (co : Nat.Coprime (2*3^a) m)
    (test : ∀ u v : Fin m, u.val ≠ 0 →
      ∃ i : Fin c, (v.val+u.val*i.val)*(3*(v.val+u.val*i.val)-2)%m=n%m) :
    ∃ k : ℕ, k < 2*3^a*c ∧ k*(3*k-2) ≡ n [MOD 2*(3^a*m)] := by
  obtain ⟨j,⟨hj,h⟩,_⟩ := OMA.R_oeis_a373610_R1_H2_R2.unique_ternary_root n a
  change j < 2*3^a*1 at hj
  change j*(3*j-2) ≡ n [MOD 2*3^a*1] at h
  rw [mul_one] at h hj
  have hne : (2*3^a)%m ≠ 0 := fun e => (by
    have t := co.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero e)
    omega)
  obtain ⟨i,hi,he⟩ := get_residue test (by omega) hne j
  refine ⟨j+2*3^a*i,?_,?_⟩
  · have e := Nat.mul_le_mul_left (2*3^a) (show i+1≤c by omega)
    rw [mul_add,mul_one] at e
    omega
  · rw [←mul_assoc]
    refine (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_,he⟩
    apply Nat.ModEq.trans _ h
    exact oct_congr (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])

private theorem five {a n : ℕ} (hs : n ∈ S) (hn : n%8=4)
    (lo : 36*(3^(a+2))^2 < n) (hi : n < 108*(3^(a+2))^2)
    (r : n%5=0 ∨ n%5=1 ∨ n%5=3) : False := by
  have tab : ∀ u v : Fin 5, u.val ≠ 0 →
      ∃ i : Fin 5, (v.val+u.val*i.val)*(3*(v.val+u.val*i.val)-2)%5=n%5 := by
    rcases r with e|e|e <;> rw [e] <;> decide +kernel
  have co : Nat.Coprime (2*3^(a+1)) 5 :=
    (by decide : Nat.Coprime 2 5).mul_left ((by decide : Nat.Coprime 3 5).pow_left _)
  obtain ⟨k,kl,kh⟩ := crt_index (by decide) co tab
  have odd : (3^(a+1)*5)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp
  have hm := double_mod hn odd kh
  have kt : k*(3*k-2)<n := by
    rw [pow_add] at lo
    rw [pow_succ] at kl
    nlinarith only [oct_plus k, Nat.pow_lt_pow_left kl (by decide : 2≠0),lo,Nat.zero_le k]
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' kt.le).mp hm
  have e : 4*(3^(a+1)*5)=60*3^a := by ring
  rw [e] at hw
  have pw : 0 < w := by by_contra! h; rw [show w=0 by omega,mul_zero] at hw;omega
  have hp : IsPractical (60*3^a) := by
    rw [← e,← mul_assoc]
    apply mul_small (practical_modulus (a+1)) (by decide)
    have : 0 < 3^(a+1) := by positivity
    omega
  have bw : w ≤ 168*3^a := by
    apply le_of_mul_le_mul_left _ hp.1
    rw [pow_add] at hi
    nlinarith only [hi,hw,Nat.sub_le n (k*(3*k-2)),Nat.zero_le ((3^a)^2)]
  exact hs.2 ⟨_,k,mul_digits hp pw (fun m h => sixty_scaled _ hp m (h.trans_le bw)),by omega⟩

private theorem seven {a n : ℕ} (hs : n ∈ S) (hn : n%8=4)
    (lo : 48*(3^(a+2))^2 ≤ n) (hi : n < 108*(3^(a+2))^2)
    (r : n%7=0 ∨ n%7=1 ∨ n%7=5 ∨ (n%7=2 ∧ 588*(3^(a+1))^2 ≤ n)) : False := by
  have co : Nat.Coprime (2*3^(a+1)) 7 :=
    (by decide : Nat.Coprime 2 7).mul_left ((by decide : Nat.Coprime 3 7).pow_left _)
  have aux : ∃ c : ℕ, 3*(2*3^(a+1)*c)^2 ≤ n ∧
      ∀ u v : Fin 7, u.val ≠ 0 →
      ∃ i : Fin c, (v.val+u.val*i.val)*(3*(v.val+u.val*i.val)-2)%7=n%7 := by
    by_cases e : n%7=2
    · refine ⟨7,?_,?_⟩
      · rw [show 3*(2*3^(a+1)*7)^2 = 588*(3^(a+1))^2 by ring]
        omega
      · rw [e]
        decide +kernel
    · refine ⟨6,?_,?_⟩
      · rwa [show 3*(2*3^(a+1)*6)^2 = 48*(3^(a+2))^2 by ring]
      · rcases r with u|u|u|u
        · rw [u];decide +kernel
        · rw [u];decide +kernel
        · rw [u];decide +kernel
        · exact (e u.1).elim
  obtain ⟨c,l,tab⟩ := aux
  obtain ⟨k,kl,kh⟩ := crt_index (by decide) co tab
  have odd : (3^(a+1)*7)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp
  have hm := double_mod hn odd kh
  have kt : k*(3*k-2)<n := by
    nlinarith only [oct_plus k, Nat.pow_lt_pow_left kl (by decide : 2≠0),l,Nat.zero_le k]
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' kt.le).mp hm
  have pw : 0 < w := by by_contra! h; rw [show w=0 by omega,mul_zero] at hw;omega
  have hp : IsPractical (4*(3^(a+1)*7)) := by
    rw [← mul_assoc]
    apply mul_small (practical_modulus (a+1)) (by decide)
    have : 0 < 3^(a+1) := by positivity
    omega
  have bw : w ≤ 2*(4*(3^(a+1)*7)) := by
    apply le_of_mul_le_mul_left _ hp.1
    rw [pow_succ 3 (a+1)] at hi
    nlinarith only [hi,hw,Nat.sub_le n (k*(3*k-2)),Nat.zero_le ((3^(a+1))^2)]
  exact hs.2 ⟨_,k,mul_small hp pw bw,by omega⟩

/-- A whole unbounded family in the 4 modulo 8 branch. -/
theorem congruence_classes {n : ℕ} (hs : n ∈ S) (hn : n%8=4) (hl : 972 ≤ n) :
    (n%5=2 ∨ n%5=4) ∧ (n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=6) := by
  let a := Nat.log 9 (n/972)
  have hl' := Nat.pow_log_le_self 9 (show n/972 ≠ 0 by omega)
  have hu' := Nat.lt_pow_succ_log_self (by decide : 1 < 9) (n/972)
  change 9^a ≤ n/972 at hl'
  change n/972 < 9^(a+1) at hu'
  rw [pow_succ] at hu'
  have he : (3^(a+2))^2 = 9^a*81 := by rw [pow_add,mul_pow,←pow_mul,mul_comm a,pow_mul];rfl
  have lo : 12*(3^(a+2))^2 ≤ n := by rw [he];omega
  have hi : n < 108*(3^(a+2))^2 := by rw [he];omega
  obtain ⟨i,p,q,_,_,_,_,p9,_,_,_,_,ep,_,_⟩ := prime_pair (by omega) hs hn lo hi
  have big : 48*(3^(a+2))^2 ≤ n := by
    have pos : 0 < 3^(a+2) := by positivity
    nlinarith only [ep,oct_plus (i+2*3^(a+2)),Nat.zero_le i,pos,p9,Nat.zero_le (i^2)]
  constructor
  · by_contra h
    exact five hs hn (by omega) hi (by omega)
  · by_contra h
    exact seven hs hn big hi (by omega)

/-- The repeated root modulo seven limits the scale further. -/
def H1 : Prop :=
  ∀ a d i p q n : ℕ, d = 3^(a+2) →
    4005819 < n → 48*d^2 ≤ n → n < 108*d^2 →
    n%8=4 → (n%5=2 ∨ n%5=4) → n%7=2 → n < 588*(3^(a+1))^2 →
    i < 2*d → i%2=0 → p.Prime → q.Prime →
    9*d < p → p < 15*d → q < 24*d → q+1=p+3*i+3*d →
    n = i*(3*i-2)+4*d*q →
    n = (i+2*d)*(3*(i+2*d)-2)+4*d*p →
    n < (i+4*d)*(3*(i+4*d)-2) →
    (i+4*d)*(3*(i+4*d)-2) ≡ n [MOD 12*d] →
    ∃ m k : ℕ, IsPractical m ∧ n=m+k*(3*k-2)

/-- There is no octagonal root modulo five or seven. -/
def H2 : Prop :=
  ∀ a d i p q n : ℕ, d = 3^(a+2) →
    4005819 < n → 48*d^2 ≤ n → n < 108*d^2 →
    n%8=4 → (n%5=2 ∨ n%5=4) → (n%7=3 ∨ n%7=4 ∨ n%7=6) →
    i < 2*d → i%2=0 → p.Prime → q.Prime →
    9*d < p → p < 15*d → q < 24*d → q+1=p+3*i+3*d →
    n = i*(3*i-2)+4*d*q →
    n = (i+2*d)*(3*(i+2*d)-2)+4*d*p →
    n < (i+4*d)*(3*(i+4*d)-2) →
    (i+4*d)*(3*(i+4*d)-2) ≡ n [MOD 12*d] →
    ∃ m k : ℕ, IsPractical m ∧ n=m+k*(3*k-2)

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hs hn _
  by_contra! hn'
  obtain ⟨f,g⟩ := congruence_classes hs hn (by omega)
  let a := Nat.log 9 (n/972)
  have hl' := Nat.pow_log_le_self 9 (show n/972 ≠ 0 by omega)
  have hu' := Nat.lt_pow_succ_log_self (by decide : 1 < 9) (n/972)
  change 9^a ≤ n/972 at hl'
  change n/972 < 9^(a+1) at hu'
  rw [pow_succ] at hu'
  have he : (3^(a+2))^2 = 9^a*81 := by rw [pow_add,mul_pow,←pow_mul,mul_comm a,pow_mul];rfl
  have lo : 12*(3^(a+2))^2 ≤ n := by rw [he];omega
  have hi : n < 108*(3^(a+2))^2 := by rw [he];omega
  obtain ⟨i,p,q,il,ie,pp,qp,p9,p15,q24,eq,eqn,ep,top,cong⟩ := prime_pair (by omega) hs hn lo hi
  have big : 48*(3^(a+2))^2 ≤ n := by
    have pos : 0 < 3^(a+2) := by positivity
    nlinarith only [ep,oct_plus (i+2*3^(a+2)),Nat.zero_le i,pos,p9,Nat.zero_le (i^2)]
  apply hs.2
  by_cases e : n%7=2
  · have hlt : n < 588*(3^(a+1))^2 := by
      by_contra! hg
      exact seven hs hn big hi (.inr (.inr (.inr ⟨e,hg⟩)))
    exact h1 a _ i p q n rfl hn' big hi hn f e hlt il ie pp qp p9 p15 q24 eq eqn ep top cong
  · exact h2 a _ i p q n rfl hn' big hi hn f (by omega) il ie pp qp p9 p15 q24 eq eqn ep top cong

end OMA.R_oeis_a373610_R1_H2_R2_H2_R1_H2_R1
