import OMAReductions.R_oeis_a297475_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A297475
-- Continuing the Rush reduction in PR 220303.
namespace OMA.R_oeis_a297475_R1_H2_R1_H2_R1_H2_R1
open Nat OMA.S_oeis_a297475

/-!
# Descent and an exact count modulo four for inverse totients

There are three ingredients.

* A necessary condition for a smallest counterexample comes from removing a
  common divisor d. If k = φ(d)m, d is coprime to m and no p dividing d has
  p−1 dividing m, a fiber contained in the multiples of d is exactly d times
  the fiber at m. Thus the quotient of endpoints and cardinality survive.
* Extend the groups of four in @sunidhiashtekar's PR 220303 to every fiber
  in the conjecture, without requiring k coprime to 15. Only the even
  preimages divisible by 9 or 25 are left, counted at k/3 and k/5.
* For the lower threshold use the certificate from my separate proof of the
  preceding interval. The argument bounds odd preimages by a power inequality,
  then checks smaller witnesses for all possible minima below k = 2480.

The earlier notes by @vavo and @thehalvo on the A297475 board discuss
large prime multipliers and grouping after removing 2,3,5. The descent here
allows arbitrary composite d satisfying the displayed local conditions.
Source: https://github.com/lefttosolve2/open-math-agents/pull/220303
Source: https://github.com/PythonProgrammer77/open-math-agents/tree/ae642b0f6568529666d7ea4725f79aa6437ba9b8/supplements/2026-12-28/A297475
-/

/-- An odd inverse cannot be too large. Only 3 costs a factor in this estimate. -/
theorem odd_inverse (n : ℕ) (hn : Odd n) : n^4 ≤ 3*n.totient^5 := by
  suffices ∀ n : ℕ, Odd n → n^4 ≤ 3*n.totient^5 ∧ (¬3 ∣ n → n^4 ≤ n.totient^5) from
    (this n hn).1
  intro m
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro ho
    have ⟨op,oa⟩ := Nat.odd_mul.mp ho
    have ⟨big,small⟩ := ih oa
    have step (r : ℕ) (le : p^4 ≤ r^5) (eq : (p*a).totient=r*a.totient) :
        (p*a)^4 ≤ 3*(p*a).totient^5 ∧ (¬3 ∣ p*a → (p*a)^4 ≤ (p*a).totient^5) := by
      rw [eq,mul_pow,mul_pow]
      constructor
      · exact (Nat.mul_le_mul le big).trans_eq (by ring)
      · exact fun h => Nat.mul_le_mul le (small (fun d => h (dvd_mul_of_dvd_right d _)))
    by_cases d : p ∣ a
    · exact step p (Nat.pow_le_pow_right hp.pos (by decide)) (Nat.totient_mul_of_prime_of_dvd hp d)
    have te := Nat.totient_mul_of_prime_of_not_dvd hp d
    by_cases e : p = 3
    · subst p
      rw [te,mul_pow,mul_pow]
      constructor
      · exact (Nat.mul_le_mul (show 3^4 ≤ 3*(3-1)^5 by decide) (small d)).trans_eq (by ring)
      · simp
    refine step (p-1) ?_ te
    obtain ⟨b,hb⟩ : ∃ b : ℕ, p=b+5 :=
      ⟨p-5,by have := hp.two_le; have := Nat.odd_iff.mp op; omega⟩
    rw [hb,show b+5-1=b+4 by omega]
    nlinarith [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3),Nat.zero_le (b^4),Nat.zero_le (b^5)]

/- A lower threshold requiring only a least odd preimage that is also
the least positive preimage. No hypothesis on the greatest preimage is needed. -/
private theorem threshold_aux (value : ℕ → ℕ) (offsets : List (ℕ × ℕ))
    (eval : ∀ n, value n = n.totient)
    (checked : (Nat.allLTTR 2304 fun i _ =>
      let u : ℕ := 10*i+5
      let k : ℕ := value u
      if k<2480 ∧ 3*k<2*u ∧ k%4=0 ∧ (k%3=0 ∨ k%5=0) then
        List.any offsets (fun (z : ℕ × ℕ) => ((z.1 : ℕ) == k) && (decide (0<z.2 ∧ z.2<u) && (value z.2 == k)))
      else true) = true)
    {k u : ℕ} (ho : Odd u) (hu : u.totient=k)
    (least : ∀ x : ℕ, 0<x → x.totient=k → u≤x)
    (density : 3*k<2*u) (d4 : 4 ∣ k) (alt : 3 ∣ k ∨ 5 ∣ k) (du : 5 ∣ u) :
    2480 ≤ k := by
  by_contra! small
  have limit : u < 23040 := by
    have ub := odd_inverse u ho
    rw [hu] at ub
    by_contra! big
    have lo := Nat.pow_le_pow_left big 4
    have hi := Nat.pow_le_pow_left (show k ≤ 2479 by omega) 5
    omega
  have repr : u=10*(u/10)+5 := by have := Nat.odd_iff.mp ho; omega
  have e := Nat.allLTTR_eq_true.mp checked (u/10) (by omega)
  have hv : value u = k := (eval u).trans hu
  dsimp only at e
  rw [←repr,hv,if_pos (show k<2480 ∧ 3*k<2*u ∧ k%4=0 ∧ (k%3=0 ∨ k%5=0) by omega)] at e
  obtain ⟨z,_,ok⟩ := List.any_eq_true.mp e
  obtain ⟨va,vb⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have ⟨hpos,hlt⟩ := of_decide_eq_true va
  have he := eq_of_beq vb
  exact Nat.not_lt_of_le (least z.2 hpos ((eval z.2).symm.trans he)) hlt


set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem threshold {k u : ℕ} (ho : Odd u) (hu : u.totient=k)
    (least : ∀ x : ℕ, 0<x → x.totient=k → u≤x)
    (density : 3*k<2*u) (d4 : 4 ∣ k) (alt : 3 ∣ k ∨ 5 ∣ k) (du : 5 ∣ u) :
    2480 ≤ k := by
  let aux : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) Nat.totient
    (fun _ f n => if n ≤ 1 then n else
      let p := n.minFac
      let m := n/p
      (if m%p=0 then p else p-1) * f m)
  have aux_eq (t n : ℕ) : aux t n = n.totient := by
    induction t generalizing n with
    | zero => rfl
    | succ t ih =>
      change (if n ≤ 1 then n else (if n/n.minFac%n.minFac=0 then n.minFac else n.minFac-1)*aux t (n/n.minFac)) = _
      split
      · interval_cases n <;> simp
      · rename_i h
        let p := n.minFac
        let m := n / p
        have pr : p.Prime := Nat.minFac_prime (by omega)
        have prod : p*m=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
        change (if m%p=0 then p else p-1) * aux t m = _
        rw [ih]
        by_cases dv : p ∣ m
        · rw [if_pos (Nat.mod_eq_zero_of_dvd dv),←Nat.totient_mul_of_prime_of_dvd pr dv,prod]
        · rw [if_neg (mt Nat.dvd_of_mod_eq_zero dv),←Nat.totient_mul_of_prime_of_not_dvd pr dv,prod]

  let value : ℕ → ℕ := aux 16
  let offsets : List (ℕ × ℕ) :=
    [(24,35),(40,41),(48,65),(72,73),(80,123),(96,97),(120,143),
     (144,185),(200,275),(216,247),(240,241),(288,323),(320,425),(336,337),
     (360,403),(384,485),(400,401),(432,433),(480,527),(528,623),(560,725),
     (576,577),(600,601),(624,689),(640,641),(648,703),(672,673),(720,779),
     (768,769),(800,1025),(816,959),(864,949),(880,881),(960,1037),(1000,1111),
     (1008,1009),(1040,1325),(1056,1139),(1080,1147),(1104,1385),(1120,1189),(1152,1153),
     (1200,1201),(1248,1249),(1280,1923),(1296,1297),(1344,1469),(1392,1631),(1440,1517),
     (1520,2283),(1536,1649),(1584,1679),(1600,1601),(1680,1763),(1728,1843),(1760,2057),
     (1776,1777),(1800,1801),(1824,2285),(1840,1927),(1872,1873),(1920,2123),(1944,2071),
     (1968,2905),(2000,2525),(2016,2017),(2080,2081),(2112,2113),(2160,2161),(2208,2363),
     (2240,2825),(2256,3387),(2304,2509),(2320,2419),(2352,2561),(2400,2501),(2448,2603)]

  refine threshold_aux value offsets (aux_eq 16) ?_ ho hu least density d4 alt du
  unfold value aux offsets
  decide +kernel

/-- Exact dilation of a fiber. The common divisor need not be a prime.
The forward direction uses p*d ∣ d*y if p divides both d and y.
The reverse direction uses p−1 ∣ φ(y) if p divides y. -/
theorem dilation {d m : ℕ} (hd : 1 < d) (cop : d.Coprime m)
    (avoid : ∀ p : ℕ, p.Prime → p ∣ d → ¬p-1 ∣ m)
    (shared : ∀ x ∈ S (d.totient*m), d ∣ x) :
    S (d.totient*m) = (fun y => d*y) '' S m := by
  have hp : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  ext x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := shared x hx
    have cy : d.Coprime y := by
      apply Nat.coprime_of_dvd
      intro p pr dp dy
      have dv : p*d ∣ d*y := by rw [mul_comm p]; exact Nat.mul_dvd_mul_left d dy
      have t := Nat.totient_dvd_of_dvd dv
      rw [Nat.totient_mul_of_prime_of_dvd pr dp,hx.2,mul_comm p] at t
      have g := Nat.dvd_of_mul_dvd_mul_left hp t
      exact (pr.coprime_iff_not_dvd.mp (cop.of_dvd_left dp)) g
    have e := hx.2
    rw [Nat.totient_mul cy] at e
    have yp : 0 < y := Nat.pos_of_mul_pos_left hx.1
    exact ⟨y,⟨yp,Nat.eq_of_mul_eq_mul_left hp e⟩,rfl⟩
  · rintro ⟨y,⟨yp,ey⟩,rfl⟩
    have cy : d.Coprime y := by
      apply Nat.coprime_of_dvd
      intro p pr dp dy
      have t := Nat.totient_dvd_of_dvd dy
      rw [Nat.totient_prime pr,ey] at t
      exact avoid p pr dp t
    exact ⟨Nat.mul_pos (by omega) yp,by rw [Nat.totient_mul cy,ey]⟩

/-- Dilation preserves the count and the quotient of the endpoints. -/
theorem contract {d m k : ℕ} (hd : 0<d) (hk : InSeq k)
    (eq : S k = (fun y => d*y) '' S m) :
    InSeq m ∧ (S k).ncard=(S m).ncard ∧ sInf (S k)=d*sInf (S m) := by
  have card : (S k).ncard=(S m).ncard := by
    rw [eq]
    exact Set.ncard_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
  have count := hk.1
  rw [card] at count
  have nonempty := Set.nonempty_of_ncard_ne_zero (s:=S m) (by omega)
  have lo : sInf (S k)=d*sInf (S m) := by
    apply le_antisymm
    · apply Nat.sInf_le
      rw [eq]
      exact ⟨_,Nat.sInf_mem nonempty,rfl⟩
    · have mem := (Rush.endpoints hk).1
      rw [eq] at mem
      obtain ⟨x,hx,e⟩ := mem
      rw [←eq] at e
      rw [←e]
      exact Nat.mul_le_mul_left _ (Nat.sInf_le hx)
  have bdd := (Rush.finite_fiber m).bddAbove
  have hi : sSup (S k)=d*sSup (S m) := by
    apply le_antisymm
    · have mem := Nat.sSup_mem (Set.nonempty_of_ncard_ne_zero (s:=S k) (by omega))
        (Rush.finite_fiber k).bddAbove
      rw [eq] at mem
      obtain ⟨x,hx,e⟩ := mem
      rw [←eq] at e
      rw [←e]
      exact Nat.mul_le_mul_left _ (le_csSup bdd hx)
    · apply le_csSup (Rush.finite_fiber k).bddAbove
      rw [eq]
      exact ⟨_,Nat.sSup_mem nonempty bdd,rfl⟩
  have dv := hk.2
  rw [lo,hi] at dv
  exact ⟨⟨count,Nat.dvd_of_mul_dvd_mul_left hd dv⟩,card,lo⟩

-- The four scales and the power-of-two replacements adapt @sunidhiashtekar, PR 220303.
private theorem phi2e (z : ℕ) (hz : 2 ∣ z) : (2*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_dvd (by decide) hz
private theorem phi3 (z : ℕ) (hz : ¬3 ∣ z) : (3*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi5 (z : ℕ) (hz : ¬5 ∣ z) : (5*z).totient = 4*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi4e (z : ℕ) (hz : 2 ∣ z) : (4*z).totient = 4*z.totient := by
  rw [show 4*z=2*(2*z) by omega,phi2e _ (by omega),phi2e _ hz];omega
private theorem phi8e (z : ℕ) (hz : 2 ∣ z) : (8*z).totient = 8*z.totient := by
  rw [show 8*z=2*(4*z) by omega,phi2e _ (by omega),phi4e _ hz];omega
private theorem phi15 (z : ℕ) (hu : (¬3∣z ∧ ¬5∣z)) : (15*z).totient = 8*z.totient := by
  obtain ⟨a,b⟩ := hu
  rw [show 15*z=3*(5*z) by omega,phi3 _ (by omega),phi5 _ b];omega

private theorem root_dvd {k z : ℕ} (hk : InSeq k)
    (h5 : 5 ∣ sInf (S k)) (hz : z∈S k) (he : 2 ∣ z) (hu : (¬3∣z ∧ ¬5∣z)) :
    16 ∣ z := by
  have ⟨_,_,maximal,unique⟩ := Rush.endpoints hk
  have ⟨hz0,hφ⟩ := hz
  have ⟨h3z,h5z⟩ := hu
  by_contra! h16
  by_cases h4 : 4 ∣ z
  · by_cases h8 : 8 ∣ z
    · obtain ⟨b,rfl⟩ := h8
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (8*b).totient=4*b.totient := by
        rw [show 8*b=4*(2*b) by omega,phi4e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 5*b ∈ S k := ⟨by omega,by rw [phi5 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      have h12 : 12*b ∈ S k := by
        refine ⟨by omega,?_⟩
        rw [show 12*b=3*(2*(2*b)) by omega,phi3 _ (by omega),phi2e _ (by omega),
            Nat.totient_two_mul_of_odd ho]
        omega
      have := le_csSup (Rush.finite_fiber k).bddAbove h12
      omega
    · obtain ⟨b,rfl⟩ := h4
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (4*b).totient=2*b.totient := by
        rw [show 4*b=2*(2*b) by omega,phi2e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 3*b ∈ S k := ⟨by omega,by rw [phi3 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
  · obtain ⟨b,rfl⟩ := he
    have ho : Odd b := by rw [Nat.odd_iff]; omega
    have hx : b∈S k := ⟨by omega, (Nat.totient_two_mul_of_odd ho).symm.trans hφ⟩
    have := unique _ hx ho
    omega

private theorem scaled_phi (t : ℕ) (hu : (¬3∣t ∧ ¬5∣t)) (i : Fin 4) :
    ((![16,24,20,30] i : ℕ)*t).totient = (16*t).totient := by
  obtain ⟨ha,hb⟩ := hu
  have h16 : (16*t).totient = 8*(2*t).totient := by
    rw [show 16*t=8*(2*t) by omega, phi8e _ (by omega)]
  fin_cases i
  · rfl
  · change (24*t).totient=_
    rw [show 24*t=3*(4*(2*t)) by omega,phi3 _ (by omega),phi4e _ (by omega),h16];omega
  · change (20*t).totient=_
    rw [show 20*t=5*(2*(2*t)) by omega,phi5 _ (by omega),phi2e _ (by omega),h16];omega
  · change (30*t).totient=_
    rw [show 30*t=15*(2*t) by omega,phi15 _ ⟨by omega,by omega⟩,h16]

private theorem partition {k x : ℕ} (hk : InSeq k) (h9 : ¬9∣x) (h25 : ¬25∣x)
    (h5 : 5 ∣ sInf (S k)) (hx : x∈S k) (he : 2∣x) :
    ∃ (i : Fin 4) (t : ℕ), (¬3∣t ∧ ¬5∣t) ∧ (![16,24,20,30] i : ℕ)*t=x := by
  have ⟨hx0,hxφ⟩ := hx
  by_cases a : 3∣x <;> by_cases b : 5∣x
  · exact ⟨3,x/30,⟨by omega,by omega⟩,show 30*(x/30)=x by omega⟩
  · obtain ⟨z, rfl⟩ := a
    have u : (¬3∣(2*z) ∧ ¬5∣(2*z)) := ⟨by omega,by omega⟩
    have hf : (2*z).totient=k := by
      rw [phi2e _ (by omega)];rw [phi3 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h5 (show 2*z ∈ S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨1,z/8,⟨by omega,by omega⟩,show 24*(z/8)=3*z by omega⟩
  · obtain ⟨z,rfl⟩ := b
    have u : (¬3∣(4*z) ∧ ¬5∣(4*z)) := ⟨by omega,by omega⟩
    have hf : (4*z).totient=k := by
      rw [phi4e _ (by omega)];rw [phi5 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h5 (show 4*z∈S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨2,z/4,⟨by omega,by omega⟩,show 20*(z/4)=5*z by omega⟩
  · have dv := root_dvd hk h5 hx he ⟨a,b⟩
    exact ⟨0,x/16,⟨by omega,by omega⟩,show 16*(x/16)=x by omega⟩

/-- Count the even preimages which are multiples of neither 9 nor 25. -/
theorem low_count {k : ℕ} (hk : InSeq k) (h5 : 5∣sInf (S k)) :
    4 ∣ ({x : ℕ | x ∈ S k ∧ 2∣x ∧ ¬9∣x ∧ ¬25∣x} : Set ℕ).ncard := by
  classical
  let B : Set ℕ := {t | (¬3∣t ∧ ¬5∣t) ∧ 16*t ∈ S k}
  let L : Set ℕ := {x | x ∈ S k ∧ 2∣x ∧ ¬9∣x ∧ ¬25∣x}
  let f : Fin 4 × ℕ → ℕ := fun v => (![16,24,20,30] v.1 : ℕ)*v.2
  have card : ((Set.univ : Set (Fin 4)) ×ˢ B).ncard = L.ncard := by
    refine Set.ncard_congr (fun v _ => f v) ?_ ?_ ?_
    · rintro ⟨i,t⟩ ⟨_,ht⟩
      change (¬3∣t ∧ ¬5∣t) ∧ 16*t ∈ S k at ht
      have he := (scaled_phi t ht.1 i).trans ht.2.2
      have ht0 := ht.2.1
      have ⟨a,b⟩ := ht.1
      refine ⟨⟨?_,he⟩,?_⟩ <;> fin_cases i <;> norm_num [f] at * <;> omega
    · rintro ⟨i,t⟩ ⟨j,s⟩ ⟨_,ht⟩ ⟨_,hs⟩ e
      have ⟨a,b⟩ : ¬3∣t ∧ ¬5∣t := ht.1
      have ⟨c,d⟩ : ¬3∣s ∧ ¬5∣s := hs.1
      fin_cases i <;> fin_cases j <;> norm_num [f] at e ⊢ <;> omega
    · rintro x ⟨hx,he,h9,h25⟩
      obtain ⟨i,t,ht,rfl⟩ := partition hk h9 h25 h5 hx he
      refine ⟨(i,t),⟨Set.mem_univ _,ht,?_,(scaled_phi t ht i).symm.trans hx.2⟩,rfl⟩
      have := hx.1
      by_contra! h
      rw [show t=0 by omega,mul_zero] at this
      omega
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_fin] at card
  exact ⟨_,card.symm⟩

/-- Division by a prime gives a bijection on the part divisible by its square.
The extra predicate can exclude overlap with a previous part. -/
private theorem high_count {p k : ℕ} (pr : p.Prime) (A : ℕ → Prop) :
    ({x : ℕ | x ∈ S k ∧ p*p∣x ∧ A x} : Set ℕ).ncard =
      if p∣k then ({y : ℕ | y ∈ S (k/p) ∧ p∣y ∧ A (p*y)} : Set ℕ).ncard else 0 := by
  have eq : {x : ℕ | x ∈ S k ∧ p*p∣x ∧ A x} =
      (fun y => p*y) '' {y : ℕ | y ∈ S (k/p) ∧ p∣y ∧ A (p*y) ∧ p∣k} := by
    ext x
    constructor
    · rintro ⟨⟨pos,e⟩,⟨t,rfl⟩,ok⟩
      rw [mul_assoc,Nat.totient_mul_of_prime_of_dvd pr (dvd_mul_right _ _)] at e
      rw [mul_assoc] at pos ok ⊢
      refine ⟨p*t,⟨⟨Nat.pos_of_mul_pos_left pos,?_⟩,dvd_mul_right _ _,ok,⟨_,e.symm⟩⟩,rfl⟩
      rw [←e,Nat.mul_div_cancel_left _ pr.pos]
    · rintro ⟨y,⟨⟨pos,e⟩,dy,ok,dk⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos pr.pos pos,?_⟩,Nat.mul_dvd_mul_left p dy,ok⟩
      rw [Nat.totient_mul_of_prime_of_dvd pr dy,e,Nat.mul_div_cancel' dk]
  rw [eq,Set.ncard_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
  by_cases h : p ∣ k <;> simp [h]

/-- All even preimages outside the four-element blocks come from the smaller
totients k/3 and k/5. Exclude multiples of 9 from the second count. -/
theorem count_formula {k : ℕ} (hk : InSeq k) (h5 : 5 ∣ sInf (S k)) :
    (S k).ncard%4 =
      (1 + (if 3∣k then ({y : ℕ | y ∈ S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0)
         + (if 5∣k then ({y : ℕ | y ∈ S (k/5) ∧ 10∣y ∧ ¬9∣y} : Set ℕ).ncard else 0))%4 := by
  classical
  let L := {x : ℕ | x ∈ S k ∧ 2∣x ∧ ¬9∣x ∧ ¬25∣x}
  let T := {x : ℕ | x ∈ S k ∧ 9∣x ∧ 2∣x}
  let F := {x : ℕ | x ∈ S k ∧ 25∣x ∧ 2∣x ∧ ¬9∣x}
  have hf := Rush.finite_fiber k
  have fl : L.Finite := hf.subset fun _ h => h.1
  have ft : T.Finite := hf.subset fun _ h => h.1
  have ff : F.Finite := hf.subset fun _ h => h.1
  have ⟨hu,ho,_,uniq⟩ := Rush.endpoints hk
  have split : S k = insert (sInf (S k)) (L ∪ (T ∪ F)) := by
    ext x
    simp only [L,T,F,Set.mem_insert_iff,Set.mem_union,Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_cases e : 2 ∣ x
      · right
        by_cases a : 9∣x
        · exact Or.inr (Or.inl ⟨hx,a,e⟩)
        by_cases b : 25∣x
        · exact Or.inr (Or.inr ⟨hx,b,e,a⟩)
        exact Or.inl ⟨hx,e,a,b⟩
      exact Or.inl (uniq x hx (Nat.odd_iff.mpr (by omega)))
    · rintro (rfl|h|h|h)
      · exact hu
      all_goals exact h.1
  have notin : sInf (S k) ∉ L ∪ (T ∪ F) := by
    simp only [L,T,F,Set.mem_union,Set.mem_ofPred_eq]
    rw [Nat.odd_iff] at ho
    omega
  have dis1 : Disjoint L (T ∪ F) := by
    rw [Set.disjoint_left]
    rintro x ⟨_,_,a,b⟩ (h|h)
    · exact a h.2.1
    · exact b h.2.1
  have dis2 : Disjoint T F :=
    Set.disjoint_left.mpr fun _ h g => g.2.2.2 h.2.1
  have ct : T.ncard =
      if 3∣k then ({y : ℕ | y ∈ S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0 := by
    have e := high_count (k:=k) (by decide : Nat.Prime 3) (fun x => 2∣x)
    have he (y : ℕ) : (3∣y ∧ 2∣3*y) ↔ 6∣y := by omega
    simpa only [he] using e
  have cf : F.ncard =
      if 5∣k then ({y : ℕ | y ∈ S (k/5) ∧ 10∣y ∧ ¬9∣y} : Set ℕ).ncard else 0 := by
    have e := high_count (k:=k) (by decide : Nat.Prime 5) (fun x => 2∣x ∧ ¬9∣x)
    have he (y : ℕ) : (5∣y ∧ 2∣5*y ∧ ¬9∣5*y) ↔ (10∣y ∧ ¬9∣y) := by omega
    simpa only [he] using e
  have lc : 4 ∣ L.ncard := low_count hk h5
  rw [split,Set.ncard_insert_of_notMem notin (fl.union (ft.union ff)),
      Set.ncard_union_eq dis1 fl (ft.union ff),Set.ncard_union_eq dis2 ft ff,←ct,←cf]
  omega

/-- Exactly one of the two smaller counts can contribute. -/
def H1 : Prop :=
  ∀ k q : ℕ, 2480 ≤ k → InSeq k → 3*k<2*sInf (S k) → 4∣k → 5∣sInf (S k) →
    (S k).ncard ≠ 2 →
    (∀ d m : ℕ, 2 < d → ¬5∣d → k=d.totient*m → d.Coprime m →
      (∀ p : ℕ, p.Prime → p∣d → ¬p-1∣m) → ∃ x ∈ S k, ¬d∣x) →
    (q=3 ∧ ¬5∣k ∨ q=5 ∧ ¬3∣k) → q∣k →
    4 ∣ ({y : ℕ | y ∈ S (k/q) ∧ 2*q∣y} : Set ℕ).ncard

/-- Both counts, counting their overlap only once. -/
def H2 : Prop :=
  ∀ k : ℕ, 2480 ≤ k → InSeq k → 3*k<2*sInf (S k) → 4∣k → 5∣sInf (S k) →
    (S k).ncard ≠ 2 →
    (∀ d m : ℕ, 2 < d → ¬5∣d → k=d.totient*m → d.Coprime m →
      (∀ p : ℕ, p.Prime → p∣d → ¬p-1∣m) → ∃ x ∈ S k, ¬d∣x) →
    15∣k →
    4 ∣ ({y : ℕ | y ∈ S (k/3) ∧ 6∣y} : Set ℕ).ncard +
      ({y : ℕ | y ∈ S (k/5) ∧ 10∣y ∧ ¬9∣y} : Set ℕ).ncard

theorem main : H1 → H2 → OMA.R_oeis_a297475_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ seq _ _ _ div ne
  classical
  by_contra fail
  let Bad := fun k : ℕ => InSeq k ∧ 5∣sInf (S k) ∧ (S k).ncard≠2 ∧ (S k).ncard%4≠1
  have someBad : ∃ k, Bad k := ⟨K,seq,div,ne,fail⟩
  let k := Nat.find someBad
  obtain ⟨hk,five,n2,bad⟩ : Bad k := Nat.find_spec someBad
  obtain ⟨least,odd,_,_⟩ := Rush.endpoints hk
  have positive : 0 < k := least.2 ▸ (Nat.totient_pos.mpr least.1)
  have dense : 3*k<2*sInf (S k) := by
    rcases lt_trichotomy (2*sInf (S k)) (3*k) with lo|e|hi
    · exact (n2 (Rush.two_below_threshold hk lo)).elim
    · exact (bad (Rush.mod_four_on_boundary hk e five n2)).elim
    · exact hi
  have four : 4∣k := by
    have h := Nat.totient_dvd_of_dvd five
    rwa [show Nat.totient 5 = 4 by decide,least.2] at h
  have alt : 3∣k ∨ 5∣k := by
    by_contra! h
    exact bad (Rush.mod_four hk h.1 h.2 five)
  have bound := threshold odd least.2 (fun x hx eq =>
    Nat.sInf_le (show x ∈ S k from ⟨hx,eq⟩)) dense four alt five
  have escape : ∀ d m : ℕ, 2 < d → ¬5∣d → k=d.totient*m → d.Coprime m →
      (∀ p : ℕ, p.Prime → p∣d → ¬p-1∣m) → ∃ x ∈ S k, ¬d∣x := by
    intro d m hd h5 eq cop avoid
    by_contra! shared
    have im : S k = (fun y => d*y) '' S m := by
      rw [eq] at shared ⊢
      exact dilation (by omega) cop avoid shared
    obtain ⟨hm,card,lo⟩ := contract (by omega) hk im
    have d5 : 5 ∣ sInf (S m) := by
      rw [lo] at five
      exact ((show Nat.Prime 5 by decide).dvd_mul.mp five).resolve_left h5
    have phi : 1 < d.totient :=
      Nat.lt_of_not_ge (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_two_of_totient_le_one (by omega) h)
        omega)
    have mp : 0 < m := Nat.pos_of_mul_pos_left (show 0 < d.totient*m by omega)
    have mk : m < k := by
      rw [eq]
      exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right phi mp)
    rw [card] at n2 bad
    exact Nat.find_min someBad mk ⟨hm,d5,n2,bad⟩
  apply bad
  rw [count_formula hk five]
  by_cases a : 3∣k
  · by_cases b : 5∣k
    · have := h2 k bound hk dense four five n2 escape (by omega)
      rw [if_pos a,if_pos b]
      omega
    · have t := h1 k 3 bound hk dense four five n2 escape (Or.inl ⟨rfl,b⟩) a
      rw [if_pos a,if_neg b]
      norm_num at t ⊢
      omega
  · have b := alt.resolve_left a
    have t := h1 k 5 bound hk dense four five n2 escape (Or.inr ⟨rfl,a⟩) b
    have e : {y : ℕ | y ∈ S (k/5) ∧ 10∣y ∧ ¬9∣y} =
        {y : ℕ | y ∈ S (k/5) ∧ 10∣y} := by
      ext y
      constructor
      · exact fun h => ⟨h.1,h.2.1⟩
      · rintro ⟨hy,hd⟩
        refine ⟨hy,hd,?_⟩
        intro g
        have d := Nat.totient_dvd_of_dvd g
        rw [show Nat.totient 9=6 by decide,hy.2] at d
        omega
    rw [if_neg a,if_pos b,e]
    norm_num at t ⊢
    omega

end OMA.R_oeis_a297475_R1_H2_R1_H2_R1_H2_R1
