import OMAReductions.R_oeis_a215174_R2_H4_R1_H2_R1_H2_R1

/-!
The candidates come from OEIS A215174 (n=9) and @ilpoli's 8 December
A215174 note (n=10,11). For each odd prime divisor d=a²+b², a prime
dividing (ax+by)(ax-by) must divide one factor. This makes one of the
two inverse rotations integral. Recursion starting at norm two then
covers all signed, ordered representations. The kernel rejects every
other prime pair by small divisors, and separately checks both primes
of the retained pair. No minimality claim is used.
-/

namespace SplitNorm

def rot (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (a*z.1 - b*z.2, b*z.1 + a*z.2)

def extend (a b : ℤ) (s : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  s.map (rot a b) ++ s.map (rot a (-b))

def covers (m : ℤ) (s : List (ℤ × ℤ)) : Prop :=
  ∀ x y : ℤ, x^2+y^2=m → (x,y) ∈ s

theorem rotate {d a b m x y : ℤ} {s : List (ℤ × ℤ)}
    (h : covers m s) (hd : d = a^2+b^2) (hp : Prime d) (ha : ¬ d ∣ a)
    (he : x^2+y^2=d*m) (hu : d ∣ a*x+b*y) :
    (x,y) ∈ s.map (rot a b) := by
  obtain ⟨u,hu⟩ := hu
  have dv : d ∣ a*(a*y-b*x) := by
    refine ⟨y-b*u, ?_⟩
    linear_combination -y * hd - b * hu
  obtain ⟨v,hv⟩ := (hp.dvd_or_dvd dv).resolve_left ha
  have hx : x = a*u-b*v := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination x * hd + a * hu - b * hv
  have hy : y = b*u+a*v := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination y * hd + b * hu + a * hv
  have hm : u^2+v^2=m := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [hx,hy,hd] at he
    rw [hd]
    linear_combination he
  exact List.mem_map.mpr ⟨(u,v),h u v hm,Prod.ext hx.symm hy.symm⟩

theorem push {d a b m : ℤ} {s : List (ℤ × ℤ)}
    (h : covers m s) (hd : d = a^2+b^2) (hp : Prime d) (ha : ¬ d ∣ a) :
    covers (d*m) (extend a b s) := by
  intro x y he
  have dv : d ∣ (a*x+b*y)*(a*x-b*y) := by
    refine ⟨a^2*m-y^2, ?_⟩
    linear_combination a^2 * he + y^2 * hd
  apply List.mem_append.mpr
  rcases hp.dvd_or_dvd dv with h1|h2
  · exact Or.inl (rotate h hd hp ha he h1)
  · have hd' : d = a^2+(-b)^2 := by rw [neg_sq, hd]
    exact Or.inr (rotate h hd' hp ha he (by simpa [sub_eq_add_neg] using h2))

def init : List (ℤ × ℤ) := [(1,1),(1,-1),(-1,1),(-1,-1)]

theorem start : covers 2 init := by
  intro x y h
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! e
      nlinarith [sq_nonneg y]
    · by_contra! e
      nlinarith [sq_nonneg y]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor
    · by_contra! e
      nlinarith [sq_nonneg x]
    · by_contra! e
      nlinarith [sq_nonneg x]
  obtain ⟨hxl,hxu⟩ := hx
  obtain ⟨hyl,hyu⟩ := hy
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at h

end SplitNorm

namespace SplitNorm
open OMA.S_oeis_a215174 Finset

def rowOK (d p q : ℕ) (z : ℤ × ℤ) : Bool :=
  let x := z.1
  let y := z.2
  decide (0 ≤ x → x ≤ y →
    (x.toNat ≤ d ∨ x.toNat.Coprime (Nat.factorial d)) →
    (y.toNat ≤ d ∨ y.toNat.Coprime (Nat.factorial d)) →
    x = p ∧ y = q)

lemma exactPair {m d p q : ℕ} {s : List (ℤ × ℤ)}
    (h : covers m s) (hc : s.all (rowOK d p q) = true)
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (he : p^2+q^2=m) :
    IsA214723 m := by
  have hit (x : ℕ) (hx : x.Prime) : x ≤ d ∨ x.Coprime (Nat.factorial d) := by
    by_cases hl : x ≤ d
    · exact Or.inl hl
    exact Or.inr (hx.coprime_iff_not_dvd.mpr fun hd => hl (hx.dvd_factorial.mp hd))
  apply Finset.card_eq_one.mpr
  refine ⟨(p,q),?_⟩
  ext ⟨x,y⟩
  simp only [mem_filter,mem_product,mem_range,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hxy,hx,hy,heq⟩
    have hr := List.all_eq_true.mp hc (x,y) (h x y (by exact_mod_cast heq))
    simp only [rowOK, decide_eq_true_eq, Int.toNat_natCast, Int.natCast_nonneg,
      Int.ofNat_le, Int.ofNat_inj, true_implies] at hr
    exact hr hxy (hit x hx) (hit y hy)
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩,hle,hp,hq,he⟩

lemma cert (x d : ℕ)
    (h : 1 < x ∧ x < (d+1)^2 ∧ x.Coprime (Nat.factorial d)) : x.Prime := by
  obtain ⟨hx,hu,hg⟩ := h
  by_contra hp
  have hf := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  have hm : x.minFac ≤ d := by
    by_contra hbig
    exact hu.not_ge ((Nat.pow_le_pow_left (by omega : d+1 ≤ x.minFac) 2).trans hs)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hf.pos hm)
  rw [show Nat.gcd x (Nat.factorial d) = 1 from hg] at hd
  exact hf.ne_one (Nat.eq_one_of_dvd_one hd)

def pairs9 : List (ℤ × ℤ) := (extend 11 6 (extend 10 1 (extend 8 3 (extend 6 1 (extend 5 2 (extend 4 1 (extend 3 2 (extend 2 1 init))))))))

theorem complete9 : covers 2744959126130 pairs9 := by
  have r1 := push (d := 5) (a := 2) (b := 1) start (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r2 := push (d := 13) (a := 3) (b := 2) r1 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r3 := push (d := 17) (a := 4) (b := 1) r2 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r4 := push (d := 29) (a := 5) (b := 2) r3 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r5 := push (d := 37) (a := 6) (b := 1) r4 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r6 := push (d := 73) (a := 8) (b := 3) r5 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r7 := push (d := 101) (a := 10) (b := 1) r6 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r8 := push (d := 157) (a := 11) (b := 6) r7 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  exact r8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 36000000 in
theorem check9 : pairs9.all (rowOK 1000 876893 1405709) = true := by decide +kernel

theorem unique9 : IsA214723 2744959126130 :=
  exactPair complete9 check9
    (cert 876893 936 (by decide +kernel)) (cert 1405709 1185 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)


def pairs10 : List (ℤ × ℤ) := (extend 14 1 (extend 11 4 (extend 8 3 (extend 6 5 (extend 5 4 (extend 5 2 (extend 4 1 (extend 3 2 (extend 2 1 init)))))))))

theorem complete10 : covers 315801084250730 pairs10 := by
  have r1 := push (d := 5) (a := 2) (b := 1) start (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r2 := push (d := 13) (a := 3) (b := 2) r1 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r3 := push (d := 17) (a := 4) (b := 1) r2 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r4 := push (d := 29) (a := 5) (b := 2) r3 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r5 := push (d := 41) (a := 5) (b := 4) r4 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r6 := push (d := 61) (a := 6) (b := 5) r5 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r7 := push (d := 73) (a := 8) (b := 3) r6 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r8 := push (d := 137) (a := 11) (b := 4) r7 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r9 := push (d := 197) (a := 14) (b := 1) r8 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  exact r9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 36000000 in
theorem check10 : pairs10.all (rowOK 4096 4346029 17231167) = true := by decide +kernel

theorem unique10 : IsA214723 315801084250730 :=
  exactPair complete10 check10
    (cert 4346029 2084 (by decide +kernel)) (cert 17231167 4151 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)


def pairs11 : List (ℤ × ℤ) := (extend 11 6 (extend 11 4 (extend 8 3 (extend 6 5 (extend 5 4 (extend 6 1 (extend 5 2 (extend 4 1 (extend 3 2 (extend 2 1 init))))))))))

theorem complete11 : covers 9312124357423810 pairs11 := by
  have r1 := push (d := 5) (a := 2) (b := 1) start (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r2 := push (d := 13) (a := 3) (b := 2) r1 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r3 := push (d := 17) (a := 4) (b := 1) r2 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r4 := push (d := 29) (a := 5) (b := 2) r3 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r5 := push (d := 37) (a := 6) (b := 1) r4 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r6 := push (d := 41) (a := 5) (b := 4) r5 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r7 := push (d := 61) (a := 6) (b := 5) r6 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r8 := push (d := 73) (a := 8) (b := 3) r7 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r9 := push (d := 137) (a := 11) (b := 4) r8 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  have r10 := push (d := 157) (a := 11) (b := 6) r9 (by decide +kernel)
    (Int.prime_ofNat_iff.mpr (by decide +kernel)) (by decide +kernel)
  exact r10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 36000000 in
theorem check11 : pairs11.all (rowOK 60 3 96499349) = true := by decide +kernel

theorem unique11 : IsA214723 9312124357423810 :=
  exactPair complete11 check11
    (cert 3 1 (by decide +kernel)) (cert 96499349 9823 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)


end SplitNorm

theorem OMA.solution : OMA.R_oeis_a215174_R2_H4_R1_H2_R1_H2_R1.H1 :=
  ⟨SplitNorm.unique9, SplitNorm.unique10, SplitNorm.unique11⟩
