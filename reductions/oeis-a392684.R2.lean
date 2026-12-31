import OMAStatements.S_oeis_a392684
import Mathlib

/-!
A392684, finite tables and a factorial construction.
Credit: @huynd2210. Original statement by @JeremyDevs, conjecture by Zhi-Wei Sun.
The small cases k = 3 through 6 and the cofactor test below are from
@holoiii, reductions/oeis-a392684.R1.lean. That file's arithmetic-progression
and lower-endpoint arguments are omitted.

The new argument uses the index-dependent factorial i!(k−1−i)!.
For each k the possible multipliers, relevant start residues, and
exceptional lower totals are all bounded explicitly. The short-divisor
condition is motivated by Hughes, Integers 26 (2026) A140, Theorem 1.
No asymptotic theorem or external computation is assumed in the proof.
-/



namespace OMA.A392684

private theorem next_coprime (n : ℕ) : n.Coprime (n+1) := by simp

private theorem coprime_four {n : ℕ} (hn : n%2=1) : n.Coprime 4 := by
  have ho : Odd n := ⟨n/2, by omega⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right, ho.coprime_two_right⟩

/-- Consecutive endpoints can share only 2. Doubling the endpoint divisible by 4
recovers the power of 2 lost in the least common multiple. -/
private theorem product_dvd {t L : ℕ} (ha : t∣L) (hb : t+1∣L) (hc : t+2∣L)
    (h₀ : t%4=0 → 2*t∣L) (h₂ : t%4=2 → 2*(t+2)∣L) : t*(t+1)*(t+2)∣L := by
  have hend : t*(t+2)∣L := by
    by_cases hodd : t%2=1
    · have ho : Odd t := ⟨t/2, by omega⟩
      have hcop : t.Coprime (t+2) := Nat.coprime_self_add_right.mpr ho.coprime_two_right
      exact hcop.mul_dvd_of_dvd_of_dvd ha hc
    let u := t/2
    have ht : t=2*u := by dsimp [u]; omega
    have hv : t+2=2*(u+1) := by omega
    by_cases h4 : t%4=0
    · have hd : 4*u∣L := by simpa only [ht, ←mul_assoc, Nat.reduceMul] using h₀ h4
      have h1 : u+1∣L := (dvd_mul_left (u+1) 2).trans (hv ▸ hc)
      have cp : (4*u).Coprime (u+1) := Nat.coprime_mul_iff_left.mpr
        ⟨(coprime_four (n:=u+1) (by omega)).symm, next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd hd h1
      convert h using 1
      rw [ht]
      ring
    · have hd : 4*(u+1)∣L := by simpa only [hv, ←mul_assoc, Nat.reduceMul] using h₂ (by omega)
      have h1 : u∣L := (dvd_mul_left u 2).trans (ht ▸ ha)
      have cp : u.Coprime (4*(u+1)) := Nat.coprime_mul_iff_right.mpr
        ⟨coprime_four (by omega), next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd h1 hd
      convert h using 1
      rw [ht]
      ring
  have cp : (t*(t+2)).Coprime (t+1) :=
    Nat.coprime_mul_iff_left.mpr ⟨next_coprime t, (next_coprime (t+1)).symm⟩
  simpa only [mul_right_comm] using cp.mul_dvd_of_dvd_of_dvd hend hb

/-- The affine family with multipliers `a`, `b`, `c` and parameter `t`. -/
theorem triple_family {a b c t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hA : a ∣ (t+1)*(t+2)) (hB : b ∣ t*(t+2)) (hC : c ∣ t*(t+1))
    (he : t%4=0 → 2∣a) (he' : t%4=2 → 2∣c) :
    (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let x : Fin 3 → ℕ := ![a*t, b*(t+1), c*(t+2)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i
    · exact Nat.mul_pos ha ht
    · exact Nat.mul_pos hb (by omega)
    · exact Nat.mul_pos hc (by omega)
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 3)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 3)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 3)) (f:=x)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
  · exact product_dvd ((dvd_mul_left t a).trans h0) ((dvd_mul_left (t+1) b).trans h1)
      ((dvd_mul_left (t+2) c).trans h2) (fun h => (Nat.mul_dvd_mul_right (he h) t).trans h0)
      (fun h => (Nat.mul_dvd_mul_right (he' h) (t+2)).trans h2)

end OMA.A392684

namespace OMA.A392684

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
/-- Every integer `n ≥ 6` splits into three positive integers whose least common multiple
is a product of three consecutive positive integers. -/
theorem representation_three {n : ℕ} (hn : 6 ≤ n) : (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let Multipliers : Type := ℕ × ℕ × ℕ

  -- A nine-bit word selects the three multipliers for a residue class.
  let packets : List ℕ := [
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a,
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a]
  let family (i : Fin 480) : Multipliers :=
    let f := (packets[i.val/24]?.getD 0) >>> (9*(i.val%24))
    (f%8, (f/8)%8, (f/64)%8)
  let slope (f : Multipliers) := f.1 + f.2.1 + f.2.2
  let period (f : Multipliers) := 480 / slope f
  let start (f : Multipliers) (n : ℕ) := (n - f.2.1 - 2*f.2.2) / slope f

  let Fits (f : Multipliers) (n : ℕ) : Prop :=
    let (a,b,c) := f
    let t := start f n
    let p := period f
    0<a ∧ 0<b ∧ 0<c ∧ 0<t ∧ p*(a+b+c)=480 ∧ a∣p ∧ b∣p ∧ c∣p ∧ 4∣p ∧
      a*t+b*(t+1)+c*(t+2)=n ∧ a∣(t+1)*(t+2) ∧ b∣t*(t+2) ∧ c∣t*(t+1) ∧
      (t%4=0 → 2∣a) ∧ (t%4=2 → 2∣c)

  let inst (f : Multipliers) (n : ℕ) : Decidable (Fits f n) := by
    obtain ⟨a,b,c⟩ := f
    unfold Fits
    infer_instance
  have residue_check : ∀ i : Fin 480, Fits (family i) (15+i.val) := by decide

  have family_progression {f : Multipliers} {n : ℕ} (hf : Fits f n) (k : ℕ) :
      (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (n + 480*k) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
    obtain ⟨a,b,c⟩ := f
    let t := start (a,b,c) n
    let p := period (a,b,c)
    obtain ⟨ha,hb,hc,ht,hp,hpa,hpb,hpc,hp₄,hs,hA,hB,hC,he,he'⟩ := hf
    change p*(a+b+c) = 480 at hp
    change a*t+b*(t+1)+c*(t+2) = n at hs
    let z := t + p*k
    have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    have ma := hmod.of_dvd hpa
    have mb := hmod.of_dvd hpb
    have mc := hmod.of_dvd hpc
    have m4 : z%4 = t%4 := hmod.of_dvd hp₄
    have da : a∣(z+1)*(z+2) := Nat.modEq_zero_iff_dvd.mp (((ma.add_right 1).mul (ma.add_right 2)).trans hA.modEq_zero_nat)
    have db : b∣z*(z+2) := Nat.modEq_zero_iff_dvd.mp ((mb.mul (mb.add_right 2)).trans hB.modEq_zero_nat)
    have dc : c∣z*(z+1) := Nat.modEq_zero_iff_dvd.mp ((mc.mul (mc.add_right 1)).trans hC.modEq_zero_nat)
    have h := triple_family ha hb hc (t:=z) (by dsimp [z]; omega) da db dc
      (fun h => he (m4 ▸ h)) (fun h => he' (m4 ▸ h))
    convert h using 1
    rw [←hs, ←hp]
    dsimp [z]
    ring

  by_cases hsmall : n < 15
  · interval_cases n
    · exact ⟨![1,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,1,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,2,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,8], by decide, by decide, 2, by decide, by decide⟩
    · exact ⟨![1,6,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,6,6], by decide, by decide, 1, by decide, by decide⟩
  · let i : Fin 480 := ⟨(n-15)%480, Nat.mod_lt _ (by decide)⟩
    have h := residue_check i
    have eq : n = (15+i.val)+480*((n-15)/480) := by dsimp [i]; omega
    rw [eq]
    exact family_progression (f:=family i) h _

end OMA.A392684

namespace OMA.A392684

private theorem val_bound {p x a L : ℕ} (hx : 0<x) (ha : 0<a) (hL : 0<L) (hz : a*x∣L) :
    x.factorization p ≤ L.factorization p ∧
    (p.Prime → p∣a → x.factorization p+1 ≤ L.factorization p) := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_pos ha hx).ne' hL.ne').mpr hz p
  simp only [Nat.factorization_mul ha.ne' hx.ne', Finsupp.add_apply] at h
  refine ⟨by omega, fun hprime hd => ?_⟩
  have := hprime.factorization_pos_of_dvd ha.ne' hd
  omega

private theorem val_small {p x : ℕ} (hp : p.Prime) (hx : 0<x) :
    (¬p∣x → x.factorization p=0) ∧ (¬p^2∣x → x.factorization p≤1) := by
  refine ⟨Nat.factorization_eq_zero_of_not_dvd, fun h => ?_⟩
  rw [hp.pow_dvd_iff_le_factorization hx.ne'] at h
  omega

private theorem no_overlap {p x h : ℕ} (hp : h<p) (hh : 0<h)
    (hx : x.factorization p≠0) : (x+h).factorization p=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hdiv := (Nat.dvd_add_iff_right (Nat.dvd_of_factorization_pos hx)).mpr hd
  exact (Nat.not_le.mpr hp) (Nat.le_of_dvd hh hdiv)

private theorem four_product_dvd {a b c d t L : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t) (hL : 0<L)
    (h0 : a*t∣L) (h1 : b*(t+1)∣L) (h2 : c*(t+2)∣L) (h3 : d*(t+3)∣L)
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    t*(t+1)*(t+2)*(t+3)∣L := by
  apply (Nat.factorization_le_iff_dvd (by positivity) hL.ne').mp
  intro p
  by_cases prime : p.Prime
  · rw [Nat.factorization_mul (a:=t*(t+1)*(t+2)) (by positivity) (by positivity),
      Nat.factorization_mul (a:=t*(t+1)) (by positivity) (by positivity),
      Nat.factorization_mul ht.ne' (by positivity)]
    simp only [Finsupp.add_apply]
    have ⟨A,A'⟩ := val_bound (p:=p) ht ha hL h0
    have ⟨B,B'⟩ := val_bound (p:=p) (by omega) hb hL h1
    have ⟨C,C'⟩ := val_bound (p:=p) (by omega) hc hL h2
    have ⟨D,D'⟩ := val_bound (p:=p) (by omega) hd hL h3
    have A₂ := val_small prime ht
    have B₂ := val_small prime (show 0<t+1 by omega)
    have C₂ := val_small prime (show 0<t+2 by omega)
    have D₂ := val_small prime (show 0<t+3 by omega)
    by_cases p2 : p=2
    · subst p
      rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h
      · have htop := A' prime (e0 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := C₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := D' prime (e3 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := B₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
      · have htop := C' prime (e2 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := A₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := B' prime (e1 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := D₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
    by_cases p3 : p=3
    · subst p
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
      · have hz1 := B₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        rcases (show t%9=0 ∨ t%9=3 ∨ t%9=6 by omega) with h9|h9|h9
        · have htop := A' prime (v0 h9)
          have hone := D₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
        · rcases v1 h9 with h3|h3
          · have htop := A' prime h3
            have hone := D₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
          · have htop := D' prime h3
            have hone := A₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
        · have htop := D' prime (v2 h9)
          have hone := A₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
      · have hz0 := A₂.1 (by omega)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - C hz0 hz1 hz3
        omega
      · have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - B hz0 hz2 hz3
        omega
    have hp : 3<p := by have := prime.two_le; omega
    have h01 := no_overlap (x:=t) (show 1<p by omega) (by decide)
    have h02 := no_overlap (x:=t) (show 2<p by omega) (by decide)
    have h03 := no_overlap (x:=t) (show 3<p by omega) (by decide)
    have h12 := no_overlap (x:=t+1) (show 1<p by omega) (by decide)
    have h13 := no_overlap (x:=t+1) (show 2<p by omega) (by decide)
    have h23 := no_overlap (x:=t+2) (show 1<p by omega) (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h12 h13 h23
    clear * - A B C D h01 h02 h03 h12 h13 h23
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- Four successive block factors share only the primes 2 and 3. The supplied
multipliers restore those shared powers in the least common multiple. -/
theorem four_family {a b c d t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hA : a∣(t+1)*(t+2)*(t+3)) (hB : b∣t*(t+2)*(t+3))
    (hC : c∣t*(t+1)*(t+3)) (hD : d∣t*(t+1)*(t+2))
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)+d*(t+3)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let x : Fin 4 → ℕ := ![a*t,b*(t+1),c*(t+2),d*(t+3)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i <;> simp [x,ha,hb,hc,hd,ht]
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 4)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 4)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 4)) (f:=x)
  have h3 : d*(t+3)∣L := Finset.dvd_lcm (Finset.mem_univ (3:Fin 4)) (f:=x)
  have hL : 0<L := by
    by_contra! hz
    have h := (Finset.lcm_eq_zero_iff.mp (by simpa [L] using Nat.eq_zero_of_le_zero hz : Finset.univ.lcm x = 0))
    obtain ⟨i, _, hi⟩ := h
    fin_cases i <;> simp [x,ha.ne',hb.ne',hc.ne',hd.ne',ht.ne'] at hi
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+3) hD
  · exact four_product_dvd ha hb hc hd ht hL h0 h1 h2 h3 e0 e1 e2 e3 v0 v1 v2

end OMA.A392684

namespace OMA.A392684

/-- A finite simultaneous check of the four multiplier conditions on a block
of 24 consecutive sums also certifies all translates by 2160. Each 20-bit
word stores four coefficients of five bits each. -/
private theorem four_batch (N w : ℕ) (checked : ∀ i : Fin 24,
      let f := w >>> (20*i.val)
      let a := f%32
      let b := (f/32)%32
      let c := (f/1024)%32
      let d := (f/32768)%32
      let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
      let p := 2160/(a+b+c+d)
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d)) (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (N+i.val+2160*q) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let f := w >>> (20*i.val)
  let a := f%32
  let b := (f/32)%32
  let c := (f/1024)%32
  let d := (f/32768)%32
  let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
  let p := 2160/(a+b+c+d)
  have key : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d) := checked i
  obtain ⟨ha,hb,hc,hd,ht,hP,hpa,hpb,hpc,hpd,hp₄,hp₉,hs,hA,hB,hC,hD,e0,e1,e2,e3,v0,v1,v2⟩ := key
  let z := t+p*q
  have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have ma := hmod.of_dvd hpa
  have mb := hmod.of_dvd hpb
  have mc := hmod.of_dvd hpc
  have md := hmod.of_dvd hpd
  have m4 : z%4=t%4 := hmod.of_dvd hp₄
  have m9 : z%9=t%9 := hmod.of_dvd hp₉
  have da := Nat.modEq_zero_iff_dvd.mp ((((ma.add_right 1).mul (ma.add_right 2)).mul (ma.add_right 3)).trans hA.modEq_zero_nat)
  have db := Nat.modEq_zero_iff_dvd.mp (((mb.mul (mb.add_right 2)).mul (mb.add_right 3)).trans hB.modEq_zero_nat)
  have dc := Nat.modEq_zero_iff_dvd.mp (((mc.mul (mc.add_right 1)).mul (mc.add_right 3)).trans hC.modEq_zero_nat)
  have dd := Nat.modEq_zero_iff_dvd.mp (((md.mul (md.add_right 1)).mul (md.add_right 2)).trans hD.modEq_zero_nat)
  have hz := four_family ha hb hc hd (t:=z) (by dsimp [z]; omega) da db dc dd
    (fun h => e0 (m4 ▸ h)) (fun h => e1 (m4 ▸ h)) (fun h => e2 (m4 ▸ h)) (fun h => e3 (m4 ▸ h))
    (fun h => v0 (m9 ▸ h)) (fun h => v1 (m9 ▸ h)) (fun h => v2 (m9 ▸ h))
  convert hz using 1
  rw [←hs,←hP]
  dsimp only [z]
  ring

private theorem batch0 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 14 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821104830884108822104260882110821104411042210421 (by decide) i q

private theorem batch1 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (38+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 38 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch2 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (62+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 62 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch3 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (86+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 86 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch4 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (110+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 110 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch5 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (134+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 134 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch6 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (158+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 158 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch7 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (182+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 182 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch8 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (206+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 206 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch9 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (230+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 230 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch10 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (254+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 254 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch11 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (278+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 278 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch12 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (302+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 302 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch13 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (326+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 326 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch14 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (350+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 350 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch15 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (374+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 374 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch16 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (398+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 398 0x304223084210426304431042208822084421088230826104410884124846084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch17 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (422+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 422 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch18 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (446+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 446 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch19 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (470+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 470 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch20 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (494+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 494 0x304463084218843304433082111842304223108622022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch21 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (518+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 518 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch22 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (542+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 542 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch23 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (566+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 566 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105041102810426108c20844618826 (by decide) i q

private theorem batch24 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (590+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 590 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch25 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (614+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 614 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch26 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (638+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 638 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch27 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (662+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 662 0x188433084230826304431042208822084420882118886108c218843104c3310431084610821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch28 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (686+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 686 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch29 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (710+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 710 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch30 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (734+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 734 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch31 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (758+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 758 0x304221084610426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch32 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (782+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 782 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch33 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (806+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 806 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch34 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (830+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 830 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch35 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (854+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 854 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch36 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (878+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 878 0x304223084210426304431042208822084421088230826108c2084c2104c3104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch37 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (902+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 902 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch38 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (926+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 926 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch39 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (950+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 950 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch40 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (974+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 974 0x304461084618843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch41 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (998+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 998 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch42 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1022+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1022 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch43 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1046+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1046 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch44 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1070+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1070 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch45 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1094+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1094 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch46 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1118+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1118 0x3042230842104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch47 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1142+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1142 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch48 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1166+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1166 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch49 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1190+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1190 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch50 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1214+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1214 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch51 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1238+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1238 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch52 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1262+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1262 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch53 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1286+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1286 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch54 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1310+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1310 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch55 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1334+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1334 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch56 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1358+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1358 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch57 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1382+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1382 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch58 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1406+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1406 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch59 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1430+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1430 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch60 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1454+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1454 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch61 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1478+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1478 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch62 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1502+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1502 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch63 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1526+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1526 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch64 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1550+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1550 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch65 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1574+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1574 0x304463084218843304433082111842304222084422022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch66 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1598+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1598 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch67 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1622+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1622 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch68 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1646+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1646 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105043108610426108c20844618826 (by decide) i q

private theorem batch69 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1670+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1670 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch70 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1694+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1694 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch71 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1718+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1718 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch72 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1742+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1742 0x188433084230826304431042208822084420882118886108c218843104c331043108461082130a440884108822304461104210821104411042218826 (by decide) i q

private theorem batch73 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1766+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1766 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch74 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1790+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1790 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch75 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1814+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1814 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch76 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1838+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1838 0x3042210846104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch77 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1862+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1862 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch78 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1886+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1886 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch79 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1910+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1910 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch80 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1934+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1934 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch81 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1958+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1958 0x304223084210426304431042208822084421088230826108c2084c231086104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch82 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1982+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1982 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch83 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2006+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2006 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch84 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2030+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2030 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch85 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2054+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2054 0x304461084618843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch86 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2078+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2078 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch87 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2102+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2102 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch88 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2126+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2126 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch89 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2150+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2150 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

/-- Every integer `n ≥ 14` is the sum of four positive integers whose least
common multiple is a product of four consecutive positive integers. -/
theorem representation_four {n : ℕ} (hn : 14≤n) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let r := (n-14)%2160
  let q := (n-14)/2160
  let box : Fin 90 := ⟨r/24,by dsimp [r]; omega⟩
  let j : Fin 24 := ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have pack (box : Fin 90) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+24*box.val+j.val+2160*q) ∧
      ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
    fin_cases box
    · exact batch0 j q
    · exact batch1 j q
    · exact batch2 j q
    · exact batch3 j q
    · exact batch4 j q
    · exact batch5 j q
    · exact batch6 j q
    · exact batch7 j q
    · exact batch8 j q
    · exact batch9 j q
    · exact batch10 j q
    · exact batch11 j q
    · exact batch12 j q
    · exact batch13 j q
    · exact batch14 j q
    · exact batch15 j q
    · exact batch16 j q
    · exact batch17 j q
    · exact batch18 j q
    · exact batch19 j q
    · exact batch20 j q
    · exact batch21 j q
    · exact batch22 j q
    · exact batch23 j q
    · exact batch24 j q
    · exact batch25 j q
    · exact batch26 j q
    · exact batch27 j q
    · exact batch28 j q
    · exact batch29 j q
    · exact batch30 j q
    · exact batch31 j q
    · exact batch32 j q
    · exact batch33 j q
    · exact batch34 j q
    · exact batch35 j q
    · exact batch36 j q
    · exact batch37 j q
    · exact batch38 j q
    · exact batch39 j q
    · exact batch40 j q
    · exact batch41 j q
    · exact batch42 j q
    · exact batch43 j q
    · exact batch44 j q
    · exact batch45 j q
    · exact batch46 j q
    · exact batch47 j q
    · exact batch48 j q
    · exact batch49 j q
    · exact batch50 j q
    · exact batch51 j q
    · exact batch52 j q
    · exact batch53 j q
    · exact batch54 j q
    · exact batch55 j q
    · exact batch56 j q
    · exact batch57 j q
    · exact batch58 j q
    · exact batch59 j q
    · exact batch60 j q
    · exact batch61 j q
    · exact batch62 j q
    · exact batch63 j q
    · exact batch64 j q
    · exact batch65 j q
    · exact batch66 j q
    · exact batch67 j q
    · exact batch68 j q
    · exact batch69 j q
    · exact batch70 j q
    · exact batch71 j q
    · exact batch72 j q
    · exact batch73 j q
    · exact batch74 j q
    · exact batch75 j q
    · exact batch76 j q
    · exact batch77 j q
    · exact batch78 j q
    · exact batch79 j q
    · exact batch80 j q
    · exact batch81 j q
    · exact batch82 j q
    · exact batch83 j q
    · exact batch84 j q
    · exact batch85 j q
    · exact batch86 j q
    · exact batch87 j q
    · exact batch88 j q
    · exact batch89 j q
  have eq : n = 14+24*box.val+j.val+2160*q := by dsimp [box,j,q,r]; omega
  exact eq ▸ pack box

end OMA.A392684
namespace OMA.A392684

/-- A common missing prime must divide two numbers in the consecutive block,
so it suffices to check the cofactors for primes below the block length. -/
theorem consecutive_cofactors {k t : ℕ} (hk : 0<k) (ht : 0<t) (a : Fin k → ℕ)
    (ha : ∀ i, 0<a i)
    (hd : ∀ i, a i ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val))
    (hp : ∀ p : ℕ, p.Prime → p<k → ∃ i, ¬p*a i ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val)) :
    (∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (∑ i, a i*(t+i.val)) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  classical
  let z (i : Fin k) := t+i.val
  let C (i : Fin k) := ∏ j ∈ Finset.univ.erase i,z j
  let P := ∏ j,z j
  let x (i : Fin k) := a i*z i
  let L := Finset.univ.lcm x
  have prod_eq (i : Fin k) : z i*C i=P := Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)
  have divisor (i : Fin k) : x i∣P := by
    rw [←prod_eq i]
    simpa only [x,Nat.mul_comm (a i) (z i)] using Nat.mul_dvd_mul_left (z i) (hd i)
  have hl : L∣P := Finset.lcm_dvd fun i _ => divisor i
  obtain ⟨u,hu⟩ := hl
  have unit : u=1 := by
    by_contra bad
    obtain ⟨p,pp,pu⟩ := Nat.exists_prime_and_dvd bad
    have common (i : Fin k) : p*a i∣C i := by
      have h : (x i)*p ∣ P := hu ▸ Nat.mul_dvd_mul (Finset.dvd_lcm (f:=x) (Finset.mem_univ i)) pu
      apply Nat.dvd_of_mul_dvd_mul_left (by dsimp [z]; omega : 0<z i)
      rw [prod_eq i]
      simpa only [x,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have locate (s : Finset (Fin k)) (h : p∣∏ i∈s,z i) : ∃ i∈s,p∣z i := by
      induction s using Finset.induction_on with
      | empty => simp [pp.not_dvd_one] at h
      | insert i s hi ih =>
        rw [Finset.prod_insert hi] at h
        rcases pp.dvd_mul.mp h with yes|no
        · exact ⟨i,Finset.mem_insert_self ..,yes⟩
        · obtain ⟨j,hj,dj⟩ := ih no
          exact ⟨j,Finset.mem_insert_of_mem hj,dj⟩
    have pick (i : Fin k) : ∃ j : Fin k, j≠i ∧ p∣z j := by
      obtain ⟨j,hj,hp'⟩ := locate _ ((dvd_mul_right p (a i)).trans (common i))
      exact ⟨j,(Finset.mem_erase.mp hj).1,hp'⟩
    obtain ⟨i,_,hi⟩ := pick ⟨0,hk⟩
    obtain ⟨j,hne,hj⟩ := pick i
    have bound (i j : Fin k) (lt : i.val<j.val) (di : p∣z i) (dj : p∣z j) : p<k := by
      have hh := Nat.dvd_sub dj di
      change p∣(t+j.val)-(t+i.val) at hh
      have := Nat.le_of_dvd (by omega) hh
      omega
    have small : p<k := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact bound j i h hj hi
      · exact bound i j h hi hj
    obtain ⟨i,contra⟩ := hp p pp small
    exact contra (common i)
  refine ⟨x,fun i => Nat.mul_pos (ha i) (by dsimp [z]; omega),rfl,t,ht,?_⟩
  calc
    L = P := by simpa [unit] using hu.symm
    _ = ∏ j ∈ Finset.range k, (t+j) := Fin.prod_univ_eq_prod_range (fun j => t+j) k


/-- Each tested cofactor divisibility is preserved along every translation of
the consecutive block by the indicated period. -/
theorem cofactor_progression {k t d : ℕ} (hk : 0<k) (ht : 0<t) (a : Fin k → ℕ)
    (ha : ∀ i, 0<a i ∧ a i∣d ∧ a i∣∏ j∈Finset.univ.erase i,(t+j.val))
    (hp : ∀ p : ℕ, p.Prime → p<k → ∃ i, p*a i∣d ∧ ¬p*a i∣∏ j∈Finset.univ.erase i,(t+j.val))
    (q : ℕ) :
    (∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = ((∑ i, a i*(t+i.val))+(d*(∑ i,a i))*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let z := t+d*q
  have hz : z ≡ t [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have congr (m : ℕ) (hm : m∣d) (s : Finset (Fin k)) :
      (∏ j∈s,(z+j.val)) ≡ ∏ j∈s,(t+j.val) [MOD m] := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using ((hz.of_dvd hm).add_right i.val).mul ih
  have result := consecutive_cofactors (t:=z) hk (by dsimp [z]; omega) a (fun i => (ha i).1)
    (fun i => Nat.modEq_zero_iff_dvd.mp ((congr _ (ha i).2.1 _).trans (ha i).2.2.modEq_zero_nat))
    (fun p pp pk => by
      obtain ⟨i,hd,hc⟩ := hp p pp pk
      exact ⟨i,fun hb => hc (Nat.modEq_zero_iff_dvd.mp ((congr _ hd _).symm.trans hb.modEq_zero_nat))⟩)
  have sum_eq : (∑ i,a i*(t+i.val))+(d*(∑ i,a i))*q=∑ i,a i*(z+i.val) := by
    rw [Nat.mul_comm d,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  simpa only [sum_eq] using result

/-- Twenty bits encode the five positive multipliers selected at each sum. -/
theorem five_batch (N w : ℕ) (h : ∀ i : Fin 24,
      let f := w >>> (20*i.val)
      let a := fun j : Fin 5 => (f >>> (4*j.val))%16
      let A := ∑ j,a j
      let b := ∑ j,a j*j.val
      let t := (N+i.val-b)/A
      let d := 1728/A
      let C := fun j : Fin 5 => ∏ h∈Finset.univ.erase j,(t+h.val)
      0<t ∧ d*A=1728 ∧ (∑ j,a j*(t+j.val))=N+i.val ∧
      (∀ j, 0<a j ∧ 6*a j∣d ∧ a j∣C j) ∧ (∃ j, ¬2*a j∣C j) ∧ (∃ j, ¬3*a j∣C j)) (i : Fin 24) (q : ℕ) :
    (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (N+i.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
  let f := w >>> (20*i.val)
  let a := fun j : Fin 5 => (f >>> (4*j.val))%16
  let A := ∑ j,a j
  let b := ∑ j,a j*j.val
  let t := (N+i.val-b)/A
  let d := 1728/A
  let C := fun j : Fin 5 => ∏ h∈Finset.univ.erase j,(t+h.val)
  have hh : 0<t ∧ d*A=1728 ∧ (∑ j,a j*(t+j.val))=N+i.val ∧
      (∀ j, 0<a j ∧ 6*a j∣d ∧ a j∣C j) ∧ (∃ j, ¬2*a j∣C j) ∧ (∃ j, ¬3*a j∣C j) := h i
  obtain ⟨ht,hA,hs,hm,h2,h3⟩ := hh
  have ans := cofactor_progression (k:=5) (t:=t) (d:=d) (by decide) ht a
    (fun j => ⟨(hm j).1, (dvd_mul_left (a j) 6).trans (hm j).2.1, (hm j).2.2⟩)
    (fun p pp pk => by
      have hpr : p=2 ∨ p=3 :=
        (show ∀ x : Fin 5, x.val.Prime → x.val=2 ∨ x.val=3 by decide) ⟨p,pk⟩ pp
      rcases hpr with rfl|rfl
      · obtain ⟨j,hn⟩ := h2
        exact ⟨j,(Nat.mul_dvd_mul_right (by decide : 2∣6) (a j)).trans (hm j).2.1,hn⟩
      · obtain ⟨j,hn⟩ := h3
        exact ⟨j,(Nat.mul_dvd_mul_right (by decide : 3∣6) (a j)).trans (hm j).2.1,hn⟩) q
  change (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = ((∑ j,a j*(t+j.val))+d*A*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) at ans
  simpa only [hs,hA] using ans

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv0 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (30+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261612243116261622111616212432322634241126121131213242116131161222243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv1 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (54+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312332223134223612c13161124231641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv2 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (78+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x1142466426234211212611226464641342266121361116246612111164c1c24333242132412c21631211332223222212616122122162611222216162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv3 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (102+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv4 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (126+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342311433222216c12322122c21631222232223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv5 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (150+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x122346642631121221211312112221211221212211222624661112312166333213242133222661213312332223311613612c13161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv6 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (174+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121663142246464222216212122122114211222226121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv7 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (198+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161333211626123421161623312332263134223612c13161664623342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv8 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (222+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221362232212226161122221626122413161622142312423c342311433c14616c12316131c21632243182422321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv9 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (246+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312112221211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv10 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (270+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121c24332646616131c21631611332223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv11 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (294+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24333242133222161623312332223222213612c22122664621222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv12 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (318+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362231116326161224311626162211161621243232263c342326121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv13 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (342+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166222212646622122661211222232223143133612c21423124231641c62161 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv14 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (366+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x114246642623421121261122611411134226612121423124231211111433c24333242116131c21632243132223321332616112432162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv15 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (390+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211246464222211212222122362231222226121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv16 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (414+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131161221611322428114841216613242664621314366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv17 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (438+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222213226322122221211222246464211221212211222624661112312166341312646624231661214841182422311612216113161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv18 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (462+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121662243111411622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv19 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (486+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24331626123421161623312332223134223612c13161124233342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv20 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (510+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362232342126161112261626113422161623611132263c342316126c14613242132412c21633134132223222211216622122664621222266121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv21 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (534+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv22 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (558+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144211433222212646622122c21631222232223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv23 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (582+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221121222112131121221211362466c342326161c24333242133222161623312332223311613612c13161664623342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv24 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (606+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261613142216261222211616222122322631222226121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv25 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (630+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312322428134223612c13161321c61641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv26 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (654+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222211241122122121261222246464224136612121423124231211111433c24332646616131c21632243136223321332616112432162611233316162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv27 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (678+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211212221121311212212113624664322126121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv28 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (702+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131c21631611332223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv29 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (726+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333213242133222661213312332223222213612c22122321c61222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv30 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (750+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111216642611163121662243146464622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv31 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (774+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161222211626122122161621222232223311213612c21423124233342c1c461 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv32 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (798+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x11424362232342126161112261626113422161622142312423c342311433c14613242116131c21632243132223321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv33 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (822+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464222211212222122114211222226121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv34 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (846+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121114242646616131161221611336223114842616166633162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv35 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (870+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221124112212222121122224646412131121221211362466c342326161c2433162614c431161624841132263311612216113161664624241112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv36 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (894+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261612243116261622111616212432322634241126121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv37 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (918+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312332223134223612c13161124231641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv38 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (942+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x1142466426234211212611226464641342266121361116246612111164c1c24333242132412c21631211332223222212616122122162611222216162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv39 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (966+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv40 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (990+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342311433222216c12322122c21631222232223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv41 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1014+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x122346642631121221211312112221211221212211222624661112312166333213242133222661213312332223311613612c13161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv42 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1038+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121663142246464222216212122122114211222226121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv43 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1062+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161333211626123421161623312332263134223612c13161664623342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv44 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1086+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221362232212226161122221626122413161622142312423c342311433c14616c12316131c21632243182422321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv45 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1110+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312112221211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv46 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1134+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121c24332646616131c21631611332223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv47 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1158+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24333242133222161623312332223222213612c22122664621222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv48 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1182+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362231116326161224311626162211161621243232263c342326121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv49 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1206+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166222212646622122661211222232223143133612c21423124231641c62161 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv50 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1230+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x114246642623421121261122611411134226612121423124231211111433c24333242116131c21632243132223321332616112432162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv51 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1254+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211246464222211212222122362231222226121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv52 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1278+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131161221611322428114841216613242664621314366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv53 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1302+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222213226322122221211222246464211221212211222624661112312166341312646624231661214841182422311612216113161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv54 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1326+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121662243111411622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv55 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1350+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24331626123421161623312332223134223612c13161124233342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv56 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1374+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362232342126161112261626113422161623611132263c342316126c14613242132412c21633134132223222211216622122664621222266121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv57 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1398+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv58 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1422+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144211433222212646622122c21631222232223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv59 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1446+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221121222112131121221211362466c342326161c24333242133222161623312332223311613612c13161664623342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv60 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1470+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261613142216261222211616222122322631222226121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv61 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1494+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312322428134223612c13161321c61641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv62 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1518+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222211241122122121261222246464224136612121423124231211111433c24332646616131c21632243136223321332616112432162611233316162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv63 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1542+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211212221121311212212113624664322126121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv64 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1566+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131c21631611332223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv65 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1590+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333213242133222661213312332223222213612c22122321c61222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv66 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1614+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111216642611163121662243146464622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv67 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1638+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161222211626122122161621222232223311213612c21423124233342c1c461 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv68 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1662+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x11424362232342126161112261626113422161622142312423c342311433c14613242116131c21632243132223321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv69 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1686+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464222211212222122114211222226121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv70 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1710+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121114242646616131161221611336223114842616166633162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv71 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1734+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221124112212222121122224646412131121221211362466c342326161c2433162614c431161624841132263311612216113161664624241112162 (by decide +kernel) j q
/-- Every integer at least thirty is a sum of five positive integers with a
least common multiple equal to a product of five consecutive positive integers. -/
theorem representation_five {n : ℕ} (hn : 30≤n) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = n ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
  let r := (n-30)%1728
  let q := (n-30)/1728
  let box : Fin 72 := ⟨r/24,by dsimp [r]; omega⟩
  let j : Fin 24 := ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have go (b : Fin 72) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (30+24*b.val+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
    fin_cases b
    · exact fv0 j q
    · exact fv1 j q
    · exact fv2 j q
    · exact fv3 j q
    · exact fv4 j q
    · exact fv5 j q
    · exact fv6 j q
    · exact fv7 j q
    · exact fv8 j q
    · exact fv9 j q
    · exact fv10 j q
    · exact fv11 j q
    · exact fv12 j q
    · exact fv13 j q
    · exact fv14 j q
    · exact fv15 j q
    · exact fv16 j q
    · exact fv17 j q
    · exact fv18 j q
    · exact fv19 j q
    · exact fv20 j q
    · exact fv21 j q
    · exact fv22 j q
    · exact fv23 j q
    · exact fv24 j q
    · exact fv25 j q
    · exact fv26 j q
    · exact fv27 j q
    · exact fv28 j q
    · exact fv29 j q
    · exact fv30 j q
    · exact fv31 j q
    · exact fv32 j q
    · exact fv33 j q
    · exact fv34 j q
    · exact fv35 j q
    · exact fv36 j q
    · exact fv37 j q
    · exact fv38 j q
    · exact fv39 j q
    · exact fv40 j q
    · exact fv41 j q
    · exact fv42 j q
    · exact fv43 j q
    · exact fv44 j q
    · exact fv45 j q
    · exact fv46 j q
    · exact fv47 j q
    · exact fv48 j q
    · exact fv49 j q
    · exact fv50 j q
    · exact fv51 j q
    · exact fv52 j q
    · exact fv53 j q
    · exact fv54 j q
    · exact fv55 j q
    · exact fv56 j q
    · exact fv57 j q
    · exact fv58 j q
    · exact fv59 j q
    · exact fv60 j q
    · exact fv61 j q
    · exact fv62 j q
    · exact fv63 j q
    · exact fv64 j q
    · exact fv65 j q
    · exact fv66 j q
    · exact fv67 j q
    · exact fv68 j q
    · exact fv69 j q
    · exact fv70 j q
    · exact fv71 j q
  have he : n=30+24*box.val+j.val+1728*q := by dsimp [box,j,q,r]; omega
  exact he ▸ go box
end OMA.A392684

namespace OMA.A392684

/-- Divisibility of the complete product avoids dividing or recomputing
cofactors while checking a finite six-summand witness. -/
theorem six_at {t d N : ℕ} (a : Fin 6 → ℕ) (ht : 0<t)
    (hA : d*(a 0+a 1+a 2+a 3+a 4+a 5)=30240)
    (hs : t*(a 0+a 1+a 2+a 3+a 4+a 5)+(a 1+2*a 2+3*a 3+4*a 4+5*a 5)=N)
    (hm : ∀ i, 0<a i ∧ 30*a i∣d ∧ a i*(t+i.val)∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h2 : ∃ i, ¬2*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h3 : ∃ i, ¬3*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h5 : ∃ i, ¬5*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)) (q : ℕ) :
    ∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=N+30240*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j) := by
  let z := fun i : Fin 6 => t+i.val
  let C := fun i : Fin 6 => ∏ j∈Finset.univ.erase i,z j
  let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  have hp : (∏ j,z j)=P := by simp [z,P,Fin.prod_univ_succ,Nat.mul_assoc]
  have eqc (i : Fin 6) : z i*C i=P := (Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)).trans hp
  have dvd (i : Fin 6) (s : ℕ) : s∣C i ↔ z i*s∣P := by
    rw [←eqc i]
    exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left (by dsimp [z]; omega)⟩
  have okp (p : ℕ) (pp : p.Prime) (hp6 : p<6) :
      ∃ i, p*a i∣d ∧ ¬p*a i∣C i := by
    have primeRange : p=2 ∨ p=3 ∨ p=5 :=
      (show ∀ j : Fin 6, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 by decide) ⟨p,hp6⟩ pp
    have l : ∃ i, ¬p*(a i*z i)∣P := by rcases primeRange with rfl|rfl|rfl <;> assumption
    obtain ⟨i,hn⟩ := l
    refine ⟨i,(Nat.mul_dvd_mul_right ?_ (a i)).trans (hm i).2.1,fun hc => hn ?_⟩
    · rcases primeRange with rfl|rfl|rfl <;> decide
    · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (dvd i _).mp hc
  have rep := cofactor_progression (k:=6) (t:=t) (d:=d) (by decide) ht a
    (fun i => ⟨(hm i).1,(dvd_mul_left (a i) 30).trans (hm i).2.1,(dvd i _).mpr
      (by simpa only [z,Nat.mul_comm] using (hm i).2.2)⟩)
    okp q
  have et : (∑ i,a i*(t+i.val))=N := by
    rw [←hs]; simp [Fin.sum_univ_succ]; ring
  have ed : d*(∑ i,a i)=30240 := by simpa [Fin.sum_univ_succ,Nat.add_assoc] using hA
  simpa only [et,ed] using rep

/-- A 10-bit index selects six 5-bit multipliers. Each verified starting sum
certifies all of its translates by 30,240. -/
theorem six_packet (len N dict word : ℕ) (h : 
    let valid := fun (j : ℕ) =>
      let f := dict >>> (30*((word >>> (10*j))%1024))
      let a := fun i : Fin 6 => (f >>> (5*i.val))%32
      let A := a 0+a 1+a 2+a 3+a 4+a 5
      let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5
      let t := (N+j-b)/A
      let d := 30240/A
      let x := fun i : Fin 6 => a i*(t+i.val)
      let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
      decide (0<t ∧ d*A=30240 ∧ t*A+b=N+j ∧
      (∀ i,0<a i ∧ 30*a i∣d ∧ x i∣P) ∧
      (∃ i,¬2*x i∣P) ∧ (∃ i,¬3*x i∣P) ∧ (∃ i,¬5*x i∣P))
    (List.range len).all valid=true) (i : Fin len) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(N+i.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let j := i.val
  let f := dict >>> (30*((word >>> (10*j))%1024))
  let a := fun i : Fin 6 => (f >>> (5*i.val))%32
  let A := a 0+a 1+a 2+a 3+a 4+a 5
  let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5
  let t := (N+j-b)/A
  let d := 30240/A
  let x := fun i : Fin 6 => a i*(t+i.val)
  let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  have hh : 0<t ∧ d*A=30240 ∧ t*A+b=N+j ∧
      (∀ i,0<a i ∧ 30*a i∣d ∧ x i∣P) ∧
      (∃ i,¬2*x i∣P) ∧ (∃ i,¬3*x i∣P) ∧ (∃ i,¬5*x i∣P) := of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  obtain ⟨ht,hd,hs,hm,h2,h3,h5⟩ := hh
  exact six_at a ht hd hs hm h2 h3 h5 q

/-- The packed dictionary contains the six multipliers for each of the 655 affine families. -/
private theorem six_dictionary : ∃ d : ℕ, d=0x384106210cc6c042260b0118c78404821e101160c1405021e081261031070640441c20c1104d831021c09820870640821084830c821205890848922421604890858421821219840858248d8620443608c408c2160d22085863082262442090866044160d2108d82484426092160c4430486130611058918423624411b0c41048660c413308310523130210b02c084890b0214902c085842182160524086411902114882084722042108481130220902c088810b06110c88098411a0c110468210211a06109848084860a0c208c2810cc10a06420428310210a0210910608c2241841185060902141822110c608c6421901084860a0231190108c464046111821220260a0620990118826184244106118904184814102320cc440c21211030886410c2440c21220834044320c23410431082c08c43220232048808c244102310d0408c2260823084816084311102084c340841218c20988230901108c20844c1886122062084826046409101088c3404c1205011984140503088c1110c42042820c810a0c1204c8084813048618443410612188318502304610a066104c6208416048110424130211102c084820b0211988608503118213050408504190210b0440842360c213188308482604211842409021090830846410c610904308c8120483090213042408441090230848208c2120c2208c8108861204220848218461204410888308462204211082cc05814310108598187026044108f0c0870c08c21c20c208421605240848960441618c133024204c60b04110892085221b0213184c0858160421188241a06211048184c20a02110d060846241821190c608c6241101084c40858111022410630844c10c42220434042610c86208434088210d03204430884c08c610b0232204308c610990218844408210b082320230898120422084c440446110c10988330503104c108c8820461220810908818486190611a0441842260c410a0860844460421220c1084c82042108c2409023090432042408c21204c1108641042420c2119081084210904308481188230904110464084231102118482084cc6204220c5840438120c10870c18461208cc10c8161821608c609982304219106161844185810b021618840852260c2108c413202310c88088641a022185060a02409903088260846441061209031048818d060882308c64408216048241823088613090108c8630483190c118904184c62046112066084c809021120c3084c810c210848119023204241848109023204621902408422090611048118423208211848423041605236108408d861102308c920844108cc8188c10a0461842810c2141862110c44042420c6811023184c43050119081085822050111861320231044123021418240848820c2110d8208421090641842418824090610844408c4120c2110981c042862181c3021184d8218210888660c8260cc1084921848c218210b1240846318468104c30a02620428308610a04108d0608c244102120d04404860850230c214188108421204830882408c211106108864084c343181c04c81058463021111861844220c48184840a023308280a04130c230b0234044608c4830423408c108c281186120cc4184c80886108d81184832202122064084231104220424184422086120c8108421090620e02c18441c304108c8233186090623182c088432198108983484cc1106108424320211b02308866404230b06122081184212106109081184432084110b0c08461c30211842431901088c30a02420d0118c634108108c262186130cc408421204260899808b0231861c046c08443204cc085831242c205213044c30484604c1098cc105861904149181084c30844820c430a061204c6084c430c2810c8308c8810c882042312083184630b021198c408422110620886410826090214050c6042266041c0582104612092908886498c4610211842422021118680a04608c61218c10884c1850209861318441046160841160c6184842306148d241058920421098430a0c2185014302c404426602110483330222186c08c243182320d0219086184612048108483104c43070109081618224b06110d2c084680844609064404c810461184441846643181c082c1046166021190620a021604636042408863604210e02c10821610292102c30521230213048608d01210231842c1848818c410884410c2409023108831042220ccc184631a02420c28304c4184282106118c8110478111010c8640842321826184860990308c634186108861104c81848810cc620423404233090618821090640870630c41c0583085291102320c8c20461210210b10c40441660416318408466088280984140d0321021460c1104861b041118cc084c208503184834084160b0118486130430b0221982430428204c10844418c23090621046418422618c1304c408c28308230848310ccc1b1011048660d83310411846421901184c218c240882320c2210c811846220841198410a0416082340c213086608901188241842460cc2085810b0481906110584084c3090c141062185011984160d0c30481230c10a08408c632204118583085033082110483184236070108581604661b0611a0631842220d8618422320410906332484204cc2102108462320432046811823405033044141843084231902230c8c10523604416186408828088c31a08208c410b06218484404420b06108c6c084c66082118c82084436188120ccc104cc1904140484185832108108464188381b0210886440c22090630b18c20521610210842c18c236042318c862050219061184831050863021c0d8108441184c8084661210208c2608483090221906120464084231904130c6c1842c23181084846182808cc20858448443190210908c30503110611a083104221902318481188232102118c810883860c211844440c63310816058460428631010858c08421211030846c1844120d860848408c431910118c634042220c230848318861190411898c6042160c23c058118426211810848331864190c1085831850320c414086408d033318108486198611910208c4408c2320c4160ccc40506630611318c1842318d031208308c4320d01098c41846c2108110c2408c2220c611048c30c412046310c8330c786042160d8c104466106140c4408cc6190210848218c23204431848110c62090231888108c622046118864084631102110c83084832306240c64104666102210d8c605826306108c631a02818c6340c6308d0318c611888c304666310110c830a0630910240464188262306210c8c30443610c11188c184612086808c831202820c4318864404682086130d8c40468630c140d8c304c36104118484198232106608c8430c63210c119884184c3210611988408cc321023 := ⟨_,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row0 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(62+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f040811ec5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d26857074f12a86d1b82c028910e00b0583000867000030e801044cf088552281401076064131840d0780814c400f007164b30b92c0ec57584091dc803e012028552a00b2e80c0614715863418e0264cc2f88d070ee12c1f11088068a706ca21bcd236869094621244c1b0680a0351a83f1782c084941e07267c4325c15384a62e4b8294371608d07046238c8110210680d06c2d14c020f00000cb30047938c9e074092a8041b88f13c910e050058762a40537017018080d80f1ec2008cbd0b88b0f8b026c344304e044120886b2a014124a00641318583121752642c08433034500b4c900815000030e8011e43716024094460104c110c00a08407816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c4201c170e4b80400f03913070470b81f574676bcfe261b8044120892d3b4143f0a0064130a0351203f1785139c331e02617d3f25c5d26c340e5400c84d0382b0709c2386420c210688406ca210c860550905cb21d4a503d08074ac1146d1291413da6034503e62d101db50e350e9c71e48137c5b2b8261c4271e82f0a4ad328891bcb40f0a105c7c1243d03d08074091dc080d8c413c200340b05830060427805926164199293d824094ce2081f0642f0a093078080300259c0000d540052c404571d073114043e012028550e00b0c40c0600501c170185a0400f038330704712c641e8b51c0a706c2d10c5225869094621244c1b068230bb1a8c7178810285b08c721f40c00815158030a8e0290372f8bf0704601064574883a4845091114c8601407428061d41038d3b07409360951b91464024470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b194142e8a006413074f11206d1b82c13c330e050058c9008b5000030e80129052160bf1944601105391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c50b36c0501d66018080d85410420428470b88b110670687f06ca2044120895b4e014208d51b01345863120080d88137c2008c260b4430f85d000340a8010c84d0382b070fa4913906488068601c87d030020140700c061d43d150be2d90311404305183c91232c0b0c5510600501cbb018900411e104941e047589bf1e82f1c2580799649e090f10905ce25c43d03c57074091dc6d3202c0290f1800b0b51f008420000355c012903716024094ce0101f20cc00a0d614016030020140000c06004274049e0a4730a8040c8512dc2b3a0854883025c8701ca60e4b80409f038330709c238c8110210686006c2d1bc52054ab194b2124d53913a0a0353983f17851028941e0262bd3f5405d26c344a8890c84d7282b1f99d374766a9371c0d606c0810cea0f0004e039004eb1b00e1d009260c7128123c82432c620c43036c0501c350183f1e4541045b2b8261c4271e82f0a59b078ef1bcd20f0a134519124100ec57074091dc951b82c028910e00b3343006015384a60e85a198371616c6904612c1f20c2f1c00d078f914c400f1a9494b341c270ec570a4090a84e0c8510282b1f80b17c0c06042158f4418080d8cc350203649c0b81f28c210687f06c2d0441205469094142084c0641318493120080d82c08420180720b40c00815000034300104437088550701401064064130686306c16030020140000c060041003c0e07473114041285213c24034620585c1006801c17
  apply six_packet 1008 (62+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row1 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(1070+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f104941e0475896e1e82f1c0fe078ef3cd8f0f0a13fd5e41c3d0ec57074091dc6d1b82c028914d40b3351f00842000032e40119929160bf228460101f625373a40d214083c04021c0016439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e0264541048d070474bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178510285b08c262bc5c0f85d26c340a8890c84d6482b1f8d03747628da2068601c808030020542000cb20b8d53186731409114044ac123c85532da50c4302a40501c630185a0411e1043308c471c4e50f82f1c0340784e1bc4d0f06b05ce25c43d03c57074091dc6d3202c0290f0340b0b43000842000030e8011e437160bf481da0101f20c2f379c01401657236015a99040641c270ed6d0a4090a84e0c8512dc2b3a00b3753406042568930e4b81989f0388d0709c0b81f110210686006c2d04412054ab228143f076064130a0351203f1782c39c331e0bd17c0c00887000030e401044cf038550701401064064131840d06c1610c4021c0005c390041003c0e074ac3606d128522582432c0b0c45c0600501c350183f1e4541045b2b8261c4271e82f0a4fe078891bcb40f0a11f87c1243d0ec572d8091dc080d82c028200e00b3343006015384a60e85a19837160240944612c1f0642f0a00d0780814c020f00000cb3004270ec570a4090a8040c8120282b0e00b0c40c0600515817018901980f468336e8fa12c1f7ecb55dca73f51730452258690946234c4c39068230bb1a91d1782c0845b08c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07473114041288f13c9103485058c31010201c170e85a0400f1043308c260b8270f82f0a4340784e044120886b194141243d0641318409120c7265480283332c0b33430060421591b3f45a19852259301950412c1f3902f1c1c007a143c1d00f1812750e8583d0ec571d00911587129a8029eb80c0ba21c406042158f4419c15e8cc4693342a0112c1fa2a8b6d4fe7d26299a7a24869094622084c268680a0351a8080d82c0842008c260b4430f815000340a8010c8370382b0704649139064883780d140f914c4001407164061d43d1513b075036c46d1b918654916f00b98151060f75f8bb1a9402f11e1ec9408cbd1c4e50f8b026c343284e1bc4d2486b05c7c1241003db607493360080d8c464020180721f43000815314030e85a0443708824094140104c064130a0630785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c43006102370173885a1980f1048d3644712c1f110210686006c2d7622a368ab90a436b97b268c2738f1679a03e02c0290f4d42617c0c0085d000032e4010c84d1602b1f8460107628c210680d06c0810c400540016439004101b00e1d07f114951281213c24034500c45c1000501c35018080d85410420434470b88b7bdf04a0ad0788004412088a105c142401003c1307409120951b91402891661450b4433a8420011b2e4011989f3d824094ce12c1f2a4f70a1415fc7d030020140700c061d427150be0a5030a8040c8512482b1f87c0c47625c0501dd101808040ec03820070470b86428c210687f06ca20441205469094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a006413184636505f0300221c0000cee0043d4049e2d8732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (1070+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row2 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(2078+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4345384e1bc4d2dc6b345191257b268c2a328d99e6a7d8ec7d66832d499a430318673147f2605a044cf088553b4143f0a006413184840791114c860f0332750e1d4a50ec571d009114c7129a8029eba100b5e03006287158f44185a5e8cc469334360112c1f1e97937a85534ef1bcd259600345191257b268c24c96353d313d42c0845b08c260b4430f815000340a8010c8370382b0704623876110210680d06c08030020140000c06004791506707473114041b81213c550e050058302a40501c17018080400f104201e0470b88b1e82f1c0ad07880044120890905c142e81003c13074091206d26514028331800b1f5bd00815158033f4e02903725824094460101f110f70a0845085f14c8601407274061d4274040e0a4730a84e0c8512dc2b0e0d00c4c325d0237017388b85800f1048d070470b8c8110210686006c2d04412088ab228143f076064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b19414238a006413068d606c2d10cea0540027439004a51b00e1d0ac115171285213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a4ad0788949cb40f0a105c7c2401003c57074092a8080d88f02820034850584310042000590e8011989f3d92d229b412c1f0642f1c09307808570ec01407164060b8270ed3b0a4090a84e0c8120282b2a00b17d3406147158630e575198cc038330709c12c1f28c21068a706ca210c52054690946234c4c39068230bb1a8c71782c0850f182170b51f009d40000355c0129037160bf481da0121520cc04a0ad14016030020140000c06004eb03c9e074092a8043d4c413c2403462058301004201c351a83f040811ec5b08c260b8270f82f0a4340784e044120886b2a0141243d06413184f1120c72642c028330e00b05830008b5000030e80129052160bf194460110520c2f1c00d0781614c400f000164390043d0ec0e1d0091dc89128b4028d71f80b0c40c0600501ca6018080d85410420070470b81f318673147f260fb04412088690941434c4c268130a0351203f1782c0845b08c262bc430f81526c340a8b80c8371602b07046238c8110210680d06c2d14c023680000cb30047938c9e074732a8041b88f13c910e050058c95c00537017018907b40f5b58d08dc81c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d8c413c20034503e48b10067314590e8fb0445408824094142c44c064130a0630785f030020f00000c39004eb0ec0e4d8091140412984028d70e0850c4c336c8701c170e45a0400f038330704712c1f1e888068601c87d1bc52054ab194b2124d5268c20a0353983f17851028941e02617d3f25c5d158340e4890c84d0382b0719d3746420cc01c0845080814c860f02005ce20b96003c67074092606d4ac1224824228622085c5d04223035548080d88137c202b8260b8274005d0a4ad32880044120890905c141259103c1307563121313d42c08553034720583010015000592e4012943716024094462c44c1102f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c4760600501c17018080400f10420428470b88b318673147f06c2d044120892d3b414208a00641318493120080d88137c2008c721f40c00815384030a88004437088550701401064064130686306c5f14c8601407274061d4101b00e07473114951285213c240e00b0c45c0606823017
  apply six_packet 1008 (2078+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row3 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(3086+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x57d260408137c5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d38c570762b2a86d1b88f028910e00b05830060673147f0e85a044cf088552281412c7606413184d607808794ea0f00079839004eb0ec0e1d0091dc8012812028552a00b0c40c0600501c630185a264541048d0704712c1f11088068a706ca21bcd236869094621244c1b0680a0351a83f1782c0285b08c262bc430f81526c340a8890c8371602b070463747620d6f1c00d1400814c400f020494b30b87931867074092606d1b812248552287c208762a4425f8631a8080d8ec1ec2008cbd0b88b0f8b026c343284e044120886b19414124100641318515120952642c08433034500b4c900815000030e8011e43716024094460104c110c00a08407816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c4201c17389260400f1056c65c470b81f28c67068601c87d04412054ab3b4143f0a006413185ec1226c614ec608333a02617c8b25c5d26c340e4800444d0382b0701423864064130688406ca210c860543305cb21d43d03cb5074ac1146d1285213c240340b2c45c06068158350e83f1e5cc736816b6526c28e1e82f378ad328ef49d700f0a105d5e2403d03cc2074091de186cc2c085534280b0b44306015000a62e4011983716024094462081f110f70a00d14008030020140000c06004271509e0a4730a8040c8122dc2b0e1230c40c25c0501c170185a0400f0383307047490641e8b51c0a706c2d10c5225869094621244c1b068230bb1a8c7178810285b08d3e2bc5c0f8b01599a0a99c5ea656488d64cd069d0b111820696b06c5f441860f1212743941cd51b00e4d809114fb1288f13c240e0620c4302a442230170e83f2f00f1043308c261c4270f82f0a4340784e3cc4d0f06b1955e41c3d0ec57074091dc6d1b82c028910e00b058c900842000030e801199a3160bf480460101f6262e3a40d2141677c4063007164b37ca477cd3b6d5154a8893e0b42494a1f87c5180c25dd3484a65cc080d9582f820071490b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec201e0bd0b4433a8870018a0e40162c9f03913070fa4913906488068601c87d030020140700c061d43d150be2d90311404305183c91232c0b0c5510600501cbb018900411e1049408c471c4e50f82f1c0340784e1bc4d0f06b1f87c3743d0ec572d8091dc080d82c028200340b0b43000842000030e8010443708824094140101f064130a06314016030020140000c06004270ec9e0a4090a8040c8512dc2b3a00b488300608701ca60e4b80409f03833070fa4901f57488378a73f51730452259301950452d05269cb0a0353983f1782c028941e02617c0c0085d000030e4010c84d0382b070460106420cc03a40d06c0810c4021c0005c390041003c0e0747f2606d12812248552287c0c43036c0501c59018080d854104202b8260b8271e82f0a52e0788004412088a134414124100ec1307409120951b88f028910e00b334300604250d1b0e85a199183d824094ce12c1f1102f0a0d607a103c0020f00000d540043d0ec571d0091dc043e156029d70e00b0c40c0600515817018901980f351333649c12c1f28c21068fe06c2d10cea05469094622084c1b068230931a8080d82c0842008c720b40c00815000030a8010443708855070140106406413184631401614c860140705c061d41003cb507503360951b85225824470622c45c2a46823035
  apply six_packet 1008 (3086+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row4 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(4094+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f1045b08c261c4270f82f0a4340784e5f04d0f06b3fcd041c3d0ec572d8091dd3c4f42c0290f0e00b0588b00842000030e801044cf08855228140101f064131840d214083c04021c0016439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e026454105fc070474bc645748897ca7536616f9189fc690946234c4c59c680a0351a83f178510285b08c260b4430f85d000340a8010c84d0382b070d03747628c88068601c808030020140700c060b879150673147f114044ac12248552287c0c4305d00501c6301808040ec1042008c470b88b0f82f1c0340784e044120886b05c142e83d03c13074091206d26514028330340b3e43006042159bb0e85a1e45225824094ce12c1f2a42f0a0d65fc5f030020f00000d0e0043d0ec9e2d8091dc0473dd68c0d73a00b488c30604201ca60e4b80409f0388d0709c2381f110210686006c2d44129054ab228b26b8762693a0a0353983f1782c39c941e02617c0c0085d000030e4010444d0382b0701401064064131840d2141614c405100705cb31d41003cb5075153606d30452258244700b2c45c06068158355483f2f08137c5b2b8261c4274005d0a4fe4a8891bcb42494a1f87c12410268c207493360080d82c084200e0725e03062015384a60e85a2943716024094462c44c0642f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c5340600515817018901980f351333649c12c1f28c210695906c2d10cea0555b4e0b2125661b13a4c98353e4e3202c0845b08c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07409114041288f13c24034620585c1004201c170e83f0400f104331e0470b92c1e82f1c176078ef04412088a1194142e83d06413184091213c26548028336e80b3357d060421591b3f56419852259301950412c1f20cc03a4845091114c86511812750e1d4a5555d21d0ac11489128b42494a1f87c5190b7e6719b6045cc080da087d420429490b88b318673147f260fb0441208869094142084c724130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d3502b3649c238c8064210686006c2d030020540000cb20043d4049e1d073114043048f13d120e00b058c90600501c17018900400f1049408c471c4e50f82f1c0340784e1bc4d0f06b05c7c1241003c57074091dc080d8c4028201800b1f43000815158030e85a04437088553b4140101f06413184630791114c8601407494061d4270ec570a4090a84e0c8510282b3a00b67d34061a1568a6650b819969350330709c12c1f110210686006c2d30452258ab1950452d05268c20a0353983f1782c39c941e0bd17c0c00887000032e401291a3160bf364460116a28c210680d06c1610c400540016439004101b00e1d0ac11495128c413c24034500c45c1000501c35018080d854104202b8260b8274005d0a52e0788004412088a1344149c9910ec134c809121313d48f029a6034850584310042000590e8011989f3d824094ce12c1f2a42f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b1f80b0c4760600501cf401808040cc03820070470b81f318673147f260fb04412088690941434c4c06413184bb1211d1782c0843308cee0b45c008b0000030a80129037160bf1957d011c620cc04a0ad14016030020140000c06004eb03c9e074732a8043d4c413cd703485058c3101ac01c59
  apply six_packet 1008 (4094+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row5 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(5102+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0ecc22d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413184840780814c860f0207a5de0b92c0ec57584091dc809b812028552a00b2ea73061471586341a78264cc469336e8ee12c1f9f9797f4a7a0a861bcd259469094621244c268680a0351a83f1782c084941e0720b44325c15000a60e401294370388d07046238c8110210680d06c2d030020140000c06004791509e07473114041b88f13c910e050058302a40501c17018080400f1042008c470b88b0f82f1c0340784e044120886b2a0141243d0641318409120c7264c4028331800b1f43000815158030e85a1e43725824094460101f1102f0a0840785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c4c30604237017388b81980f1056c070470b81f924679c0fe261b8044120892d3b4143f0a0064130a0351203f1782c39c331e02617c0c0085d000032e4010c84d1602b194460116a28c210680d06c1610c400540016439004101b00e1d0ac11495128c413cd7034500c4c91000501c59019261e4541045b2b8261c4274005d0a4ad0788949cb40f0a105c7c2401003c57074092a8080d88f02820034850588b1004250c590e85a199293d824094ce12c1f0642f0a09307808030020f02000d960b92c0ecbe4d8091140461412028552a00b0c4300600501c630185a040cc038330704712c1f1e821068a706ca210c52054690946234c4c39068230bb1a8c71782c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad1401649d700150905c062424f03d6d074096c8fb6ce0e98c24470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b19414124a006413074f11206d1b82c13c330e05005830008b5000030e80129052160bf194460110520c2f1c00d0781614c400f000164390043d0ec0e1d0091dc89128b4028d71f80b0c50b0600501cf4018080d85410420428470b81f110670687f06ca2044120895b4e014208d51b01345863120080d82c0842008c262bc430f81526c340a8b80c8371602b07046238c8064210680d06c2d14c023680000cb30043d38c9e074732a8041b88f13c910e00b058c90600515817018902f00f1ec941e0bd94dbf6016f4a0ad32a563cd8f65df15c95f7c81038e5a97915360953202c0850f180720b51f008150000355c012903716024094460104c110c00a08414016030020140000c06004274040e0a4730a8040c8512dc2b0e0850c4c336c8701c170e45a0400f0383307047491391e888068601c87d1bc52054ab194b2124d53913a0a0353983f17851028941e0262bd3f5405d158344a8890c84d3502b1f89c2387628c210695906c0810d8805420274b20b8a5318671d009114c71281213c24034502c43010042230350e83f1e48137c5b2b8261c4271e82f0a4ad328ef1bcd20f0a105d191243d03d08074091dd313d42c085530340b0583006015000592e4011983716229690465881f20c2f3780d078f914c4001407164061d427150570a5030a84e0c8510282b1f80b17c0c06087484f40e4080d8ec03820070fa0b864318673147f06c2d0441208869094142084c0641318493120080d9561ec20180721f40c00815384034308004437088550701401064064130686306c5f14c8601407274061d4101b00e07473114951285213c240e00b0c45c0606823017
  apply six_packet 1008 (5102+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row6 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(6110+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f0411e1ec941e0bd589bf6002f379c10798e3cd8f95ca15c95e5c43d26857074f16c46d1b82c028914d40b8651f009d3000032e40129129160bf228460107620cc03a40d2140814c4021c0016439004eb27c0e1d0ac6e480128123c8552a1230c40c25c0501c630185a264541048d070474bc6411088068a706ca21bcd236869094621244c1b0680a0351a83f178510285b08c262bc5c0f85d26c340a8890c84d3502b1f89c23876110210686006c083c0020f00000d54005c2318671d009260044ac1213c550e050058c92a40537017018902f00f1ec3308cbd1c4e50f8b026c343284e3cc4d2dc6b1955f1241038d084c915360953202c0850f034500b4c900815000030e8011e437160bf480460116e20cc03a4840781614c8601407494061d4270ec570a4090a84e0c8510282b5a14548934784425698a0e4b81989f03913070fa0b81f28c67068601c87d04412054ab3b4143f0a0064130a0351203f1785139c331e0bd17c8b25da1485760e480044cf038550701423864064130688406ca210c860543305cb21d43d03cb5074ac1146d1285213c240340b2c45c06068158350e83f1e48137c5b2b8261c4271e82f0a4fe4a8891bcb40f0a11f87c1243d0ecc22d8091dc080d82c084200340b058300601500059260011983716024094462081f0642f0a00d07808030020140000c0600427150570a4730a8040c8120282b0e00b0c40c0600501c170185a0400f038330704712c641e8b51c0a73f51730452258690946234c4c39068230bb1a91d178810285b08c721f40c00815158030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07473114951288f13c910e1450c43036d02370170e85a5800f1043308c260b8270f82f0a4340784e044120886b194142e83d06413074091206d1b88f028330e00b058c9060421591b0e96419852259301950412c1f39137a00d6791223c0ea21c0027439004a527c0e1d0ac11587129563c8d7505230c40c25c0501ca6018e0538541048d070473fc64110880696b06ca24418624869094622084c1b0680a0351a8080d8511ec2008c260b4430f85d000340a8010c84d0382b070fa49139064886bdea78975571e301407164061d43d1513b2d903941ee30518656546f00b33551060f7158bb1a9402f11e1ec9408cbd1c4e50f8b026c344a84e1bc4d2486b05c7c3756003d08074935cc080d82c08420034500b43000867000030e8010443708824094140104c064130a06314016030020140000c06004270ec9e0a4090a8040c8512dc2b5a00b5e030061ac01e4557d26041693508d3649c2381f110210686006c2d1bcd2054ab344b2124d52693a4c8f1678c73e02c0290f3a02617c0c0085d000030e4010c84d0382b070460106420cc01c00d06c0810c400f00005c390041003c0e074092606d1281224824228620c43036c0501c35018080d85410420434470b88b1e82f3792e0788004412088a15c814240100ec1307409120951b82c028914d40b3344306015384a62e51719837160240944612c1f110f70a00d140f914c025100000cb3004275549e0a4730a8040c8512482b0e07c0c40c25c0537017018080d80f350203649c0b88b28c210687f06c2d0441205469094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a0064130686306c5f0300221c0000c39004d51b00e4d873114041285213c24034620585c1006801c17
  apply six_packet 1008 (6110+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row7 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(7118+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4345384e3cc4d2dc6b3fcd05c476268c2074f12a86d1b82c13c910e0500588b00867000030e801044cf088553b414010a0064131840d214163c04021c0016439004a527c0e1d0ac11587129a83c8d77a1230c5ab36c0501e4001926928541048d4344769d6a1121a0696b06ca2440d23695b345e78fcd51b17d4c9c653d313d4810285b08c260b4430f85d000340a8010c84d0382b070d03747628c88068601c808030020140700c060b8791506731409114044ac12248552287c0c4302a40501c6301808040ec104201e0470b88b1e82f1c17607880044120890905c142e83d03c13074091206d2642c028331800b0b51f00842000033f4012903716024094ce0101f20cc00a0d614016030020140000c06004274049e0a4730a8040c8512dc2b3a085374c325c8701c930e4b80409f0388d0709c0b8c8110210686006c2d04412054ab228143f076064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b194142e8a006413184d606c2d10cea21c004e0390043d1b00e1d0ac8e117128522582432c0b0c45c0600501c350183f1e4541045b2b8261c4271e82f0a4fe078891bcb40f0a11f87c124100ec57074091dc080d82c028200e00b3343006015384a60e85a198371612d2284612c1f0642f1c00d0780814c400f020494b30b8270ec570a4090a84e0c8120282b2a00b17c0c060871586341975198cc350333649c12c1f28c21068a706c2d10c5205469094621244c1b068230bb1a91d1782c0850f180720b40c008150000355c01290371608d0704601064110880688406c16030020140000c060041003c0e07409114041288f13c24034620585c1004201c170e83f0400f1045b08c260b8270f82f0a4340784e044120886b2a0141243d0641318409120c7265480283332c0b33430060421591b3f45a19852259301950412c1f20c2f1c0840791114c860f1812750e1d43d0ec571d00911489128b40294a1f80b5190b06042158f4418080d8cc468207e1490b81f318673147f260fb04412088690941434c4c268130a0351203f1782c0845b08c260b4430f815000340a8010c8370382b07046238c8110210680d06c2d030020140000c06004791509e07473114041b88f13c910e050058c95c00501c17018900400f1058d08c471c4e50f82f1c0340784e1bc4d0f06b05c7c1241003c57074091dc080d8c40282032c0b5e03006042158590e85a04454088240941412c1f064130a0630785f661660f033274395f0eb0ec0e3fc09115d912984029120e00b0c43006102370173885a1980f104330704712c1f110210686006c2d30452258ab1950452d05268c20a0353983f1782c028941e02617c0c0085d000032e4010c84d1602b1f846010766256f3a40d214083cc4063007164b30b810318673147f260954ac1224824228622085c5d06823035548080d88137c202b8260b8274005d0a4ad32880044120890905c142401003c1307463120951b88f13c91034850584310102000590e8013fc9f66424094ce2c44c2a42f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b1f80b0c4760600501cf401808040cc10420364470b81f28c210687f06ca2044120552d3b414208a00641318493120080d82c0842008cee0b45c008b0000030a801044370885519414010a0064131846314016030020140000c060043d03c9e074732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (7118+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row8 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(8126+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe9260400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0edb62d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413185c0078083c1d00f0202750e0b8a50ec571d0091148012812028552a00b2e83006147158634185a264cc46933434ee12c1f1e979378a7534ef1bcd2a0c69094621244c268680a0351a83f1782c0845b08c260b4430f815000340a8010c8370382b070463747620c884580d1400814c4001407164060b879150670747f2606d1b812248552287c208762a4f75f8631a8080d8ec1ec2008cbd0b88b0f8b026c343284e044120886b05c141241003c13075151206d264c464033180721f43000815384030e85a1e43725824094460104c1102f0a0840785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c4c306042370173897d1980f1048d364470b81f110210686006c2d04412088ab228143f07606413184f1121a03e02c898334d42617c0c0085d000032e4010444d0882b19414010a0064130680d06c1610c400540016439004101b00e1d0ac114951285213c24034500c45c1000501c350183f1e4541058d6b4476c16e7bdf04a0ad0798e49d700f0a105d5e2401003c5707409360951b91402891429450b4433a8420011b2e4011989f3d824094ce12c1f2a4f70a0935fc08030020140700c060b827150be0a5030a8040c8122dc2b2a1a50c43025c0501c630185a041580383307047238641e821068a706ca210c52054690946234c4c39068230bb1a8c7178810285b08d3e2bc5c0f8b01599a0a99c5e9dc649ce64cd09e50b881a27f4d65cc5f030020f00000d0e004eb4049e8b0092a8043d4c413c2403462058301004201c351a83f040811ec3308c261c4270f82f0a4340784e1bc4d2dc6b195191243d38c57074f12a86d1b82c028910e00b0583000902000030e801291a3160bf480460121e20c2f1c00d0781614c400f007164b31d43d0ec572d8091dc893e0b40294a1f80b5180c06042158a6418080d8cc2f820071490b81f110670687f06ca20441208869094142084c1b0130a035120080d82c084201e07267c4325c15384a62e4b8294371608d07046238c8064210680d06c2d14c023680000cb30043d38c9e074732a8041b88f13c910e00b058c90600515817018902f00f1ec9408cbd1c4e50f8b026c344a84e6dc4d2486b1f87c125c57e508458935cc080d82c08420034500b48b00815000030e8010443708824094140104c064130a06307816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c8701c170e45a0400f038330704712c1f1e8881c0a73f4ef30452259301950452d05268c20a0353983f17851028941e02617d3f25c5d158340e4890c84d0382b0709c2386420c210688406c0810c860542005cb20b8a503c670747f1146d1281213c550345020830101db50c630e8080d88137c202b8260b8271e82f0a4ad3288004412088a105c141243d03c1307409121313d4c413da60340b05830060427805991964199693d824094ce2c41f1102f0a0d60787d0300286c0000d540043d404571d073114043e156029120e00b0c40c0600501c17018900400f039130704712c646a9376d4fe06c2d10cea24869094622084c1b068230931a8080d8811ec2008c721f40c00815384030a8800443708855070140106406413184635091114c8601407494061d41038cb507503360951b852258244700b2c45c0606823035
  apply six_packet 1008 (8126+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row9 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(9134+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f040811ec5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d268572d8f12a93c7d82c0290f0e00b0583000867000030e801044cf088552281401076064131840d0780814c400f00016439004eb0ec0e1d0091dc8012812028552a00b0c40c0600501c630185a26454105330704712c1f1e888378a7534ef6f918594690946234c4c268680a0351a83f1782c0285b08c262bc430f81526c340a8890c8371602b0704623876110210680d06c0814c023680000cb3004793186707473260041b81213c550e050058763fc0537017018080d80f5b42008dc80b88b0f8b026c343284e044120886b1941412410064131851512095264c413c33034503e4c9100b550c590ea0d1e45225824094ce2c44c110f70a0d60785f030020f00000c39004eb0ec0e4d8091140412984028d70e0850c4c336c4201c170e4b80400f039130704712c1f28c88068601c87d44186054ab4e0b28c8d5268c20a0353983f1785139c941e02617c8b25c5d26c340e4800444d0382b070142e86406413184843fd1114c865103305ce21d43d03cb5076596c86d30452258244700b2c45c06068158355483f2f08137c5b2b8261c4274005d0a4ad328891bcb42490905c7c1257b03cc2074932a8080d82c0842003472058301001500059260012943716024094462c44c0642f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c4300600501c170185a0400f106374344712dfe1e9371c15906c2d10cd23695b4e1e71258b1b13a4ca4c53cc73e0810285b08c721f40c00815158030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07409114951288f13c240e0620c4302a442230170e83f2f00f104331e0470b92c1e82f1c176078ef04412088a1194142e83d06413074091206d1b82c028334d40b3351f00842000032e40119852160bf194460101f391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d7282b9d99d7dd91065a2068601c87d03002054ab00cb23803d404be2d9ec11404305183c91232c0b0c5510600501cbb018900411e1049408c471c4e50f82f1c0340784e1bc4d0f06b05c7c3743d03c57074091dc080d82c028200340b0b43000842000030e80104437088553b4140101f0641318463140165716601433538065f0270ed6d0a4090a84e0c8512dc2b3a00b4893406087568a60e4b81989f038330709c2381f110210686006c2d1bc52054ab194b2124d52693a0a0353983f1782c39c941e0bd17c0c00887000030e40129158038bf070460106420cc01c00d06c1610c400f00005c390041003c0e074093606d128c424824228620c43036c0501c35018080d854104202b8260b8271e82f0a52e0788004412088a1344141243d0ec132d809121313d42c029530e00b3343006015384a60e85a19837160240944612c1f1102f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c40c0600515817018080d80f468207e0fa0b81f318673147f260fb04412088690941434c4c06413184bb1211d1782c0843308c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07473114041288f13c9103485058c31010201c17
  apply six_packet 1008 (9134+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row10 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(10142+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f1045b08c261c4270f82f0a4340784e3cc4d0f06b5c8d041c3d0ec57074091dc6d1b82c028910e00b0588b00842000030e801044cf08855228140101f064131840d2140877c4063007164b30b92c7cd3b585156e4803e0129bc552a1fa2e80c25d4748463650e0265582f88d070ee4bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178511ec941e0bd0b4433a8870018a0e40162c9f03913070fa4913928c88068601c87d030020140700c061d479150be4d8091140475529249122287c0c4302a40501cbb01808040ec1042008c470b88b0f82f1c0340784e044120886b2a0142e83d0641318409120c72642c028330340b0b43000842000030e8011e43716024094ce0101f20c2f0a0d614016030020140000c06004270ec9e0a4090a8040c8512dc2b3a00b374c30604201c930e4b80409f03913070fa0b81f574676be4d261b8044120892d3b4143f0a0064130a0351203f1782c39c331e02617c0c0085d000030e4010c84d0382b070460106420cc03a40d06c1610c4021c0005c390041003c0e074ac3606d128c43c8d732d230c4c936c0501c59019261e4541045b2b8261c4271e82f0a59b078891bcb40f0a11f87c124100ec57074091dc080d88f028200e00b334300604250d1b0e85a199293d824094ce12c1f0642f0a093078083c0020f00000d540052c0ec571d0091dc043e012028550e00b0c40c0600515817018901980f350333649c12c1f28c21068a706c2d10c5205469094621244c1b068230bb1a91d1782c0845b08c720b40c00815000030a80129037160bf070460106420c883a4841401614c860140705c061d41003d3b07409360951b91464024470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b19414124a00641318563120c7265489d43332e0c59c307ecb55ddbb3f45a9f052259301950452d0520c2f1c0840791114c860f1812750e1d43d0ec571d00911489128b40294a1f80b5190b06042158f4418080d8cc46820429490b81f318673147f260fb0441208a6b64c142097b2681345893120080d82c0842008c260b4430f815000340a8010c8370382b07046238c8064210680d06c2d030020140000c060043d1509e07473114041b88f13c910e00b058c90600501c17018900400f104941e04758a551e82f1c0ad079963cd8f0f10905ce25c41003c57074091dc6d4f5140294c1800b1f5bd008151580355ce02903766424094460101f110f70a0845085f14c8601407274061d4274040e0a4730a84e0c8512dc2b0e1450c43025d02370173885a5800f1043307047238c8110210686006c2d30452258ab1950452d05391cb0a0353983f17851028941e0262bd3f5405d158344a8890c84d3502b1f89c2387628c21068d606c0810cea0540027439004a51b00e1d07f115871281213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a4ad0798e49cd20f0a105d5e2401003c57074092a8951b88f02891034850584310042000590e8011989f3d96c8e63a12c1f8f82f1c1ea07a3d571e301407164061d4270ed3b0a4090a84e0c8510282b1f80b17c7606042158f40e4080d8cc038200709c0b81f28c210687f06ca20441205469094142084c0641318493120080d82c08420180ee0b48b009d40000343001044370885519414010a0064131846314016030020140000c060043d03c9e074732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (10142+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row11 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(11150+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f104941e0475896e1e82f1c0fe078ef5f2050f0a13fe0a41c3d0ecc22d8091dd3c4f5ff0294c80c0b335bd060421591b7d164199293da1c229b412c1f20cc03a4845080814c86510202750e0b8a5555d21d0ac11480128123c8552a1fa2e8309d1479dc636505a2667b9f5fc434ee4bdfe1e979378a7534ef1bcd259469094621244c59c680a0351a83f178511ec5b08c262bc5c0f85d26c340a8890c84d3502b1f89c23876110210686006c08030020540000cb2004d5318671d073114044ac1213c550e050058302a40501c170185a0400f1043308c471c4e50f82f1c0340784e1bc4d0f06b05ce21241003c57074091dc6d4f4c40294c1800b1f43000815158030e85a1e437890bf690460101f6242f378840791114c8601407494061d4270ec570a4090a84e0c8510282b3a00b37534060425689389cb8199693508d0709c0b81f110210686006c2d04412088ab228143f076064130a0351203f1782c39c331e0bd17c0c00887000032e401044cf0885519414010a0064130680d06c1610c400540016439004101b00e1d0ac114951285213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a59b078896dcb40f0a11f87c51a0b0ec57458092a8080d88f02820034850584310042000590e8011989f3d824094ce12c1f0642f0a09307808030020140700c060b8270ecbe0a4090a8040c8120282b2a00b0c4300600501c630185a040cc038330704712c1f1e8b51c0a73f51730452258690946234c4c39068230bb1a91d1782c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad14016030020140000c06004eb03c9e074732a8043d4c413cd70348505830101ac01c5957d260408137c3308c260b8270f82f0a4340784e044120886b194141243d06413075631206d1b88f028330e00b05830060b55ddbb0e85a7b452259301950412d053902f1c0d607922794ea0f000798390043d0ec0e1d0091de3b12956028d75040b0c40c0600501ca6018e0538541048d0704712c1f11088068fe06ca24418624869094622084c1b0680a0351a8080d82c0842008c262bc430f81526c340a8b80c8371602b070467dd910656f3780d140f914c40511a9494b341c3d38e02075ad6c46d1b918654916f00b33551060f7158bb1a9402f11e1ec9408cbd1c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d82c08420034500b48b00815000030e8010443708824094140104c064130a06307816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336d0201c173885a0400f1056c4344712c1f1ea22068601c87d1bcd2054ab344b2124d5268c24c963678c7615dd02a643a02617d3f25c5d158340e4890c84d0382b0709c2386420c210688406c0810c860542005cb20b8a503c67074091146d1281213c24034502083010042230350e8080d9cc73420434ee0b88b1e82f378ad3288004412088a105c142403d03c1307409121c26cc2c085534d40b0b44306015000a62e4011983716024094462c41f110f70a00d1407d030020140000c06004271509e0a4730a8040c8512482b0e07c0c40c25c0501c17018080400f03820070470b864318673147f06c2d0441208869094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a0064130686306c5f44148368332743941c3d1b00e2d873115171285213c240e00b0c45c0606823017
  apply six_packet 1008 (11150+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row12 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(12158+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4348184e1bc4d2dc6b344d012476269b6074f12a86d1b82c13c910e0500583000867000030e801044cf088553b414010a0064131840d0781614c400f00016439004eb0ec0e1d0091dcc712a3c028d77a00b0c4300600501cf40185a5e8541048d4344712c1f111790696b06ca21bcd23695b34519124d51b0c24c96353d313d42c0285b08c262bc430f81526c340a8890c8371602b0704623876110210680d06c0814c020f00000cb3004793186707409260041b81213c550e050058762a40537017018080d80f1ec201e0bd0b88b6016f4a0ad3288004412089f1194142e8100641318515120952642c08433180720b51f00815000033f4012903716024094460104c110c00a08414016030020140000c06004274040e0a4730a8040c8512dc2b0e0850c4c336c8701c170e4b80400f03913070470b93928c67068601c87d04412054ab3b4143f0a0064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b19414238a0064130695906ca210d4805433274b24bc3d554b51d0ac115171285213c240340b2c45c06068158350e83f1e48137c5b2b8261c4271e82f0a4ad328891bcb40f0a105c7c1243d03cc2074091dc080d82c084200340b05830060150005926001198371612d228462081f0642f4580d0780814c4001407164060b827150570a5030a84e0c8120282b2a00b17c0c06087484630e5752655803833070fa12c646a8b55dca706c2d10c5225869094621244c1b068230bb1a8c7179561ee11180721f40c008153840355ce0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07409114951288f13c240e0620c4302a442230170e83f2f00f1045b08c260b8270f82f0a4340784e044120886b2a0142e83d06413184091213c2642c028330e00b058c900842000030e80119852160bf194460101f391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864318673147f260fb04412088690941434c4c724130a0351203f178511ec5b08c260b4430f85d000340a8010c84d0382b070fa4913928c88068601c87d030020140700c061d479150be4d90311404756333c91232da50c5ab8d00501e44018900422f105c308c471c4e50f82f1c0340784e1bc4d0f06b05c7c3743d03c57074091dc080d914028200340b3e430060421587f0e85a044cf088240941412c1f064130a0635fc5f030020f00000cee004eb0ec9e3fc091dc0473dd6654d73a00b488300608701ca60e4b80409f038330709c2381f110210686006c2d1bc52054ab194b2124d52693a0a0353983f1782c028941e02617c0c0085d000030e4010c84d0382b070460106420cc01c00d2140814c400f00705cb30b81003c67074092606d4ac1224824228622085c5d04223035548080d88137c202b8260b8274005d0a52e6e4800441208a00344141241038c1307463120951b82c084910e0725e03062015384a60e85a2943716024094462c44c1102f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c4760600515817018080d80f350203649c0b81f28c210687f06c2d044120552d3b414208a00641318493120080d82c0842008c720b40c00815000030a80104437088550701401064064130686306c16030020140000c060041003c0e07473114041285213c24034620585c1006801c17
  apply six_packet 1008 (12158+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row13 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(13166+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe9c75800f1045b08c261c4270f82f0a4340784e3cc4d0f06b3fcd041c3d0ec57074091dc6d1b88f028910e00b0588b060421587f0e8fb044cf088552281412c1f06413184d6790083c0ea21c0027439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e0264541048d070474bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178510285b08c260b4430f85d000340a8010c84d0382b070d037476574881c09378808570ec01407164060b8791506731409261ee4ac12248552287c208762a4425f8631a8080d8ec1ec2008cbd0b88b0f8b026c344304e044120886b05c142e8a003c13075831206d2642c08433034500b430008b5000030e8011e43716024094ce0104c20c2f0a0d614016030020140000c06004270ec9e0a4090a8040c8512dc2b5a00b374c30604201c9357d26041693508d3649c0b81f110210686006c2d04412054ab228143f07606413184f1121a03e02c608333a02617c0c0085d000030e4010444d0382b0701401064064131840d06c1610c4021c0005c390041003c0e074ac3606d128522582432c0b0c45c0600501c350183f1e4541058d944476c16e1e82f378fe078ef9725b0f0a15ca5d240100ec57074091dc951b82c028914280b3344306015384a62e56419837160240944612c1f110f70a00d1400814c025100000cb3004275549e0a4730a8040c8122dc2b0e1230c40c25c0537017018902640f350333649c2396a28c21068a706c2d10c5205469094621244c1b068230bb1a91d178811ec5b08d3e2bc5c0f8b083d9a0a99c87ddc6488d64cd069d6a11182068d606c5f030020f00000c39004d51b00e4d809114041288f13c24034620585c1004201c170e83f0400f1043308c261c4270f82f0a4340784e1bc4d0f06b195191243d0ee022d8091dcc74f5ff0294c32c0b33430060421591b65c5a19a073d9c54821d12c1f20c2f1c0840791114c860f2317a5de1d43d0ec572d8091dc896dcb40294a1f80b5190b06042158f4418080d8cc46820429490b81f318673147f260fb0441208869094142084c268130a035120080d82c084201e0720b44325c15000a60e401294370388d07046238c8064210680d06c2d030020140000c060043d1509e07473114041b88f13c910e00b058c90600501c17018900400f1049408c471c4e50f82f1c0340784e1bc4d0f06b1f87c1243d0ec572d8091dc080d8c4028201800b1f43000815158030e85a0443708824094140101f064130a0630785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c43006102370173885a1980f104330704712c1f1e8b51c0a73f4ef30452259301950452d05268c20a0353983f1782c028941e02617c0c0085d000032e4010c84d1602b1f8460107628c210680d06c0810c400540016439004101b00e1d07f114951281213c55034500c4c91000501c59018080d854104202b8260b8274005d0a4ad0788004412088a105c142401003c1307409120951b88f0289103485058c31004250c590e85a199183d824094ce12c1f2a42f0a1410787d030020f12100e253803d0ecbe2d80911404615dd029123a00b0c5ab0600501cf401890040cc039130704712c1f28c210695906ca210d8805469094622084c5d068230931a8080d82c0842008d3e0b45c008b0000030a80104437088552a014010a006413184631401649d480143305c062403d03cb5075036c91730452258244700b2c45c0606823035
  apply six_packet 1008 (13166+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row14 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(14174+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0ecc22d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413184840780814c860f0202750e0b8a50ec571d0091148012812028552a00b2e83006147158634185a264cc46933434ee12c1f1ea89378a7534ef6f9c3594690946234c4c268680a0351a83f1782c0845b08c260b4430f815000340a8010c8370382b0704623876110210680d06c08030020140000c06004791506707473114041b81213c550e050058303fc0501c17018080400f1042008c470b88b0f82f1c0340784e044120886b05c141241003c13074091206d264c40283332c0b4bc3006042158590e85a1e45225824094ce12c1f1102f0a16b0785f84e230f1212743941c3d0ec0e2d809115d912984029120e00b0c4c30604237017388b81980f1048d0704712c1f110210686006c2d76129368ab229b46b876268c20a0353983f1782c39c941e02617c0c0085d000032e4010444d0882b2a014010a0064131840d214163cc4063007164b34bc1038cb55dd15360953045225824470622c45c39068230355483f2f08137c5b2b8261c4274005d0a4ad3288949cb42490905c7c2401003d08074932a8080d88f13c20034850584310067000590e80162c9f66424094ce2c44c0642f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b5a00b0c4300600501cf40185a040cc105333644712c1f1e8210695906ca210cd2055c44e0b2661669224b5398353cc73202c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad14016030020140000c06004eb03c9e074092a8043d4c413c2403462058301004201c351a83f0411e1ec331e0bd0b92c6002f379760798e04412088a1194142e83d06413074f11206d1b82c028334d40b59d1f008b5000032e40129052160bf194460110520cc03a40d2141614c4021c0016439004eb27c0e1d0ac4a889128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d3502b3649c238c8064210686006c2d3c0023680000d540043d5549e1d0732a8043048f13dd70e00b058c90600515817018902f00f1ec9408cbd1c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d82c08420034500b48b00815000030e80104437088553b414010a006413184630781614c8601407494061d4270ec570a4090a84e0c8510282b5a14548934784875698a0e4b81989f03833070fa12c1f28c88068601c87d1bc52054ab194b2124d5268c20a0353983f1785139c941e0bd17e1225da1485d10e6218a158039130709c2386420c210688406ca210c860550905cb21d4a503d08074091146d1291413c24034502083010042230350e8080d88137c202b8260b8271e82f0a52e5348004412088a1344141243d0ec132d809121313d42c085530340b0583006015000592e4011983716024094462c41f1102f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c40c0600501c17018080400f03820070470b864318673147f260fb04412088690941434c4c06413184bb1211d178811ec3308c721f40c00815384030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07473114951288f13c910e1450c4c336d0237017
  apply six_packet 1008 (14174+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- Every integer at least 62 is a sum of six positive numbers whose lcm is a product of six consecutive positive integers. -/
theorem representation_six {n : ℕ} (hn : 62≤n) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=n ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let r := (n-62)%30240
  let q := (n-62)/30240
  let u : Fin 2 := ⟨r/15120,by dsimp [r]; omega⟩
  let box : Fin 15 := ⟨r%15120/1008,by omega⟩
  let j : Fin 1008 := ⟨r%1008,Nat.mod_lt _ (by decide)⟩
  have go (b : Fin 15) : (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(62+1008*b.val+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
    fin_cases b
    · exact six_row0 j u q
    · exact six_row1 j u q
    · exact six_row2 j u q
    · exact six_row3 j u q
    · exact six_row4 j u q
    · exact six_row5 j u q
    · exact six_row6 j u q
    · exact six_row7 j u q
    · exact six_row8 j u q
    · exact six_row9 j u q
    · exact six_row10 j u q
    · exact six_row11 j u q
    · exact six_row12 j u q
    · exact six_row13 j u q
    · exact six_row14 j u q
  have he : n=62+1008*box.val+15120*u.val+j.val+30240*q := by dsimp [box,u,j,q,r]; omega
  exact he ▸ go box
end OMA.A392684

namespace OMA.R_oeis_a392684_R2
open Finset

lemma eraseBlock {k t : ℕ} (ht : 0<t) (i : Fin k) :
    (∏ j ∈ Finset.univ.erase i, (t+j.val)) =
    (∏ j ∈ range i.val, (t+j)) * ∏ j ∈ range (k-1-i.val), (t+i.val+1+j) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<t+i.val by omega)
  rw [Finset.mul_prod_erase _ (fun j : Fin k => t+j.val) (Finset.mem_univ _)]
  rw [Fin.prod_univ_eq_prod_range (fun j => t+j) k]
  have eq : k = (i.val+1)+(k-1-i.val) := by omega
  conv_lhs => arg 1; rw [eq]
  rw [prod_range_add,prod_range_succ]
  simp only [← Nat.add_assoc]
  ring

lemma dividesBlock {k t : ℕ} (ht : 0<t) (i : Fin k) :
    i.val.factorial * (k-1-i.val).factorial ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val) := by
  rw [eraseBlock ht, ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_prod_range]
  exact Nat.mul_dvd_mul (Nat.factorial_dvd_ascFactorial _ _) (Nat.factorial_dvd_ascFactorial _ _)

lemma compareBlock {p n : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ j ∈ range n, f j ≠ 0) (hg : ∀ j ∈ range n, g j ≠ 0)
    (h : ∀ j ∈ range n, (f j).factorization p ≤ (g j).factorization p) :
    (∏ j ∈ range n, f j).factorization p ≤ (∏ j ∈ range n, g j).factorization p := by
  rw [Nat.factorization_prod hf, Nat.factorization_prod hg, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  exact sum_le_sum h

lemma maximalBlock {k t p : ℕ} (ht : 0<t) (pp : p.Prime) (i : Fin k)
    (hm : ∀ j : Fin k, (t+j.val).factorization p ≤ (t+i.val).factorization p) :
    (∏ j ∈ Finset.univ.erase i, (t+j.val)).factorization p ≤
    (i.val.factorial * (k-1-i.val).factorial).factorization p := by
  have H (j : ℕ) (hj : j<k) :
      p ^ ((t+j).factorization p) ∣ t+i.val ∧ p ^ ((t+j).factorization p) ∣ t+j := by
    exact ⟨(pp.pow_dvd_iff_le_factorization (by omega)).2 (hm ⟨j,hj⟩),
      (pp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl⟩
  have L : (∏ j ∈ range i.val, (t+j)).factorization p ≤ i.val.factorial.factorization p := by
    have e : i.val.factorial = ∏ j ∈ range i.val, (i.val-j) := by
      rw [Nat.factorial_eq_prod_range_add_one, ← prod_range_reflect]
      apply prod_congr rfl
      intro j hj
      have := mem_range.mp hj
      omega
    rw [e]
    apply compareBlock
    · intros
      omega
    · intro j hj
      have := mem_range.mp hj
      omega
    · intro j hj
      have h := mem_range.mp hj
      obtain ⟨a,b⟩ := H j (by omega)
      exact (pp.pow_dvd_iff_le_factorization (by omega)).1 (by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub a b)
  have R : (∏ j ∈ range (k-1-i.val), (t+i.val+1+j)).factorization p ≤
      (k-1-i.val).factorial.factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one]
    apply compareBlock
    · intros
      omega
    · intros
      omega
    · intro j hj
      have h := mem_range.mp hj
      obtain ⟨a,b⟩ := H (i.val+1+j) (by omega)
      have hd := Nat.dvd_sub b a
      rw [show t+(i.val+1+j)-(t+i.val) = j+1 by omega, ← Nat.add_assoc, ← Nat.add_assoc] at hd
      exact (pp.pow_dvd_iff_le_factorization (by omega)).1 hd
  rw [eraseBlock ht,Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,Finsupp.add_apply]
  exact Nat.add_le_add L R

lemma certPrime {k t p : ℕ} (ht : 0<t) (pp : p.Prime) (i : Fin k) {a : ℕ} (ha : 0<a)
    (hm : ∀ j : Fin k, (t+j.val).factorization p ≤ (t+i.val).factorization p)
    (hd : (i.val.factorial * (k-1-i.val).factorial).factorization p ≤ a.factorization p) :
    ¬p*a ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val) := by
  intro h
  have bad := (Nat.factorization_le_iff_dvd (Nat.mul_pos pp.pos ha).ne' (by positivity)).2 h p
  rw [Nat.factorization_mul pp.ne_zero ha.ne', Finsupp.add_apply, pp.factorization_self] at bad
  have := maximalBlock ht pp i hm
  omega

theorem multiplier {k t : ℕ} (hk : 0<k) (ht : 0<t) (a : Fin k → ℕ)
    (ha : ∀ i, 0<a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial)
    (hp : ∀ p : ℕ, p.Prime → p<k → ∃ i : Fin k,
      (∀ j : Fin k, (t+j.val).factorization p ≤ (t+i.val).factorization p) ∧
      (i.val.factorial * (k-1-i.val).factorial).factorization p ≤ (a i).factorization p) :
    (∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (∑ i, a i*(t+i.val)) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  apply A392684.consecutive_cofactors hk ht a (fun i => (ha i).1) (fun i => (ha i).2.trans (dividesBlock ht i))
  intro p pp hpk
  obtain ⟨i,hm,hd⟩ := hp p pp hpk
  exact ⟨i,certPrime ht pp i (ha i).1 hm hd⟩

/-- Moving a consecutive block by the product of the least prime powers
at least k preserves which columns attain their maximal valuations. -/
lemma moveMaximum {k p s t L : ℕ} (ht : 0 < t) (hs : 0 < s) (pp : p.Prime)
    (cong : s ≡ t [MOD L]) (hd : p^(Nat.log p (k-1)+1) ∣ L)
    (i : Fin k) (hm : ∀ j : Fin k, (s+j.val).factorization p ≤ (s+i.val).factorization p) :
    ∀ j : Fin k, (t+j.val).factorization p ≤ (t+i.val).factorization p := by
  intro j
  by_contra! h
  let a := (t+i.val).factorization p
  let e := Nat.log p (k-1)+1
  have huge : k-1 < p^e := Nat.lt_pow_succ_log_self pp.one_lt _
  have small : a < e := by
    by_contra! hle
    have common (m : Fin k) (he : e ≤ (t+m.val).factorization p) : p^e ∣ t+m.val :=
      (pp.pow_dvd_iff_le_factorization (by omega)).2 he
    have hi := common i hle
    have hj := common j (hle.trans h.le)
    have ne : i.val ≠ j.val := by
      intro he
      simp [he] at h
    rcases lt_or_gt_of_ne ne with hl|hl
    · have h₁ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hj hi)
      omega
    · have h₁ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hi hj)
      omega
  have div : p^(a+1) ∣ L := (pow_dvd_pow p small).trans hd
  have transfer (m : Fin k) : p^(a+1) ∣ s+m.val ↔ p^(a+1) ∣ t+m.val := by
    have hmod := (cong.of_dvd div).add_right m.val
    exact ⟨fun h₁ => Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h₁.modEq_zero_nat),
      fun h₁ => Nat.modEq_zero_iff_dvd.mp (hmod.trans h₁.modEq_zero_nat)⟩
  have hj : p^(a+1) ∣ s+j.val := (transfer j).2
    ((pp.pow_dvd_iff_le_factorization (by omega)).2 h)
  have hi := ((pp.pow_dvd_iff_le_factorization (by omega)).1 hj).trans (hm j)
  have no := (pp.pow_dvd_iff_le_factorization (by omega)).1
    ((transfer i).1 ((pp.pow_dvd_iff_le_factorization (by omega)).2 hi))
  exact Nat.not_succ_le_self a no

/-- A finite table for each k. Each entry consists of a displacement and
k divisors. Only the sum, first moment, and designated prime powers matter. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k →
    let L := ∏ p ∈ k.primesBelow, p^(Nat.log p (k-1)+1)
    ∃ A : ℕ, 0 < A ∧ A ≤ (k-1).factorial ∧
    ∀ u : Fin L, ∀ r : Fin A, ∃ b : Fin k, ∃ a : Fin k → ℕ,
      (∀ i, 0<a i ∧ a i ∣ i.val.factorial * (k-1-i.val).factorial) ∧
      (∑ i, a i) = A ∧ (∑ i, a i * i.val) = A*b.val+r.val ∧
      (let s := u.val + L*k - b.val
       ∀ p : ℕ, p.Prime → p<k → ∃ i : Fin k,
        (∀ j : Fin k, (s+j.val).factorization p ≤ (s+i.val).factorization p) ∧
        (i.val.factorial * (k-1-i.val).factorial).factorization p ≤ (a i).factorization p)

theorem tableTail (h₂ : H2) {k n : ℕ} (hk : 9 ≤ k) (hn : k.factorial ≤ n) :
    ∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = n ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j) := by
  let L := ∏ p ∈ k.primesBelow, p^(Nat.log p (k-1)+1)
  have hL : 0 < L := by
    apply prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primesBelow hp).pos _
  obtain ⟨A,hA,hG,tab⟩ := h₂ k hk
  let u : Fin L := ⟨(n/A)%L, Nat.mod_lt _ hL⟩
  let r : Fin A := ⟨n%A,Nat.mod_lt _ hA⟩
  obtain ⟨b,a,ha,hsum,hfirst,hp⟩ := tab u r
  have hq : k ≤ n/A := by
    apply (Nat.le_div_iff_mul_le hA).2
    apply le_trans (Nat.mul_le_mul_left k hG)
    rwa [Nat.mul_factorial_pred (by omega : k ≠ 0)]
  let t := n/A - b.val
  let s := u.val + L*k - b.val
  have ht : 0<t := by unfold t; omega
  have late : k ≤ L*k := Nat.le_mul_of_pos_left k hL
  have hs : 0<s := by unfold s; omega
  have cong : s ≡ t [MOD L] := by
    apply Nat.ModEq.add_right_cancel' b.val
    rw [show s+b.val = u.val+L*k by unfold s; omega,show t+b.val = n/A by unfold t; omega]
    exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.mod_modEq _ _)
  have total : (∑ i, a i*(t+i.val)) = n := by
    simp_rw [Nat.mul_add]
    rw [sum_add_distrib,← sum_mul,hsum,hfirst,← Nat.add_assoc,← Nat.mul_add,
      show t+b.val = n/A by unfold t; omega]
    exact Nat.div_add_mod n A
  rw [← total]
  apply multiplier (by omega) ht a ha
  intro p pp hpk
  obtain ⟨i,hm,hw⟩ := hp p pp hpk
  have hd : p^(Nat.log p (k-1)+1) ∣ L :=
    dvd_prod_of_mem (fun q => q^(Nat.log q (k-1)+1)) (Nat.mem_primesBelow.mpr ⟨hpk,pp⟩)
  exact ⟨i,moveMaximum ht hs pp cong hd i hm,hw⟩



open Finset

/-- Fill the remaining slots by one adjusted term and sufficiently many ones. -/
lemma initialPad (P : ℕ → Prop) {r z h : ℕ} (hr : r ≤ z) (hh : h < r)
    (small : ∀ a : ℕ, 0 < a → a ≤ r → P a)
    (d : Fin h → ℕ) (hd : ∀ i, P (d i)) (hs : ∑ i, d i = z-r) :
    ∃ y : Fin r → ℕ, (∀ i, P (y i)) ∧ ∑ i, y i = z := by
  classical
  let I := Fin h ⊕ Fin (r-h-1) ⊕ Unit
  let e : I ≃ Fin r := Fintype.equivFinOfCardEq (by simp [I]; omega)
  let f : I → ℕ := Sum.elim d (Sum.elim (fun _ => 1) (fun _ => h+1))
  have ok : ∀ i, P (f i) := by
    rintro (i | i | i)
    · exact hd i
    · exact small 1 (by omega) (by omega)
    · exact small (h+1) (by omega) (by omega)
  refine ⟨fun i => f (e.symm i), fun i => ok _, ?_⟩
  rw [e.symm.sum_comp f]
  simp [I, f, Fintype.sum_sum_type, hs]
  omega

lemma initialCovers {m L : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p ^ m.factorization p ∣ L) : m ∣ L := by
  by_cases hz : L = 0
  · rw [hz]
    exact dvd_zero m
  apply (Nat.factorization_le_iff_dvd hm.ne' hz).mp
  intro p
  by_cases hp : p ∈ m.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hz).mp (h p hp)
  by_cases pr : p.Prime
  · have hnd : ¬ p ∣ m := fun a => hp (Nat.mem_primeFactors.mpr ⟨pr, a, hm.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

lemma initialFactorial (k : ℕ) : ∏ j ∈ range k, (1+j) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    ring

/-- The selected prime powers already realize the LCM. All further terms are divisors. -/
lemma initialAssemble {m k n r : ℕ} (hm : 0 < m) (hlen : m.primeFactors.card + r = k)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i ∧ d i ∣ m)
    (hs : (∑ p ∈ m.primeFactors, p ^ m.factorization p) + ∑ i, d i = n) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ univ.lcm x = m := by
  classical
  let I := ↥m.primeFactors ⊕ Fin r
  let e : I ≃ Fin k := Fintype.equivFinOfCardEq (by simpa [I] using hlen)
  let a := fun p : ℕ => p ^ m.factorization p
  let f : I → ℕ := Sum.elim (fun p => a p.1) d
  let x := fun i : Fin k => f (e.symm i)
  have ok : ∀ i, 0 < f i ∧ f i ∣ m := by
    rintro (p | i)
    · have hp := Nat.prime_of_mem_primeFactors p.2
      exact ⟨pow_pos hp.pos _, (hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl⟩
    · exact hd i
  refine ⟨x, fun i => (ok _).1, ?_, ?_⟩
  · dsimp [x]
    rw [e.symm.sum_comp f]
    have hsum : (∑ p : ↥m.primeFactors, a p.1) = ∑ p ∈ m.primeFactors, a p := by
      simpa using m.primeFactors.sum_attach a
    simpa [I, f, Fintype.sum_sum_type, hsum, a] using hs
  · apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun i _ => (ok (e.symm i)).2
    · apply initialCovers hm
      intro p hp
      have h := Finset.dvd_lcm (f:=x) (Finset.mem_univ (e (.inl ⟨p,hp⟩)))
      simpa [x, f, a] using h

/-- A short sum of factorial divisors covers the initial interval with t = 1. -/
lemma initialInterval {k n : ℕ}
    (hmin : (∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p) +
      (k - (k.factorial).primeFactors.card) ≤ 2 ^ k - 2)
    (hshort : ∃ h : ℕ, h < k - (k.factorial).primeFactors.card ∧
      ∃ d : Fin h → ℕ, (∀ i, 0 < d i ∧ d i ∣ k.factorial) ∧ ∑ i, d i = n - (∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p) -
        (k - (k.factorial).primeFactors.card))
    (hlo : 2^k-2 ≤ n) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) := by
  let s := ∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p
  let r := k - (k.factorial).primeFactors.card
  have bound : s + r ≤ n := hmin.trans hlo
  obtain ⟨h, hlt, d, hd, hs⟩ := hshort
  have hr : h < r := hlt
  have small : ∀ a : ℕ, 0 < a → a ≤ r → 0 < a ∧ a ∣ k.factorial := by
    intro a ha har
    exact ⟨ha, Nat.dvd_factorial ha (har.trans (Nat.sub_le _ _))⟩
  obtain ⟨y, hy, ys⟩ := initialPad (fun a => 0 < a ∧ a ∣ k.factorial)
    (r:=r) (z:=n-s) (by omega) hr small d hd hs
  have len : (k.factorial).primeFactors.card + r = k := by omega
  have total : s + ∑ i, y i = n := by omega
  obtain ⟨x, hx, xs, xl⟩ := initialAssemble k.factorial_pos len y hy total
  exact ⟨x, hx, xs, 1, by decide, xl.trans (initialFactorial k).symm⟩

open Finset

lemma initialZeroDigits (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 2 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at h
    have ha : a = 0 := by omega
    have ht := ih (by omega)
    simp [Nat.ofDigits, ha, ht]

lemma initialTwo {k : ℕ} (hk : 0 < k) : k.factorial.factorization 2 ≤ k-1 := by
  have v := Nat.sub_one_mul_factorization_factorial (n:=k) Nat.prime_two
  have non : (Nat.digits 2 k).sum ≠ 0 := by
    intro hz
    have eq := initialZeroDigits _ hz
    rw [Nat.ofDigits_digits] at eq
    omega
  omega

lemma initialBase {p : ℕ} (hp : 3 ≤ p) : p^6 ≤ 2^(5*(p-1)) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have step : (p+1)^6 ≤ 32*p^6 := by
      have h := Nat.pow_le_pow_left (show 2*(p+1) ≤ 3*p by omega) 6
      rw [mul_pow, mul_pow] at h
      norm_num at h
      omega
    rw [show 5*(p+1-1) = 5*(p-1)+5 by omega, pow_add]
    exact step.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ih)

lemma initialOdd (k : ℕ) {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) :
    p ^ k.factorial.factorization p ≤ 2 ^ (k-k/6) := by
  let v := k.factorial.factorization p
  have hleg : (p-1)*v ≤ k := by
    rw [show v = k.factorial.factorization p by rfl, Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  have bound : (p^v)^6 ≤ (2^(k-k/6))^6 := by
    calc
      (p^v)^6 = (p^6)^v := by rw [← pow_mul, ← pow_mul, mul_comm v]
      _ ≤ (2^(5*(p-1)))^v := Nat.pow_le_pow_left (initialBase h) _
      _ = 2^(5*((p-1)*v)) := by rw [← pow_mul, mul_assoc]
      _ ≤ 2^((k-k/6)*6) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(k-k/6))^6 := pow_mul _ _ _
  by_contra! hbig
  exact (not_lt.mpr bound) (Nat.pow_lt_pow_left hbig (by decide))

lemma initialPrimeCount (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    refine mem_Icc.mpr ⟨pr.pos, ?_⟩
    by_contra! lt
    have pos := pr.factorization_pos_of_dvd k.factorial_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.factorization_factorial_eq_zero_of_lt lt] at pos
    omega
  simpa using card_le_card sub

lemma initialSize {k : ℕ} (hk : 64 ≤ k) :
    k * 2^(k-k/6) + 2^(k-1) + k ≤ 2^k-2 := by
  have exp (j : ℕ) (hj : 10 ≤ j) : 24*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have q := exp (k/6) (by omega)
  have h : 4*k ≤ 2^(k/6) := by omega
  have u := Nat.mul_le_mul_right (2^(k-k/6)) h
  rw [← pow_add, show k/6+(k-k/6) = k by omega, mul_assoc] at u
  have a : 2^(k/6) ≤ (2:ℕ)^(k-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^k = (2:ℕ)^(k-2)*4 := by
    rw [show 4 = (2:ℕ)^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have c : 2^k = (2:ℕ)^(k-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

lemma initialMin {k : ℕ} (hk : 64 ≤ k) :
    (∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p) +
      (k - (k.factorial).primeFactors.card) ≤ 2 ^ k - 2 := by
  let B := 2 ^ (k-k/6)
  have point (p : ℕ) (hp : p ∈ k.factorial.primeFactors) :
      p ^ k.factorial.factorization p ≤ B + if p = 2 then 2^(k-1) else 0 := by
    by_cases h : p = 2
    · subst p
      rw [if_pos rfl]
      exact (Nat.pow_le_pow_right (by decide) (initialTwo (by omega))).trans (Nat.le_add_left _ _)
    · rw [if_neg h, add_zero]
      have pr := Nat.prime_of_mem_primeFactors hp
      exact initialOdd k pr (by have := pr.two_le; omega)
  have s := sum_le_sum point
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq'] at s
  have e : (if 2 ∈ k.factorial.primeFactors then 2^(k-1) else 0) ≤ (2:ℕ)^(k-1) := by
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have b : k.factorial.primeFactors.card * B ≤ k * 2^(k-k/6) :=
    Nat.mul_le_mul_right B (initialPrimeCount k)
  have total := initialSize hk
  omega

open Finset

lemma initialRows {k : ℕ} (h7 : 7 ≤ k) (h64 : k < 64) :
    (∑ p ∈ range (k+1), if 2 ≤ p ∧ p ≠ 4 then p^((k-1)/(p-1)) else 0) + k ≤ 2^k-2 := by
  have table : ∀ i : Fin 57, let t := i.val+7
      (∑ p ∈ range (t+1), if 2 ≤ p ∧ p ≠ 4 then p^((t-1)/(p-1)) else 0) + t ≤ 2^t-2 := by
    decide +kernel
  have result := table ⟨k-7, by omega⟩
  change (∑ p ∈ range (k-7+7+1), if 2 ≤ p ∧ p ≠ 4 then p^((k-7+7-1)/(p-1)) else 0)
    + (k-7+7) ≤ 2^(k-7+7)-2 at result
  rwa [Nat.sub_add_cancel h7] at result

lemma initialSmall {k : ℕ} (h7 : 7 ≤ k) (h64 : k < 64) :
    (∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p) +
      (k - (k.factorial).primeFactors.card) ≤ 2 ^ k - 2 := by
  let f := fun p : ℕ => if 2 ≤ p ∧ p ≠ 4 then p^((k-1)/(p-1)) else 0
  have cover : k.factorial.primeFactors ⊆ range (k+1) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    rw [mem_range]
    by_contra! h
    have pos := pr.factorization_pos_of_dvd k.factorial_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.factorization_factorial_eq_zero_of_lt h] at pos
    omega
  have point (p : ℕ) (hp : p ∈ k.factorial.primeFactors) :
      p ^ k.factorial.factorization p ≤ f p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne4 : p ≠ 4 := by
      intro h
      rw [h] at pr
      exact (by decide : ¬ Nat.Prime 4) pr
    have zero (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits p l = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.sum_cons] at h
        have ha : a = 0 := by omega
        have ht := ih (by omega)
        simp [Nat.ofDigits, ha, ht]
    have non : (Nat.digits p k).sum ≠ 0 := by
      intro hz
      have eq := zero _ hz
      rw [Nat.ofDigits_digits] at eq
      omega
    dsimp [f]
    rw [if_pos ⟨pr.two_le,ne4⟩]
    apply Nat.pow_le_pow_right pr.pos
    apply (Nat.le_div_iff_mul_le (by have := pr.two_le; omega : 0 < p-1)).mpr
    rw [mul_comm, Nat.sub_one_mul_factorization_factorial pr]
    omega
  refine le_trans ?_ (initialRows h7 h64)
  apply Nat.add_le_add _ (Nat.sub_le _ _)
  exact (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg cover (by intros; exact Nat.zero_le _))

private theorem seven_max_div {p r t : ℕ} (ht : 0<t) (hp : p.Prime) (hr : p^r≤7)
    (i : Fin 7) (hm : ∀ j : Fin 7,
      (t+j.val).factorization p ≤ (t+i.val).factorization p) : p^r ∣ t+i.val := by
  let m := p^r
  have hmp : 0 < m := pow_pos hp.pos r
  have hm7 : m ≤ 7 := hr
  let j : Fin 7 := ⟨m-1-(t-1)%m,by omega⟩
  have hj : p^r ∣ t+j.val := by
    refine ⟨(t-1)/m+1,?_⟩
    change t+(m-1-(t-1)%m)=m*((t-1)/m+1)
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (t-1) m
    have := Nat.mod_lt (t-1) hmp
    omega
  exact (hp.pow_dvd_iff_le_factorization (by omega : t+i.val≠0)).mpr
    (le_trans ((hp.pow_dvd_iff_le_factorization (by omega : t+j.val≠0)).mp hj) (hm j))

private theorem seven_max {p r t d k : ℕ} (ht : 0<t) (hp : p.Prime) (hr : p^r≤7)
    (kpos : 0 < k) (hkp : ¬ p ∣ k) (a : Fin 7 → ℕ) (ha : ∀ i, 0 < a i)
    (hc : ∀ i : Fin 7, Nat.gcd (p^r) d ∣ t+i.val →
       i.val.factorial * (6-i.val).factorial ∣ k*a i) (q : ℕ) :
    ∃ i : Fin 7, (∀ j : Fin 7, (t+d*q+j.val).factorization p ≤
       (t+d*q+i.val).factorization p) ∧
       (i.val.factorial * (7-1-i.val).factorial).factorization p ≤ (a i).factorization p := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 7 => (t+d*q+j.val).factorization p) Finset.univ_nonempty
  have H (j : Fin 7) := hm j (Finset.mem_univ _)
  have he := seven_max_div (t:=t+d*q) (by omega) hp hr i H
  have hd : Nat.gcd (p^r) d ∣ t+i.val := by
    have h := Nat.dvd_sub ((Nat.gcd_dvd_left _ d).trans he)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (p^r) d) q)
    rwa [show t+d*q+i.val-d*q=t+i.val by omega] at h
  have h1 := (Nat.factorization_le_iff_dvd
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    (Nat.mul_pos kpos (ha i)).ne').mpr (hc i hd)
  have h2 := h1 p
  rw [Nat.factorization_mul kpos.ne' (ha i).ne',Finsupp.add_apply,
     Nat.factorization_eq_zero_of_not_dvd hkp,zero_add] at h2
  exact ⟨i,H,h2⟩

private theorem seven_primes {t d : ℕ} (ht : 0<t)
    (a : Fin 7 → ℕ)
    (ha : ∀ i : Fin 7, let D := i.val.factorial * (6-i.val).factorial
      0<a i ∧ a i ∣ D ∧ (Nat.gcd 4 d ∣ t+i.val → D ∣ 45*a i) ∧
        (Nat.gcd 3 d ∣ t+i.val → D ∣ 80*a i) ∧
        (Nat.gcd 5 d ∣ t+i.val → D ∣ 144*a i))
    (q : ℕ) (p : ℕ) (hp : p.Prime) (hl : p<7) :
    ∃ i : Fin 7, (∀ j : Fin 7, (t+d*q+j.val).factorization p ≤
       (t+d*q+i.val).factorization p) ∧
       (i.val.factorial * (7-1-i.val).factorial).factorization p ≤ (a i).factorization p := by
  have hr : p=2 ∨ p=3 ∨ p=5 :=
    (show ∀ j : Fin 7, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 by decide) ⟨p,hl⟩ hp
  rcases hr with rfl|rfl|rfl
  · exact seven_max (r:=2) (k:=45) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.1) q
  · exact seven_max (r:=1) (k:=80) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.2.1) q
  · exact seven_max (r:=1) (k:=144) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.2.2) q

/-- As in the six-term verification by @holoiii (A392684.R1),
each packed row supplies an affine family, here with variable slope.
The test for a prime need only cover possible maximal valuations
along the progression, detected by gcd with its step. -/
private theorem seven_at {N R t d : ℕ} (a : Fin 7 → ℕ) (ht : 0<t)
    (hR : d*(a 0+a 1+a 2+a 3+a 4+a 5+a 6)=R)
    (hs : t*(a 0+a 1+a 2+a 3+a 4+a 5+a 6)+(a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6)=N)
    (ha : ∀ i : Fin 7, let D := i.val.factorial * (6-i.val).factorial
      0<a i ∧ a i ∣ D ∧ (Nat.gcd 4 d ∣ t+i.val → D ∣ 45*a i) ∧
        (Nat.gcd 3 d ∣ t+i.val → D ∣ 80*a i) ∧
        (Nat.gcd 5 d ∣ t+i.val → D ∣ 144*a i))
    (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=N+R*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  have rep := multiplier (k:=7) (t:=t+d*q) (by decide) (by omega) a
    (fun i => ⟨(ha i).1,(ha i).2.1⟩) (seven_primes ht a ha q)
  have he : (∑ i, a i*(t+d*q+i.val))=N+R*q := by
    rw [← hR, ← hs]
    simp [Fin.sum_univ_succ]
    ring
  simpa only [he] using rep

private theorem seven_packet (len N R word : ℕ) (h :
    let valid := fun j : ℕ =>
      let f := word >>> (56*j)
      let a := fun i : Fin 7 => (f >>> (8*i.val))%256
      let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6
      let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6
      let t := (N+j-b)/A
      let d := R/A
      decide (0<t ∧ d*A=R ∧ t*A+b=N+j ∧
        ∀ i : Fin 7, let D := i.val.factorial * (6-i.val).factorial
          0<a i ∧ a i ∣ D ∧ (Nat.gcd 4 d ∣ t+i.val → D ∣ 45*a i) ∧
            (Nat.gcd 3 d ∣ t+i.val → D ∣ 80*a i) ∧
            (Nat.gcd 5 d ∣ t+i.val → D ∣ 144*a i))
    (List.range len).all valid=true) (i : Fin len) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=N+i.val+R*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  let j := i.val
  let f := word >>> (56*j)
  let a := fun i : Fin 7 => (f >>> (8*i.val))%256
  let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6
  let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6
  let t := (N+j-b)/A
  let d := R/A
  have H : 0<t ∧ d*A=R ∧ t*A+b=N+j ∧
      ∀ i : Fin 7, let D := i.val.factorial * (6-i.val).factorial
        0<a i ∧ a i ∣ D ∧ (Nat.gcd 4 d ∣ t+i.val → D ∣ 45*a i) ∧
          (Nat.gcd 3 d ∣ t+i.val → D ∣ 80*a i) ∧
          (Nat.gcd 5 d ∣ t+i.val → D ∣ 144*a i) :=
    of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  exact seven_at a H.1 H.2.1 H.2.2.1 H.2.2.2 q


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_0 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=126+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 126 5040 0x021406040203050a050c0403030503140304040305020f0c04010305011406040303050314030401060508030104030101010f0c04020305060f030403060505060104030101060303040301010406020403010105030404030101030603040301010406010403020102060404030101030306040301010306020403010202060304030201020603040301020103080403010101060404030102020306040301020106020406010101060304030202010603040301030103060403030101030604030202010306040301030103040406020101030404060102010601040303030103030406030101030304060202010303040601030103020406040101030204060302010302040602030103010406050101030104060402010301040603030103010403080101030104060105010301040306030103010403050401030104030405010301040303060205060c04030a010301040301080305030c06030a0105060c010c0501030c24180503010a0304040f05010a030408060a0105060c02060a020506040c030a0105030c040c050105030c08030a05050304030c0a0105030c010f05010a030406030f01050604060f0504050304040c0a010a030403060f010503040c0c050105030410030a0a0f060c0c0a050105030c03030f01050604040c0a0105060408030f010a030401031401050604010f0a0103062418080602050304030f0a010306241806080205060402031401030424180c0401050304040f0a0105030408060f0105060403031402050304010c0f0c1801040608010a0f0204180a050818080403080101050304020c0f010503040603140a0f010c0c0a0a01010304010301010503040306140a180204060802051e030403050a04180c04030801010303240c1805081804040608020a0f020c060a0f05180804060801050f060c0c0a0a03180c040308020a0f04040c0a0f0418040c0308010f0f0304030a0a0418080406080201030224061e0601180c040608010a0f020c060a050318040c030802050f010c0c14050318020c0608010a0f04040c0a050118060c0308020a0f0804030a0a0118040c060801050f0204180a0a0218020c060802050f020c06140a0118030c060802050f010c0c0a0f0118040c030804180603040301010118020c060803140c010403010118030604030101180602040301020118010c060804120c0304030101100203011003011806010403010310010302100301100f0104030201100f0104030102100103011003020f0f02040301020818010403010106050304020305020a0304010305040506040103050618030403010105050304030305010a030402030501030104030101011e02040301010405030404030503180604030101020506040303050405030401060505180204030202011808040301010105060404030503050304020605020503040603050105060401060503180204060201020503040306050118060403020201180604030103011804040602010105030404060502180204060202010f10040302010205030401030a0118030406010301180204060401011802040603020105030402030a0118010406050101180104060402010c0c0c030101010c1004060201010c1004060102010f060c060101010618040303010106180403020201061804030103010c1004030204010c1004030105010c080c060201010c080c060102010f040c0601030106100c03030101031804060301010318040602020103180406010301031804030601010318040305020103180403040301031804030304010318040302050103100c0603010103100c0602020103100c0601030103100c0306010103100c0305020103100c03040301030c0c0c01010103100c0302050103100c03010601061004060306010310040c0501010310040c0402010310040c030301030c0c06060201030c0c06050301030c0c030a0101030c0c06030501030c0c0308030103080c0c05010103080c0c04020103080c0c03030103080c0c02040f03010403010101030c040c080201030c0c03010a0c0601040301010103060c0c05030103060c0c04040c0304040301010a06030403010101030604180103060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_240 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=366+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 366 5040 0x0103020406061401030104030f0f020301040602180418040c03080101030104030c120f01030401030101030104030a14010301040603180c0403040103010318040c0308020a0603040103010c010604010301080803040103010a030604010301060a030401030108050604010301040c03040103010903060402030105080604010301010f0304010301030a060401030108030604030301010c060401030106010c04010301020a060402030104030c04010301020a060401030202050c0401030101060c0401030103030c04020301010a060402030201050c04020301010a060401030301050c0401030201040c0403030102030c0402030201040c0402030201030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c04040302010301040301010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06050a060c021e050101030403060a0101030404030c05050c0c011e050a0a0304031e0a0101030401060c0a050c04040f14020503040618280101030401030f140a0304030f050a05060c020f14050a0c04040f140405060402033c091808090118090f0f0304030f05050a060c020f140305060403033c01050304011e2805050c0c010f140a140304030f050505060c0c0f0f05050c04041e0a0305030406033c0205060401063c14050304080f050505060c021e0a0f050c04040f050105060402063c241e06040304010f0a0304080f050f05060c020f050a0a0c04040f050f030104030101120804090c18090a0f0304080f050c060104030101050f0c04040f050c3c03040301010c0304040301010a060304030101050f060c020f05060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c060302080103040103010103010c06010406030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050908040901082d10010303300c0101010304010308100203121018050908020903082d10010612100f0c0908010904082d10010301300c03100103121018061002060c1018081001030230060810010c03101e0610020609101e0514050304020305100a0304010305120506040103051001030130030c10010312100f0f0f0a03040203051e0f08040305051001030c101e061205030404030510030604101e090a0f030402030506140304010305080f06040103051001030c10180c090f0304030305051403040203051005030406030503140604010305080f030404030504140304030305060f0604030305 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_480 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=606+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 606 5040 0x010603040302020106030403010301030604030301010306040302020103060403010301030404060201010304040601020106010403030301030304060301010303040602020103030406010301030204060401010302040603020103020406020301030104060501010301040604020103010406030301030104030801010301040601050103010403060301030104030504010301040304050103010403030601020c0c010608010301040301080101060c10030301010c0c02060801010c0c03030a01010c0c01060901010c04080f010101060c0c060401010c0c01030c0101060c080c02010106041803030101030c10060301020604100c010101030c0c0c010101030c1003060101060c0806080101060c030f0401010604100c020101030c080f02010103041806030101060c010f060101030c080c05010103041803060101060410060801020304100c04010106040c0c0601010304100f0201010c040206100101060c03031001010304100c050101030c020f080101030c030c0a0101030c010f0901010304081801010103040c0f060101030c010c0c01020304011e01010103040618030101030c04031201010304021e010101030401030101010304011e0201010304080f0a010103040318060102060403061401010604020c1001010304060f0c0101030401180801020304040c1001010304060c0f0102030406061401020304010f1001010304030f0f0301030401061801010304020f1001010304030c1203080c04041801020103040206180101030406031801010304010c140308060c0218010101030403061802080c04041802021801010c082401080c04061801011802010c08240208060c021802021803010608280108060c041801011804010608280108060c031802180603040301010108060c021803140c010403010118030604030101180602040301020108030c061802120c0304030101100f0204030101180601040301030f0f0304030101100f0104030201100f01040301020f0c06040301010f0f0204030102081801040301010c0f06040301010f0f01040302020f0f0104030103061803040301010a0f0804030101021e010403010106180204030201011e02040301010518030403020103180604030101011e0104030201011e010403010205180204030202011808040301010218060403020102180604030102031804040302020218040406010103180204060201011806040303010118060403020201180604030103011804040602010118040406010202180204060202010f1004030201010f1004030102011803040601030118020406040101180204060302011802040602030118010406050101180104060402010c0c0c030101010c1004060201010c1004060102010f060c060101010618040303010106180403020201061804030103010c1004030204010c1004030105010c080c060201010c080c060102010f040c0601030106100c03030101031804060301010318040602020103180406010301031804030601010318040305020103180403040301031804030304010318040302050103100c0603010103100c0602020103100c0601030103100c0306010103100c0305020103100c03040301030c0c0c01010103100c0302050103100c03010601061004060306010310040c0501010310040c0402010310040c030301030c0c06060201030c0c06050301030c0c030a0101030c0c06030501030c0c0308030103080c0c05010103080c0c04020103080c0c03030103080c0c02040103080418010101030c040c080201030c0c03010a0103060c0c06020103060c0c05030103060c0c04040103060418030101030604180202010306041801030103040c0c08020103080c0603090103030c0c0a01010304041805010103030c0c0803010304041803030103020c0c0a02010303041805020103010c0c0c01010303041803040103010c0c0a03010302041805030103010418080101030204180305010301041806030103010418050401030104180405010301041803060103010c031402010301041801080103020c06080a010303040c0f040103010c060a090103030c060110010301040c1401010302040c0f050103010c030c0a01030604030f0a0103010c030a0c010301040c0f06010302040c0a0a0103010c060112010301040618030103020c0301140103010c030412010302040c050f0103010c0302140101030401030101030104031806010301040c05100103040406041401030104060f0c0103010403140a010301040c011401030104060c0f02030204060118 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_720 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=846+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 846 5040 0x0103010403060a0108060c0118040103010403040c0108030c061802050f020c060a140103010403010f05080c0302181e0108030c041804050f04040c0a140108030c031805050f0304031e0a0108030c0218060508060902181e0208060404180804080301011801010803040c18040108060118181403080302011801030803010218010103010403010101080601011801020803020218010208030103180101080304011801010803030218010108030203180101080301041801010803020218020108030103180201080302011803010803010218030108030404180c0108030101180404080604021824010806030c181e01080c0201182401080c010218240108030401180f0208030110181e02080606021824030806010618240108030210181e02080309021824010806060318240408060101182803080302081824010803090318240308060201182801080601081824010803060618240208060301182801080304081824020806010318280108060401182801080603021828140f0804030505010806010418280108030602182802080301061828010803040418280a1e030403050501080302061828050a0624300f1405140324063c0a0f0f0c0c063c14050a0c240c3c050f1e060c020f3c0a0a0624083c0a0208030101182d0a140c0c063c14051e08040305050108030201182d0108030102182d05140324013c0f0a0f0c0c103c0f140f030403050a0528060c020f3c0a0a0624033c0f051e1804020f3c0f0f020c0605050f0f0804030a050a14060c0c3c142d1802010308010f0f04040c05050f140c0c060f3c051e0304030a052d18010103080205140624031e28050f0324063c0f12280c24021824051e030403050a051e060c0c1e2d3c050c04040f0528180602030801051e0c0c060f3c0f0f0304030f05281806010308022818020603080128180401060801050f0c0c0605050f0f0304030a0a0a0f010c0c050528180301060802241808040308010a0f020c060a050a0f0804030f0524180801060801281801020608030a0f04040c0a050a0f020c06050a0a0f0804030a0a050f060c0c0505241802090308020a0f04040c050a241806010608030a0f080403050f1e1810010308020f180104030801241802010c0801241801020c08010a0f030403140524180204060804241801010c08020c1804040308011e1808090308020a0f0304030f0a050f010c0c0a050a1806040308010a0530010103100c180104060801050f0804031405081808040308010806300201031009180604030802050f020c060a0a09180404060801040a30020103100a180204060802050f04040c0a0a04180c04030801050f0804030a0f08180404060802080103040103010518080406080106030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050a1403040103010c0f06040103010101030401030810050c040103010618030401030101030104030101091403040103020c0f0304040301051803040203010a0f0604030301031806040103010a0f060402030204180304030301060f0c0401030102180604020301090f060403030202180604010302050f0c0402030101140c040103010318030401060101180604020302040f0c040303010118060401030302180304020601011803040603010218030401060202140604060301011803040306010114030c02030101180304020602010818040103010118030401060301140604060302010f0c04060301010c0c0c0103010114060403060201061804030301010f060c0403010106180402030201051804040301080301040301010105180403030201051804010601050601040301010603030403010104060204030101050304040301010306030403010104060104030201020604040301010303060403010103060204030102020603040302010206030403010201030804030101010604040301020203060403010201060204060101 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_960 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=1086+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 1086 5040 0x010301040301080501030c040f020502030c010f040501030c030f03050203040c0f010501030c020f0405040304060f050501030c010f0505020604040f06050103040c0f0205050304081e0f05030304060f0605020304080f050103100c30030105020604010f0905010604030f0805040304010f0a05010304080f060103082418060605010604010f0a05020304040f0905010304060f0805020304030f0a01060224180a050103062418080605010304040f0a05020304010f0c0103062418050901030424180c0405010304020f0c01030424180a060106012418060a01030324180c0501030224180f030103042418060a01060324061e0201030224180c0601030124180f0401030224180a080103032418050c0103022418080a01030c04300f0101030124180a0901030324180110010303240c18050103022418030f010301240c1e010106020c300a05020310010301100103012418031001030324061e0501031002030110010302240c140a0f01030401030101030224061e0601030c0430010f0c0403040103010103020c300f030a0603040103010c010604010301080803040103010a030604010301060a030401030108050604010301040c03040103010903060402030105080604010301010f0304010301030a060401030108030604030301010c060401030106010c04010301020a060402030104030c04010301020a060401030202050c0401030101060c0401030103030c04020301010a060402030201050c04020301010a060401030301050c0401030201040c0403030102030c0402030201040c0402030201030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06020f040c030105080103040103010101030404030c0603030401030105040304010301040503040103010306030401030105010604010301010803040103010303060401030102040604010301010506040103010206030401030202030604020301010406040203010203060401030201040604010302010306040303010106030401030301030604020302010206040403010103060401030301020604030302010206040106010102060402030301010604040302010106040206010101060403030301010604010602010103040803010103030401060301010604010305010203040403040101030406030301010304040602010203040106040101030403060301010304040305010103040206040101030403030601010304010605060c01040301010a03060403010101010304010308030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c060201010103040103010103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c0603020103010c0602030103010c0601040103010c0306020103010c0305030103010c0304040103010c0303050103010c030206010302040c0303010301040c0601010301040c0502010301040c0403010301040c0304010301040c0205010301040c010601030104060c010103030406030801030104060a0301030104030f01010301040608050103020406030901030104030c040103010406050801030104030a060103010406030a010301040308080103010406010c _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_1200 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=1326+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 1326 5040 0x01010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c0601020304023c0c0101030403060a0101030404030c01010304033c0c0102030c0618240101030401060c01010304180f240101030c10062d0101030401030f010106040c18240101030c1003300103060406182801010c04030f300101030c011e24010403040818280101030418062d0101060c010f3001010604081828010103041803300102030c030f3001020604011e28010106040c0c300101030c040f3001010604021e2801010c0403033c0104030c01033c01020304041e280101060403182d0101060c01033c0203060403063c010103040c0f300102030c03033c0201060408033c0101030406182d0101030c04033c02010304021830010203040218300101030c01063c0903100303023001010304031830090310020303300201030408063c010103040c033c03010304010c3c02020304010c3c01030304010c3c010c100103033002010304020c3c01020304020c3c040610040303300306100603023001010304030c3c04061001060330030610030602300a0302040305010206100603033002061004060230010610060601300a030104030502020610040305300103100c0301300506040403050102061001060530010310090601300f080304011801050603040305020103100903043005060104060501050306040305020506020403050305030404060501011804010308010118030203080105060104030504050303040605020118030103080205030404030504011801010608010101030401030105030204030a0105030304030505013c010c0601030503010406050405030104030a0205030204030506013c010c03030405080c040218010a1e0304030f0505080c04011802140a0c04040f0504080c04031801013c01040c030304080c04021802140a060c020f0503080c04041801023c010406050603080c040318020f140304080f050308060c0218010a140c04040f0502080c040418020f0a0c0c010f0501080c040618010a14060c020f050208060c0218020a0a1804020f050108060c041801051e0304080f050108060c031802013c010403030c0108060c02180305140c0c010f050108060c011804050c300c0303010108030c061802031e180c0c01020208030c021805051e0304030f0a0108030c0418040f0a0c04040f0a0108030c0318050a0a0c0c060f050108030c0218060f0a060c020f0a02080604041808011e180c0c0302010803040c18040a140304080f0a0208060402180a05140c04040f0a010301040301010a0a0c0c010f0a0108060403180a0514060c020f0a01080304081808050a1804020f0a0108060401180c0a140304030f0f0108030406180a010f3004030a03050518040c0f05010c30040c05020108030404180c010c30040c03040f050c04040f0f010c30040c01060a050c0c060f0a0a0f0304031e050108030401180f0a0a0c04040f0f05050324010f05050a0c0c060f0a05140304031e050a0a060c020f0f050f0c04040f0f010c182406030205050c0c100f0505140304080f0f050f060c020f0f0a050c04041e0505051804020f0f050a0c0c010f0f0a0a0304081e05050a060c0c0f0a05050c04180f050803010403010101033004180103050f0304081e05050601040301010603030403010104060204030101050304040301010306030403010104060104030201020604040301010303060403010103060204030102020603040302010206030403010201030804030101010604040301020203060403010201060204060101010603040302020106030403010301030604030301010306040302020103060403010301030404060201010304040601020106010403030301030304060301010303040602020103030406010301030204060401010302040603020103020406020301030104060501010301040604020103010406030301030104030801010301040601050103010403060301030104030504010301040304050103010403030605030604060f03 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_1440 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=1566+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 1566 5040 0x010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c0603020103010c0602030103010c0601040103010c0306020103010c0305030103010c0304040103010c0303050103010c030206010302040c0303010301040c0601010301040c0502010301040c0403010301040c0304010301040c0205010301040c010601030104060c010103030406030801030104060a0301030104030f01010301040608050103020406030901030104030c040103010406050801030104030a060103010406030a010301040308080103010406010c0103010403060a180306040301010103010403040c01281804030606120c03040301010103010403010f1806010403010310010302100301100f0104030201100f0104030102100103011003020f0f0204030102081801040301010c0f06040301010f0f01040302020f0f0104030103061803040301010a0f0804030101021e010403010101030104030101011e02040301010518030403020103180604030101011e0104030201011e010403010205180204030202011808040301010218060403020102180604030102031804040302020218040406010103180204060201011806040303010118060403020201180604030103011804040602010118040406010202180204060202010f1004030201010f1004030102011803040601030118020406040101180204060302011802040602030118010406050101180104060402010c0c0c030101010c1004060201010c1004060102010f060c060101010618040303010106180403020201061804030103010c1004030204010c1004030105010c080c060201010c080c060102010f040c060103080103040103010103180406030106030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050103040c0c08020103080c06030901010304010308010304041805010103030c0c0803010304041803030103020c0c0a02010303041805020103010c0c0c01010303041803040103010c0c0a03010302041805030103010418080101030204180305010301041806030103010418050401030104180405010301041803060103010c031402010301041801080103020c06080a010303040c0f040103010c060a090103030c060110010301040c1401010302040c0f050103010c030c0a01030604030f0a0103010c030a0c010301040c0f06010302040c0a0a0103010c060112010301040618030103020c0301140103010c030412010302040c050f0103010c0302140101030401030101030104031806010301040c05100803010403010101030104060f0c0103010403140a050601040301010603030403010104060204030101050304040301010306030403010104060104030201020604040301010303060403010103060204030102020603040302010206030403010201030804030101010604040301020203060403010201060204060101010603040302020106030403010301030604030301010306040302020103060403010301030404060201010304040601020106010403030301030304060301010303040602020103030406010301030204060401010302040603020103020406020301030104060501010301040604020103010406030301030104030801010301040601050103010403060301030104030504010301040304050103010403030602030c040203020103010403010801030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c040301 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_1680 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=1806+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 1806 5040 0x0f1e0804030505010803060618240208060301182801080304081824020806010318281e0f030403050a0108060302182801080602031828010806010418280108030602182802080301061828010803040418280901182401040901080302061828090610240305090f1e0304030a05090f03240408090904102408020909051024030609090410240604090f1e030403050a09031024080309090c01241001090108030201182d0a1e020c0605050a1e0804030a0509031024030809090210240606090a1e04040c05050f0f0c0c0605050a1e080403050a140f010c0c050509050c24010c0909010c24100109140f020c060a05140f0804030f0509011024010c0909010c240c0509140f04040c0a05140f020c06050a0a1e0304030f050f0f060c0c050509040c24040112140f04040c050a090110240202120a1e0304030a0a051e010c0c050509010c24020f0909020324180109051e020c060a05051e0804030f050902022418020909010324180209050f18040c0505051e020c06050a051e0804030a0a0f0f010c0c0a050f0f0204180505051e04040c050a0a0f0c0c06050a051e080403050f050f100c0c0505090108240804120f0f04040c0f050f0f020c060a0a051e03040314050a0f060c0c0a05050f01240305050f0f04040c0a0a0f180104030801051e0304030f0a0a0f060c0c050a090102241002120f0f04040c050f041801010308010c1804040308010318020103080103180102030801021803010308010218020203080101180401030801011803020308010118020303080101180104030801011803010308020118020203080201180101060801010103040103010118020103080301180102030803140a0304030f0504180c0403080101180101030804081804040608020a0f020c060a0f05180804060801050f060c0c0a0a03180c040308020a0f04040c0a0f0418040c0308010a140304030f05041808040608025a280624030f1401180c04060801090306243006120318040c030802050f010c0c14050318020c0608012d3c3024010f050118060c0308020f0a0304080f050118040c0608010a0a0c04040f050218020c060802050f020c06140a0118030c0608020a0a060c020f050118040c030804050f04040c140a0118020c060803180603040103010118030c03080505050c04040f3c18030604010301140a030401030118050304010302120c0304010301011803040c0804180206040103020f0f030401030114060604020301180106040203020f0c060401030106050304020305020a030401030504050604010305100a060401030205050304030305010a03040203050103010403010109140304010302040503040403050518030402030102050604030305040503040106050a0f06040203020418030403030101050604040305030503040206050205030406030501050604010605050f0c04020301020503040306050318030401060101180604020302040f0c040303010105030404060502180304020601011803040603010205030401030a02140604060301011803040306010114030c0203010105030402030a010818040103010118030401060301140604060302010f0c04060301010c0c0c0103010114060403060201061804030301010f060c0403010106180402030201051804040301010618040103030105180403030201051804010601010518040203030104180404030201031804060301010418040303030104180401060201031804030601010318040403030102180406030201011804080301010318040106030102180403060201021804040304010118040603030101180404060201021804010604010118040306030101180404030501011804020604010118040303060101180401060501050c0410030101040c0c0603040101180401030801030c0c06060201010c0c0c030101040c0410030201030c0c06030501020c0c08030401020c0c06060301010c0c08060201020c0c020c0101020c0c0603060f03010403010101010c0c030c0101020c0c0306060c06010403010101030c0c01030a01010c041006020c0304040301010a0603040301010101060c100303060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_1920 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=2046+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 2046 5040 0x01010304060c0f0102030406061401020304010f1001010304030f0f030103040106180f01030401030101010304030c1201180c040608010c040304010301010103040603180a0603040103010c010604010301080803040103010a030604010301060a030401030108050604010301040c03040103010903060402030105080604010301010f0304010301030a060401030108030604030301010c060401030106010c04010301020a060402030104030c04010301020a060401030202050c0401030101060c0401030103030c04020301010a060402030201050c04020301010a060401030301050c0401030201040c0403030102030c0402030201040c0402030201030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c04040302010301040301010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06050f0304060504080103040103010101030404030c0603030401030105040304010301040503040103010306030401030105010604010301010803040103010303060401030102040604010301010506040103010206030401030202030604020301010406040203010203060401030201040604010302010306040303010106030401030301030604020302010206040403010103060401030301020604030302010206040106010102060402030301010604040302010106040206010101060403030301010604010602010103040803010103030401060301010604010305010203040403040101030406030301010304040602010203040106040101030403060301010304040305010103040206040101030403030601010304010605060c01040301010a03060403010101010304010308030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c060301080301040301010103020c0601030103010c06040105060104030101060303040301010406020403010105030404030101030603040301010406010403020102060404030101030306040301010306020403010202060304030201020603040301020103080403010101060404030102020306040301020106020406010101060304030202010603040301030103060403030101030604030202010306040301030103040406020101030404060102010601040303030103030406030101030304060202010303040601030103020406040101030204060302010302040602030103010406050101030104060402010301040603030103010403080101030104060105010301040306030103010403050401030104030405010301040303060108030c10181401030104030108010803061818120408030101180102080c0602181e0108060118181403080302011801030803010218010108030418181401080601011801020803020218010208030103180101080304011801010803030218010108030203180101080301041801010803020218020108030103180201080302011803010803010218030108030c06181e010803010118041e0f0804030505010806030c181e01080c0201182401080c01021824010803060c181e141e030403050502080606021824030806010618240108030210181e020803090218240108060603182404080601011828030803020818240108030903182403080602011828 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_2160 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=2286+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 2286 5040 0x091808090808120106100c031e1001061001181410090808240608090103100c0c18100203100318141010180c0c100301020610020c1e1001031004181410120804120318090103100c061e10120803120418090c0310010301300218060c3028240908180901180905031001032810010310060c1e10300f0604030305020610010328100418040c03780108061001030230010610020328100a031001030330090310030302300203100403281009031002030330020c1001030230010c100303013006061002030330010c100203023001031002062810010c1001030330050610010602300406100306013004061004030330030610060302300306100406013004061001060330030610030602300106100903013002061006030330020610040602300106100606013002061003060330020610040305300103100c0301300106100406033002061001060530010310090601300f08030401180101061002060530010310090304300106100106063001061002030830010310030c01300c080604011801010310020c023003031001030a30010310010c0330020310010608300a1e03040305050c0803040418010103100206083001010304010301090808090818120a0806040218020908060903280906080c0401180110020624100305090806040318020801030401030105080c0402180106030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050a1403040103010c0f06040103010101030401030810050c040103010618030401030114040604010601091403040103020c0f0304040301051803040203010a0f0604030301031806040103010a0f060402030204180304030301060f0c0401030102180604020301090f060403030202180604010302050f0c0402030101140c040103010318030401060101180604020302040f0c040303010118060401030302180304020601011803040603010218030401060202140604060301011803040306010114030c02030101180304020602010818040103010118030401060301140604060302010f0c04060301010c0c0c0103010114060403060201061804030301010f060c0403010106180402030201051804040301010618040103030105180403030201051804010601010518040203030104180404030201031804060301010418040303030104180401060201031804030601010318040403030102180406030201011804080301010318040106030102180403060201021804040304010118040603030101180404060201021804010604010118040306030101180404030501011804020604010118040303060101180401060501050c0410030101040c0c0603040101180401030801030c0c06060201010c0c0c030101040c0410030201030c0c06030501020c0c08030401020c0c06060301010c0c08060201020c0c020c0101020c0c06030601010c0c08030501010c0c030c0101020c0c03060601010c0c020c0201030c0c01030a01010c0410060201020c0c01060801020c0c02030a0101060c10030301010c0c02060801010c0c03030a01010c0c01060901010c04080f010101060c0c060401010c0c01030c0101060c080c02010106041803030101030c10060301020604100c010101030c0c0c010101030c1003060101060c0806080101060c030f0401010604100c020101030c080f02010103041806030101060c010f060101030c080c05010103041803060101060410060801020304100c04010106040c0c0601010304100f0201010c040206100101060c03031001010304100c050101030c020f080101030c030c0a0101030c010f0901010304081801010103040c0f060101030c010c0c01020304011e01010103040618030101030c04031201010304021e010101030401030101010304011e0201010304080f0a010103040318060102060403061401010604020c1001010304060f0c0101030401180801020304040c10 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_2400 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=2526+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 2526 5040 0x0103010403060a180306040301010103010403040c0108030c061802120c03040301010103010403010f1806010403010310010302100301100f0104030201100f0104030102100103011003020f0f0204030102081801040301010c0f06040301010f0f01040302020f0f0104030103061803040301010a0f0804030101021e010403010101030104030101011e02040301010518030403020103180604030101011e0104030201011e010403010205180204030202011808040301010218060403020102180604030102031804040302020218040406010103180204060201011806040303010118060403020201180604030103011804040602010118040406010202180204060202010f1004030201010f1004030102011803040601030118020406040101180204060302011802040602030118010406050101180104060402010c0c0c030101010c1004060201010c1004060102010f060c060101010618040303010106180403020201061804030103010c1004030204010c1004030105010c080c060201010c080c060102010f040c0601030106100c03030101031804060301010318040602020103180406010301031804030601010318040305020103180403040301031804030304010318040302050103100c0603010103100c0602020103100c0601030103100c0306010103100c0305020103100c03040301030c0c0c01010103100c0302050103100c03010601061004060306010310040c0501010310040c0402010310040c030301030c0c06060201030c0c06050301030c0c030a0101030c0c06030501030c0c0308030103080c0c05010103080c0c04020103080c0c03030103080c0c02040103080418010101030c040c080201030c0c03010a0103060c0c06020103060c0c05030103060c0c04040103060418030101030604180202010306041801030103040c0c08020103080c0603090103030c0c0a01010304041805010103030c0c0803010304041803030103020c0c0a02010303041805020103010c0c0c01010303041803040103010c0c0a03010302041805030103010418080101030204180305010301041806030103010418050401030104180405010301041803060103010c031402010301041801080103020c06080a010303040c0f040103010c060a090103030c060110010301040c1401010302040c0f050103010c030c0a01030604030f0a0103010c030a0c010301040c0f06010302040c0a0a0103010c060112010301040618030103020c0301140103010c030412010302040c050f0103010c0302140103060403051401030104031806010301040c05100803010403010101030104060f0c0103010403140a0506010403010106030304030101040602040301010503040403010103060304030101040601040302010206040403010103030604030101030602040301020206030403020102060304030102010308040301010106040403010202030604030102010602040601010106030403020201060304030103010306040303010103060403020201030604030103010304040602010103040406010201060104030303010303040603010103030406020201030304060103010302040604010103020406030201030204060203010301040605010103010406040201030104060303010301040308010103010406010501030104030603010301040305040103010403040501030104030306011802040c0805010301040301080118060403080a0501030c023c01011801040c08060501030c013c020218020406080a05010604063c020103010403010105010c04081e180118040403080c05050304031e0a05020604013c0605010604033c0505020304063c0405010304083c030118010406080c05040c04040f2805020304043c0605010304063c05040c10090c0f1005010c04021e1e0118010403080f05020c04060f2805020304013c0905010304033c080403101218031005010304023c090501030c0c0f2405010304013c0a0503030c060f280501030c031e1e050503040c0f2805010604081e1e0a010304060f2d050206040c0f280501030c080f280a020304020f30010c100c03181005050304011e240503030c010f2d0103101218061005020604011e240502030c020f2d05010304100f2805010604021e240501030c030f2d01061009180c1005010604080f2d3003030110030a0106101203181005020604040f30011803243008300103100c180c1005030304060f3012080809180809040310090c1810091801091808090118102403283005010304011e2805010304080f30 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_2640 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=2766+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 2766 5040 0x090203241801090901042418010909020c2404031209020224180209090103241802090a050304030f1e09010c240404120901022418030909010c24020612090204240c0c0905050304081e0f09010624080f0909010324100a09090206240214090901082408041209020824030812090106240314090902042404140909010124100c09090102240c0f0905050304031e140901032410011209010324061409090201241002120901022410021205050304080f1e0418010103080109010124100312031802010308010318010203080102180301030801021802020308010118040103080101180302030801011802030308010118010403080101180301030802011802020308020118010106080109010124040f120118020103080301180102030803020c3002010310020c300102031001180101030804010c300301031008010304010301010c300103031006030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050104060c01030101030c04030302010103040103080103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f03080301040301010101030406030a01010304010c0605060104030101060303040301010406020403010105030404030101030603040301010406010403020102060404030101030306040301010306020403010202060304030201020603040301020103080403010101060404030102020306040301020106020406010101060304030202010603040301030103060403030101030604030202010306040301030103040406020101030404060102010601040303030103030406030101030304060202010303040601030103020406040101030204060302010302040602030103010406050101030104060402010301040603030103010403080101030104060105010301040306030103010403050401030104030405010301040303060c030404030101010301040301080305030c06030a060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c060201010103040103010103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c0603020103010c0602030103010c0601040103010c0306020103010c0305030103010c0304040103010c0303050103010c030206010302040c0303010301040c0601010301040c0502010301040c0403010301040c0304010301040c0205010301040c010601030104060c010103030406030801030104060a0301030104030f01010301040608050103020406030901030104030c040103010406050801030104030a060103010406030a010301040308080103010406010c _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_2880 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=3006+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 3006 5040 0x01010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06010f040c0601030101030403060a0101030404030c01031804060202010318040601030101030401060c01031804030502010318040304030101030401030f010318040302050103100c0603010103100c0602020103100c0601030103100c0306010103100c0305020103100c03040301030c0c0c01010103100c0302050103100c03010601061004060306010310040c0501010310040c0402010310040c030301030c0c06060201030c0c06050301030c0c030a0101030c0c06030501030c0c0308030103080c0c05010103080c0c04020103080c0c03030103080c0c02040103080418010101030c040c080201030c0c03010a0103060c0c06020103060c0c05030103060c0c04040103060418030101030604180202010306041801030103040c0c08020103080c0603090103030c0c0a01010304041805010103030c0c0803010304041803030103020c0c0a02010303041805020103010c0c0c01010303041803040103010c0c0a0301030204180503010301041808010a0302040305010103010418060301030104180504010301041804050a0301040305020103010c0314020103010418010805060404030501010303040c0f040103010c060a090103030c06011005060304030502010302040c0f0505060104060501050306040305020506020403050305030404060501010302040c0a0a0103010c06011205060104030504050303040605020103010c030412050304040305040103010c0302140101030401030105030204030a0105030304030505010304040604140503010406050405030104030a020503020403050601030104060c0f020302040601180103020406061401030104030f0f0203010406021804080c0403180101030104030c120203010403051801030104030a14010301040603183c0f04040c050503080c04031802010301040306180308060c0218010a140c04040f0502080c04041802050f020c060a0a01080c040618010a14060c020f050208060c021802050f04040c0a0a0108060c041801050f0804030a0f0108060c031802050f0124303c2d0108060c02180305140c0c010f050108060c011804120630240603090108030c061802140f032406285a0208030c021805050f030403140a0108030c0418040f0a0c04040f0a0108030c0318050a0a0c0c060f050108030c0218060f0a060c020f0a0208060404180804080301011801010803040c1804050f0304030a1403080302011801030803010218010103010403010101080601011801020803020218010208030103180101080304011801010803030218010108030203180101080301041801010803020218020108030103180201080302011803010803010218030108030404180c010803010118040f050c04040f0f091801240401090a050c0c060f0a0a0f0304031e050108030401180f0a0a0c04040f0f05050324010f05050a0c0c060f0a05140304031e050a0a060c020f0f050f0c04040f0f0914032404030905050c0c100f0505140304080f0f050f060c020f0f0a050c04041e0505051804020f0f050a0c0c010f0f0a0a0304081e05050a060c0c0f0a05050c04180f050902182403010909021824020209050f0304081e05050a060c021e05090118240302090901182402030905050c0c011e050a0a0304031e0a090610240305090a050c04040f14090f032404080905050c0c060f0f050f0304031e0a0a05060c020f14050a0c04040f1409031024080309090c0124100109050f0304080f14050a060c020f14090110240c01090903102403080905050c0c010f140a050304081e0a0505060c0c0f0f05050c04041e0a09021024020a0909050c24010c09050a0304081e0a0505060c021e0a09040c24020c0909011024010c0909010c240c05090a050304031e0f09020c24060a09090210240201120902082410040909040c24040112050a0304031e0f090110240202120901082410050909030c2404021209010c24020f09 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_3120 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=3246+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 3246 5040 0x010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c060302080103040103010103010c06010406030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050a1403040103010c0f06040103010101030401030810050c040103010618030401030101030104030101091403040103020c0f0304040301051803040203010a0f0604030301031806040103010a0f060402030204180304030301060f0c0401030102180604020301090f060403030202180604010302050f0c0402030101140c040103010318030401060101180604020302040f0c040303010118060401030302180304020601011803040603010218030401060202140604060301011803040306010114030c02030101180304020602010818040103010118030401060301140604060302010f0c04060301010c0c0c0103010114060403060201061804030301010f060c0403010106180402030201051804040301080301040301010105180403030201051804010601050601040301010603030403010104060204030101050304040301010306030403010104060104030201020604040301010303060403010103060204030102020603040302010206030403010201030804030101010604040301020203060403010201060204060101010603040302020106030403010301030604030301010306040302020103060403010301030404060201010304040601020106010403030301030304060301010303040602020103030406010301030204060401010302040603020103020406020301030104060501010301040604020103010406030301030104030801010301040601050103010403060301030104030504010301040304050103010403030601020c0c010608010301040301080101060c10030301010c0c02060801010c0c03030a01010c0c01060901010c04080f010101060c0c060401010c0c01030c0101060c080c02010106041803030101030c10060301020604100c010101030c0c0c010101030c1003060101060c0806080101060c030f0401010604100c020101030c080f02010103041806030101060c010f060101030c080c05010103041803060101060410060801020304100c04010106040c0c0601010304100f0201010c040206100101060c03031001010304100c050101030c020f080101030c030c0a0101030c010f0901010304081801010103040c0f060101030c010c0c01020304011e01010103040618030101030c04031201010304021e010101030401030101010304011e0201010304080f0a010103040318060102060403061401010604020c1001010304060f0c0101030401180801020304040c1001010304060c0f0102030406061401020304010f1001010304030f0f030103040106180f01030401030101010304030c1201030c0430010f0c040304010301010103040603180a0603040103010c010604010301080803040103010a030604010301060a030401030108050604010301040c03040103010903060402030105080604010301010f0304010301030a060401030108030604030301010c060401030106010c04010301020a060402030104030c04010301020a060401030202050c0401030101060c0401030103030c04020301010a060402030201050c04020301010a060401030301050c0401030201040c0403030102030c0402030201040c0402030201030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c040301 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_3360 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=3486+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 3486 5040 0x0f1e0804030505020f0c04030105060f0404060205040f0804030305050f0604030405030f0804060105010f0c04030205030f030c030105030f0804030405020f040c03010508010304010301030f06040603050603030401030105040304010301040503040103010306030401030105010604010301010803040103010303060401030102040604010301010506040103010206030401030202030604020301010406040203010203060401030201040604010302010306040303010106030401030301030604020302010206040403010103060401030301020604030302010206040106010102060402030301010604040302010106040206010101060403030301010604010602010103040803010103030401060301010604010305010203040403040101030406030301010304040602010203040106040101030403060301010304040305010103040206040101030403030601010304010605051e0804030f050103182401031001010304010308050f18040c0505051e020c06050a051e0804030a0a0f0f010c0c0a050f0f0204180505051e04040c050a0a0f0c0c06050a051e080403050f050f100c0c050501020c24100f020f0f04040c0f050f0f020c060a0a051e03040314050a0f060c0c0a05050f01240305050f0f04040c0a0a0f180104030801051e0304030f0a0a0f060c0c050a01030c24011e010f0f04040c050f01010c240818020c18040403080101010c2410060c050f0c0418050501010624180c040a180604030801051e03040305140c1801040608010a0f0204180a0508180804030801050f0c0c060a0a091806040308020a0f010c0c0a0a010103040103010a0f04040c14050a1802040608020a0f080403140a04180c0403080101010624081e02081804040608020a0f020c060a0f05180804060801050f060c0c0a0a03180c040308020a0f04040c0a0f0418040c0308010a0f0304031e05041808040608020101060c300c0401180c0406080101010324081e050318040c030802050f010c0c14050318020c0608010101060c30060a0118060c030802050f0804031e050118040c060801050f0204180a0a0218020c060802050f020c06140a0118030c060802050f010c0c0a0f0118040c030804050f04040c140a0118020c060803050f080403140f0118030c030805010306043006100118010c060804050f020c060a140118020c03080601010304301803011803040c0804050f04040c0a14021801040c0805050f0304031e0a011802040c08050101060430061206050304020305020a03040103050405060401030501010324010c1e05050304030305010a03040203050103010403010101080601011801040503040403050208030103180102050604030305040503040106050108030203180101080301041801010506040403050305030402060502050304060305010506040106050102030c033c03020503040306050118010403080f0101030c043c030102030c013c0501050304040605010203040c3c020101030c023c050205030401030a0101030c013c0602010c0c020f28010103040c3c030105030402030a01030c040c0c2801010c0c030f2801010604043c0801020604013c0a01010604033c0901020304063c0801010604023c0a0101030c1803280101060c041e1e01020304043c0a01010304063c090101030c100f2402010304023c0c01020304023c0c0101060c04182401020c0401182801010304033c0c0102030c06182401010c0402182801010304180f240101030c10062d01060304061828010106040c18240101030c1003300103060406182801010c04030f300101030c011e24010403040818280101030418062d0101060c010f3001010604081828010103041803300102030c030f3001020604011e28010106040c0c300101030c040f3001010604021e2801010c0403033c0104030c01033c01020304041e280101060403182d0101060c01033c0203060403063c010103040c0f300102030c03033c0f0301040301010101030406182d0101030c04033c0c060104030101010203040218300101030c01063c0c0304040301010a0603040301010c3c0204030201060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_3600 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=3726+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 3726 5040 0x0a1e0304030f0503180c04030802140a0c04040f050418040c0308011e1802030c08050f010304010301140a060c020f0501180c040608010c0403040103010318040c0308020a0603040103010c010604010301080803040103010a030604010301060a030401030108050604010301040c03040103010903060402030105080604010301010f0304010301030a060401030108030604030301010c060401030106010c04010301020a060402030104030c04010301020a060401030202050c0401030101060c0401030103030c04020301010a060402030201050c04020301010a060401030301050c0401030201040c0403030102030c0402030201040c0402030201030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c04040302010301040301010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f03080301040301010101030406030a01010304010c0605060104030101060303040301010406020403010105030404030101030603040301010406010403020102060404030101030306040301010306020403010202060304030201020603040301020103080403010101060404030102020306040301020106020406010101060304030202010603040301030103060403030101030604030202010306040301030103040406020101030404060102010601040303030103030406030101030304060202010303040601030103020406040101030204060302010302040602030103010406050101030104060402010301040603030103010403080101030104060105010301040306030103010403050401030104030405010301040303060c030404030101010301040301080501030c040f02060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c0603020103010c0602030103010c0601040103010c0306020103010c0305030103010c0304040103010c0303050103010c030206010302040c0303010301040c0601010301040c0502010301040c0403010301040c0304010301040c0205010301040c010601030104060c010103030406030801030104060a0301030104030f01010301040608050103020406030901030104030c040103010406050801030104030a060103010406030a010301040308080103010406010c0103010403060a01281804010c020103010403040c01281804030606011430040603020103010403010f01281804030309100103021003010218010103082d010f300c040301100103011003020118010203082d010f300c010601010f300c020303011e180c0c0302010f300c010304020f3004080601010f30040c030101280c0c030f01011e180c080603010c300c060302010c300c040601010f3004080602010c300c030602010c300c040304010c300c020603010a300c080302010a300c060601010c300c0203060c0f0204030105010a300c060304010a300c0406030c0f01040302050a0f0404030105010a3004100302010a300c0206050a0f0304030205080f0604030105090f04040302050a0f01040601050108300c060306060f08040301050a0f0104030405080f0304060105090f01040602050103300c100301050f0804030205060f0604030305 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_3840 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=3966+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 3966 5040 0x02030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050103040c0c08020103080c06030901010304010308010304041805010103030c0c0803010304041803030103020c0c0a02010303041805020103010c0c0c01010303041803040103010c0c0a03010302041805030103010418080101030204180305010301041806030103010418050401030104180405010301041803060103010c031402010301041801080103020c06080a010303040c0f040103010c060a090103030c060110010301040c1401010302040c0f050103010c030c0a01030604030f0a0103010c030a0c010301040c0f06010302040c0a0a0103010c060112010301040618030103020c0301140103010c030412010302040c050f0103010c0302140101030401030101030104031806010301040c05100803010403010101030104060f0c0103010403140a05060104030101060303040301010406020403010105030404030101030603040301010406010403020102060404030101030306040301010306020403010202060304030201020603040301020103080403010101060404030102020306040301020106020406010101060304030202010603040301030103060403030101030604030202010306040301030103040406020101030404060102010601040303030103030406030101030304060202010303040601030103020406040101030204060302010302040602030103010406050101030104060402010301040603030103010403080101030104060105010301040306030103010403050401030104030405010301040303060108030c02180601030104030108020806040418080f0a0304080f05010803040c18040a0a0c04040f050208060402180a0508060308181e010806040418090a0a060c020f050108060403180a01080c0306181e0108030408180805140304080f050108060401180c060806030118240108030406180a050a0c0c010f050a0f0304030f0a0208030908181e0108030404180c02080c010118240408060402182405140304030f0a01080c0201182401080c010218240108030401180f0208030110181e0f050304080f0a030806010618240a050c04040f0a0208030902182405050c0c060f050a0a0304080f0a0a05060c020f0a050a0c04040f0a0308060201182801080601081824050f0304080f0a050a060c020f0a010803040818240208060103182805050c0c010f0a0a0a0304030f0f0505060c0c0f05010806010418280108030602182802080301061828050f0304030f0f143c100c0c050f01080302061828050f04040c053c1e3c020c060a140a050304031e05241802240c28120a3c102403050a0f3c18040c14050208030101182d050a0304031e053c0f060c0c140f05050c04040f0f0108030102182d143c0c0c06140a050a0304080f0f0505060c020f0f0f3c062403050f0f3c0324060a0a143c0c0c060f0f0a050304030f140f3c100c0c0f0a0f3c01240314052d1802010308012d18010203080105050304081e050f3c100c0c0a0f2d1801010308020a3c0824060a0a2d1e0c0c06051e053c0c240c0a050f3c100c0c0514053c1024030a0a0a3c082406050f2818060203080105050304031e0a2818040403080128180601030802281802060308012818040106080105050304080f14281802030608012818010406080128180301060802241808040308012818010306080224180606030801241808010608012818010206080324180309030801241808020308032818010106080424180306060801241802090308021e18100203080124180601060803241802060608021e1810010308020f180104030801241802010c0801241801020c08011e180c0306080124180204060804041801010308010c18040403080103180201030801031801020308010218030103080102180202030801011804010308010118030203080101180203030801011801040308010118030103080201180202030802011801010608010101030401030101180201030803011801020308031418180106080104180c0403080101180101030804081804040608021e18020906080505180804060801 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_4080 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=4206+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 4206 5040 0x0103010403060a0108060c0118040103010403040c18030604010301140a03040103010103010403010f120c03040103010108030c041804180206040103020f0f030401030114060604020301180106040203020f0c060401030114010c040103010a1403040103010c0f0604010301100a060401030210050c040103010618030401030101030104030101091403040103020c0f0304040301051803040203010a0f0604030301031806040103010a0f060402030204180304030301060f0c0401030102180604020301090f060403030202180604010302050f0c0402030101140c040103010318030401060101180604020302040f0c040303010118060401030302180304020601011803040603010218030401060202140604060301011803040306010114030c02030101180304020602010818040103010118030401060301140604060302010f0c04060301010c0c0c0103010114060403060201061804030301010f060c0403010106180402030201051804040301010618040103030105180403030201051804010601010518040203030104180404030201031804060301010418040303030104180401060201031804030601010318040403030102180406030201011804080301010318040106030102180403060201021804040304010118040603030101180404060201021804010604010118040306030101180404030501011804020604010118040303060101180401060501050c0410030101040c0c0603040101180401030801030c0c06060201010c0c0c030101040c0410030201030c0c06030501020c0c08030401020c0c06060301010c0c08060201020c0c020c0101020c0c06030601010c0c08030501010c0c030c0101020c0c03060601010c0c020c0201030c0c01030a01010c0410060201020c0c01060801020c0c02030a0101060c10030301010c0c02060801010c0c03030a01010c0c01060901010c04080f010101060c0c060401010c0c01030c0101060c080c02010106041803030101030c10060301020604100c010101030c0c0c010101030c1003060101060c0806080101060c030f0401010604100c020101030c080f02010103041806030101060c010f060101030c080c05010103041803060101060410060801020304100c04010106040c0c0601010304100f0201010c040206100101060c03031001010304100c050101030c020f080101030c030c0a0101030c010f0901010304081801010103040c0f060101030c010c0c01020304011e01010103040618030101030c04031201010304021e0101010604030f0c01010304011e0201010304080f0a010103040318060102060403061401010604020c1001010304060f0c0101030401180801020304040c1001010304060c0f0102030406061401020304010f1001010304030f0f0301030401061801010304020f1001010304030c1201180c04060801020103040206180101030406031801010304010c140318020c060801010103040306180118060c03080205030204300a0c0118040c060801050306041828020218020c0608020503020c181e080118030c0608020503040c1814100118040c030804180603040301010118020c060803140c010403010118030604030101180602040301020118010c060804120c0304030101100203011003011806010403010310010302100301100f0104030201100f0104030102100103011003020f0f0204030102081801040301010c0f06040301010f0f01040302020f0f0104030103061803040301010a0f0804030101021e010403010101030104030101011e02040301010518030403020103180604030101011e0104030201011e010403010205180204030202011808040301010218060403020102180604030102031804040302020218040406010103180204060201011806040303010118060403020201180604030103011804040602010118040406010202180204060202010f1004030201010f1004030102011803040601030118020406040101180204060302011802040602030118010406050101180104060402010c0c0c030101010c1004060201010c1004060102010f060c060101010618040303010106180403020201061804030103010c1004030204010c1004030105010c080c060201010c080c060102010f040c0601030801030401030101031804060301060303040103010504030401030104050304010301030603040103010501060401030101080304010301030306040103010204060401030101050604010301020603040103020203060402030101040604020301 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_4320 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=4446+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 4446 5040 0x010103040303060101030401060505030804030a09050302040c0f01010103040103080503010c06050a0503010c030a08050301040c0f02050302040c0a06050303040c050a0503020406140205030304060f060503030403140405030404030f08050301040614030503060403051005030204031405050301040c050c01030c2410060a05030104060f080503010403140605030204030f0a01010c24100c060503040403051201030c24011e0105050304080f1e05030204030a0f01010624180f0101010c2410060c0503010406051205030104030a100503020403051401010c24021e020104032418060a01010c24011e0301020c240118080101062418060a01020324180c0601010c2402180801010324180f0401010c24011809010203241018020803010403010101010624100f0901010624081e02050601040301010603030403010104060204030101050304040301010306030403010104060104030201020604040301010303060403010103060204030102020603040302010206030403010201030804030101010604040301020203060403010201060204060101010603040302020106030403010301030604030301010306040302020103060403010301030404060201010304040601020106010403030301030304060301010303040602020103030406010301030204060401010302040603020103020406020301030104060501010301040604020103010406030301030104030801010301040601050103010403060301030104030504010301040304050103010403030602030c040203020103010403010801030c040403010104060c01030101030c0403030201030c040106010103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c04030101010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06050f020c060f050101030403060a0101030404030c01010304033c0c050f04040c0f050101030401060c050f0804030f0a0101030c10062d0101030401030f050f04040c0a0a050f020c06050f050f0804030a0f01010c04030f300101030c011e24050f04040c050f0a1e020c060505050f080403051401010604081828010103041803300a1e04040c05050f0f0c0c060505050f030403140a140f010c0c050501010604021e2801010c0403033c140f020c060a05050f0304030f0f0101060403182d0101060c01033c140f04040c0a05140f020c06050a050f0304030a140f0301040301010101030406182d140f04040c050a0c0601040301010a1e0304030a0a051e010c0c05050c0304040301010a060304030101051e020c060a05060c01040301010a030604030101050c0204030101030f0104030101040c0304030101020f0204030101030c0404030101010f0304030101020f0104030201020f0104030102010c0604030101010f0204030102020c0404030102010f0104030301010f0104030202010f010403010301060c04030101010c0404030202010c0404030103010c0204060201010c0204060102010c0304030203010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c060201010103040103010103040c0302030103020c0603010103020c0602020103020c0601030103010c0604010103010c0603020103010c0602030103010c0601040103010c0306020103010c0305030103010c0304040103010c0303050103010c030206010302040c0303010301040c0601010301040c0502010301040c0403010301040c0304010301040c0205010301040c010601030104060c010103030406030801030104060a0301030104030f01010301040608050103020406030901030104030c040103010406050801030104030a060103010406030a010301040308080103010406010c _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_4560 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=4686+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 4686 5040 0x01010c040206020101060c0303020101060c0106010101060c0203030103030c0106020101060c0103040102030c0403030101030c0603020101030c0406010102030c0106030101030c0306020101030c0403040101030c0206030101030c0303050101030c0106040101030c020306010103040c06010102060403060601010604020c02010103040c030401010604010c0301020304040c0201010304060c01010106040403090101030408060501010304030f0101010304040c0301010304020f0201010304030c0401010304010f0301010304020c050101030406030a01010304010c06010518040203030101030403060a0101030404030c01041804030303010418040106020101030401060c01031804040303010218040603020101030401030f010318040106030102180403060201021804040304010118040603030101180404060201021804010604010118040306030101180404030501011804020604010118040303060101180401060501050c0410030101040c0c0603040101180401030801030c0c06060201010c0c0c030101040c0410030201030c0c06030501020c0c08030401020c0c06060301010c0c08060201020c0c020c0101020c0c06030601010c0c08030501010c0c030c0101020c0c03060601010c0c020c0201030c0c01030a01010c0410060201020c0c01060801020c0c02030a0101060c10030301010c0c02060801010c0c03030a01010c0c01060901010c04080f010101060c0c060401010c0c01030c0101060c080c02010106041803030101030c10060301020604100c010101030c0c0c010101030c1003060101060c0806080a03020403050101010604100c020101030c080f02010103041806030a0301040305020101030c080c05010103041803060506040403050101020304100c04010106040c0c0601010304100f02050603040305020101060c0303100506010406050105030604030502050602040305030503040406050101010304081801010103040c0f060506010403050405030304060502010103040618030503040403050401010304021e010101030401030105030204030a0105030304030505010103040318060503010406050405030104030a02050302040305060101030401180801020304040c1001010304060c0f0102030406061401020304010f1001010304030f0f0301030401061801010304020f1001010304030c1203080c04041801020103040206180101030406031801010304010c140308060c0218010101030403061802080c040418020f0a0c0c010f0501080c040618010a14060c020f050208060c0218020a0a1804020f050108060c0418010a0a0304080f0a0108060c031802050a0c04040f0a0108060c02180305140c0c010f050108060c011804050a060c020f0a0108030c061802011430040603020208030c0218050a0a0304030f0f0108030c0418040f0a0c04040f0a0108030c0318050a0a0c0c060f050108030c0218060f0a060c020f0a02080604041808011e180c0c0302010803040c18040a050304031e050208060402180a14060304030501010301040301010a0a0c0c010f0a140306040305010f0c020403050101080304081808050a1804020f0a0108060401180c0f0c0104030502140303040605010f0608040305010a0f0404030501010a300c06030414030204060502010c30040c03040a0f0304030502010a30041003020a0f01040605010a0c06040305020a0f02040305030a0c04040605010f03030c030501050a0c0c060f0a0a031004030501050c0c04030501050f08040305020a0c0404030504050f06040605010a0c0204060503050f010c0305010a0c03040305050a03080c030501050c040c030501050f0604030504050c0804060502050f0404060503050c030c0305020101300c10030305061004030503050f030406050408010304010301050f0404030506060303040103010504030401030104050304010301030603040103010501060401030101080304010301030306040103010204060401030101050604010301020603040103020203060402030101040604020301020306040103020104060401030201030604030301010603040103030103060402030201020604040301010306040103030102060403030201020604010601010206040203030101060404030201010604020601010106040303030101060401060201010304080301010303040106030101060401030501020304040304010103040603030101030404060201020304010604010103040306030101030404030501010304020604 _ j q
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem seven_tail_4800 (j : Fin 240) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=4926+j.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  apply seven_packet 240 4926 5040 0x010c0104060301010c01040602020106040c03010101030c04060101010608040601020106030c03020101030c0403040101030c040303020103060c0302010103060c0301020106020c0301030103040c0601010106010c0303020106010c0302030103030c0602010103030c0601020103040c0302030103020c060301080301040301010103020c0601030103010c0604010506010403010106030304030101040602040301010503040403010103060304030101040601040302010206040403010103030604030101030602040301020206030403020102060304030102010308040301010106040403010202030604030102010602040601010106030403020201060304030103010306040303010103060403020201030604030103010304040602010103040406010201060104030303010303040603010103030406020201030304060103010302040604010103020406030201030204060203010301040605010103010406040201030104060303010301040308010103010406010501030104030603010301040305040103010403040501030104030306100301063005050103010403010810030103300c011003010430080410030103300a0310030102300c021003010330080510030102300a04010301040301011003010230080610030101300a0510030102300608100301023005091003010230040a100301013006091003010130050a120a08240102091003010130030c120c0424030209091803240201090918032401020909140824010109091802240202090918012404010909180124030209091406240301090914062402020909140624010309090f0c24020109090c10240101090914042404020909140324060109091404240204090914032404030909140224060209090a1024030109090a102402020909041824010109090c0c24040209090c0c2403030909031824020109090318240102090908102404020909021824030109090218240202090902182401030909011824040109090118240302090901182402030909011824010409090510240801090906102403050909051024060309090f03240408090904102408020909051024030609090410240604090905102401080909031024080309090c012410010909031024060509090a0324100109090110240c0109090310240308090902102406060909031024010a090901102408050909050c24030a0909021024020a0909050c24010c0909010c2410010909011024030a0909040c24020c0909011024010c0909010c240c050909030c24030c0909020c24060a09090210240201120902082410040909040c2404011209011024030112090110240202120901082410050909030c2404021209010c24020f09090203241801090901042418010909020c2404031209020224180209090103241802090902042410080909010c240404120901022418030909010c24020612090204240c0c090901012418040909010624080f0909010324100a09090206240214090901082408041209020824030812090106240314090902042404140909010124100c09090102240c0f090901062408061209010324100112090103240614090902012410021209010224100212090103240c051209010124081409090101241003120901022403180909020324040c120901012404180909020124080a1209010224080a1209010424010f1209010224060c1209010324020f1209020124030f1209010224030f120608300201031001010304010301040a3002010310040a3001020310020c3002010310020c3001020310030a3002020310010c300301031008010304010301010c300103031006030304010301050403040103010405030401030103060304010301050106040103010108030401030103030604010301020406040103010105060401030102060304010302020306040203010104060402030102030604010302010406040103020103060403030101060304010303010306040203020102060404030101030604010303010206040303020102060401060101020604020303010106040403020101060402060101010604030303010106040106020101030408030101030304010603010106040103050102030404030401010304060303010103040406020102030401060401010304030603010103040403050101030402060401010304030306010103040106050104060c01030101030c04030302010103040103080103060c02030101020c0404030201010c040603010102060c03030101020c0401060201010c040306010101060c040301 _ j q
  decide +kernel

set_option maxHeartbeats 2500000 in
private theorem seven_tail (i : Fin 5040) (q : ℕ) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=126+i.val+5040*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  by_cases h : i.val < 240
  · let r : Fin 240 := ⟨i.val-0,by omega⟩
    
    exact seven_tail_0 r q
  by_cases h : i.val < 480
  · let r : Fin 240 := ⟨i.val-240,by omega⟩
    rw [show 126+i.val=366+r.val by dsimp [r];omega]
    exact seven_tail_240 r q
  by_cases h : i.val < 720
  · let r : Fin 240 := ⟨i.val-480,by omega⟩
    rw [show 126+i.val=606+r.val by dsimp [r];omega]
    exact seven_tail_480 r q
  by_cases h : i.val < 960
  · let r : Fin 240 := ⟨i.val-720,by omega⟩
    rw [show 126+i.val=846+r.val by dsimp [r];omega]
    exact seven_tail_720 r q
  by_cases h : i.val < 1200
  · let r : Fin 240 := ⟨i.val-960,by omega⟩
    rw [show 126+i.val=1086+r.val by dsimp [r];omega]
    exact seven_tail_960 r q
  by_cases h : i.val < 1440
  · let r : Fin 240 := ⟨i.val-1200,by omega⟩
    rw [show 126+i.val=1326+r.val by dsimp [r];omega]
    exact seven_tail_1200 r q
  by_cases h : i.val < 1680
  · let r : Fin 240 := ⟨i.val-1440,by omega⟩
    rw [show 126+i.val=1566+r.val by dsimp [r];omega]
    exact seven_tail_1440 r q
  by_cases h : i.val < 1920
  · let r : Fin 240 := ⟨i.val-1680,by omega⟩
    rw [show 126+i.val=1806+r.val by dsimp [r];omega]
    exact seven_tail_1680 r q
  by_cases h : i.val < 2160
  · let r : Fin 240 := ⟨i.val-1920,by omega⟩
    rw [show 126+i.val=2046+r.val by dsimp [r];omega]
    exact seven_tail_1920 r q
  by_cases h : i.val < 2400
  · let r : Fin 240 := ⟨i.val-2160,by omega⟩
    rw [show 126+i.val=2286+r.val by dsimp [r];omega]
    exact seven_tail_2160 r q
  by_cases h : i.val < 2640
  · let r : Fin 240 := ⟨i.val-2400,by omega⟩
    rw [show 126+i.val=2526+r.val by dsimp [r];omega]
    exact seven_tail_2400 r q
  by_cases h : i.val < 2880
  · let r : Fin 240 := ⟨i.val-2640,by omega⟩
    rw [show 126+i.val=2766+r.val by dsimp [r];omega]
    exact seven_tail_2640 r q
  by_cases h : i.val < 3120
  · let r : Fin 240 := ⟨i.val-2880,by omega⟩
    rw [show 126+i.val=3006+r.val by dsimp [r];omega]
    exact seven_tail_2880 r q
  by_cases h : i.val < 3360
  · let r : Fin 240 := ⟨i.val-3120,by omega⟩
    rw [show 126+i.val=3246+r.val by dsimp [r];omega]
    exact seven_tail_3120 r q
  by_cases h : i.val < 3600
  · let r : Fin 240 := ⟨i.val-3360,by omega⟩
    rw [show 126+i.val=3486+r.val by dsimp [r];omega]
    exact seven_tail_3360 r q
  by_cases h : i.val < 3840
  · let r : Fin 240 := ⟨i.val-3600,by omega⟩
    rw [show 126+i.val=3726+r.val by dsimp [r];omega]
    exact seven_tail_3600 r q
  by_cases h : i.val < 4080
  · let r : Fin 240 := ⟨i.val-3840,by omega⟩
    rw [show 126+i.val=3966+r.val by dsimp [r];omega]
    exact seven_tail_3840 r q
  by_cases h : i.val < 4320
  · let r : Fin 240 := ⟨i.val-4080,by omega⟩
    rw [show 126+i.val=4206+r.val by dsimp [r];omega]
    exact seven_tail_4080 r q
  by_cases h : i.val < 4560
  · let r : Fin 240 := ⟨i.val-4320,by omega⟩
    rw [show 126+i.val=4446+r.val by dsimp [r];omega]
    exact seven_tail_4320 r q
  by_cases h : i.val < 4800
  · let r : Fin 240 := ⟨i.val-4560,by omega⟩
    rw [show 126+i.val=4686+r.val by dsimp [r];omega]
    exact seven_tail_4560 r q
  by_cases h : i.val < 5040
  · let r : Fin 240 := ⟨i.val-4800,by omega⟩
    rw [show 126+i.val=4926+r.val by dsimp [r];omega]
    exact seven_tail_4800 r q
  omega

theorem representation_seven {n : ℕ} (hn : 126 ≤ n) :
    ∃ y : Fin 7 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=n ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 7,(s+j) := by
  let i : Fin 5040 := ⟨(n-126)%5040,Nat.mod_lt _ (by decide)⟩
  let q := (n-126)/5040
  rw [show n=126+i.val+5040*q by dsimp [i,q];omega]
  exact seven_tail i q

private theorem eight_max_div {p r t : ℕ} (ht : 0<t) (hp : p.Prime) (hr : p^r≤8)
    (i : Fin 8) (hm : ∀ j : Fin 8,
      (t+j.val).factorization p ≤ (t+i.val).factorization p) : p^r ∣ t+i.val := by
  let m := p^r
  have hmp : 0 < m := pow_pos hp.pos r
  have hm8 : m ≤ 8 := hr
  let j : Fin 8 := ⟨m-1-(t-1)%m,by omega⟩
  have hj : p^r ∣ t+j.val := by
    refine ⟨(t-1)/m+1,?_⟩
    change t+(m-1-(t-1)%m)=m*((t-1)/m+1)
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (t-1) m
    have := Nat.mod_lt (t-1) hmp
    omega
  exact (hp.pow_dvd_iff_le_factorization (by omega : t+i.val≠0)).mpr
    (le_trans ((hp.pow_dvd_iff_le_factorization (by omega : t+j.val≠0)).mp hj) (hm j))

private theorem eight_max {p r t d k : ℕ} (ht : 0<t) (hp : p.Prime) (hr : p^r≤8)
    (kpos : 0 < k) (hkp : ¬ p ∣ k) (a : Fin 8 → ℕ) (ha : ∀ i, 0 < a i)
    (hc : ∀ i : Fin 8, Nat.gcd (p^r) d ∣ t+i.val →
       i.val.factorial * (7-i.val).factorial ∣ k*a i) (q : ℕ) :
    ∃ i : Fin 8, (∀ j : Fin 8, (t+d*q+j.val).factorization p ≤
       (t+d*q+i.val).factorization p) ∧
       (i.val.factorial * (8-1-i.val).factorial).factorization p ≤ (a i).factorization p := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 8 => (t+d*q+j.val).factorization p) Finset.univ_nonempty
  have H (j : Fin 8) := hm j (Finset.mem_univ _)
  have he := eight_max_div (t:=t+d*q) (by omega) hp hr i H
  have hd : Nat.gcd (p^r) d ∣ t+i.val := by
    have h := Nat.dvd_sub ((Nat.gcd_dvd_left _ d).trans he)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (p^r) d) q)
    rwa [show t+d*q+i.val-d*q=t+i.val by omega] at h
  have h1 := (Nat.factorization_le_iff_dvd
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    (Nat.mul_pos kpos (ha i)).ne').mpr (hc i hd)
  have h2 := h1 p
  rw [Nat.factorization_mul kpos.ne' (ha i).ne',Finsupp.add_apply,
     Nat.factorization_eq_zero_of_not_dvd hkp,zero_add] at h2
  exact ⟨i,H,h2⟩

private theorem eight_primes {t d : ℕ} (ht : 0<t)
    (a : Fin 8 → ℕ)
    (ha : ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
      0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
        (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
        (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
        (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i))
    (q : ℕ) (p : ℕ) (hp : p.Prime) (hl : p<8) :
    ∃ i : Fin 8, (∀ j : Fin 8, (t+d*q+j.val).factorization p ≤
       (t+d*q+i.val).factorization p) ∧
       (i.val.factorial * (8-1-i.val).factorial).factorization p ≤ (a i).factorization p := by
  have hr : p=2 ∨ p=3 ∨ p=5 ∨ p=7 :=
    (show ∀ j : Fin 8, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 by decide) ⟨p,hl⟩ hp
  rcases hr with rfl|rfl|rfl|rfl
  · exact eight_max (r:=3) (k:=315) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.1) q
  · exact eight_max (r:=1) (k:=560) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.2.1) q
  · exact eight_max (r:=1) (k:=1008) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.2.2.1) q
  · exact eight_max (r:=1) (k:=720) ht hp (by decide) (by decide) (by decide)
      a (fun i => (ha i).1) (fun i => (ha i).2.2.2.2.2) q

/-- Reversing the eight multipliers replaces the start by u*d-t-7,
and replaces the represented value N by u*R-N. -/
private theorem eight_at {N R t d u : ℕ} (a : Fin 8 → ℕ)
    (ht : 0<t) (ht' : t+7<u*d) (hn : N ≤ u*R)
    (hR : d*(a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7)=R)
    (hs : t*(a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7)+(a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7)=N)
    (ha : ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
      0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
        (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
        (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
        (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i))
    (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=N+R*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=u*R-N+R*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  let w := u*d-t-7
  let b := fun i : Fin 8 => a i.rev
  have hw : w+t+7=u*d := by unfold w;omega
  have hwp : 0 < w := by unfold w;omega
  have hb : ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
      0<b i ∧ b i ∣ D ∧ (Nat.gcd 8 d ∣ w+i.val → D ∣ 315*b i) ∧
        (Nat.gcd 3 d ∣ w+i.val → D ∣ 560*b i) ∧
        (Nat.gcd 5 d ∣ w+i.val → D ∣ 1008*b i) ∧
        (Nat.gcd 7 d ∣ w+i.val → D ∣ 720*b i) := by
    intro i
    have e : i.val.factorial * (7-i.val).factorial =
        i.rev.val.factorial * (7-i.rev.val).factorial := by
      have hi := Fin.rev_add_cast (n:=7) i
      rw [show 7-i.val=i.rev.val by omega, show 7-i.rev.val=i.val by omega, Nat.mul_comm]
    have shift (m : ℕ) (H : Nat.gcd m d ∣ w+i.val) : Nat.gcd m d ∣ t+i.rev.val := by
      have hi := Fin.rev_add_cast (n:=7) i
      have D := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m d) u) H
      rwa [show u*d-(w+i.val)=t+i.rev.val by omega] at D
    dsimp only [b]
    rw [e]
    obtain ⟨H,I,J,K,L,M⟩ := ha i.rev
    exact ⟨H,I,fun h => J (shift 8 h), fun h => K (shift 3 h),
      fun h => L (shift 5 h), fun h => M (shift 7 h)⟩
  have hsum : (∑ i,a i*(t+i.val))=N := by
    rw [←hs]
    simp [Fin.sum_univ_succ]
    ring
  have hstep : d*(∑ i,a i)=R := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using hR
  constructor
  · have rep := multiplier (k:=8) (t:=t+d*q) (by decide) (by omega) a
      (fun i => ⟨(ha i).1,(ha i).2.1⟩) (eight_primes ht a ha q)
    have he : (∑ i, a i*(t+d*q+i.val))=N+R*q := by
      rw [← hR, ← hs]
      simp [Fin.sum_univ_succ]
      ring
    simpa only [he] using rep
  · have rep := multiplier (k:=8) (t:=w+d*q) (by decide) (by omega) b
      (fun i => ⟨(hb i).1,(hb i).2.1⟩) (eight_primes hwp b hb q)
    have revsum : (∑ i,b i*(w+d*q+i.val))=∑ i,a i*(w+d*q+i.rev.val) := by
      simpa [b,Fin.revPerm] using
        (Equiv.sum_comp (@Fin.revPerm 8) (fun i => a i*(w+d*q+i.rev.val)))
    have hh : (∑ i,b i*(w+d*q+i.val))+N = u*R+R*q := by
      rw [revsum, ← hsum, ← Finset.sum_add_distrib]
      calc
        _ = ∑ i,a i*(u*d+d*q) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [←mul_add]
          have hi := Fin.rev_add_cast (n:=7) i
          rw [show w+d*q+i.rev.val+(t+i.val)=u*d+d*q by omega]
        _ = _ := by rw [← Finset.sum_mul, ← hstep]; ring
    have he : (∑ i,b i*(w+d*q+i.val))=u*R-N+R*q := by omega
    simpa only [he] using rep

private theorem eight_small_packet (word : ℕ) (h :
    let valid := fun j : ℕ =>
      let N := 254+j
      let f := word >>> (64*j)
      let a := fun i : Fin 8 => (f >>> (8*i.val))%256
      let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7
      let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7
      let t := (N-b)/A
      let d := 840
      decide (0<t ∧ t+7<1*d ∧ N≤1*(d*A) ∧ t*A+b=N ∧
        ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
              0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
                (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
                (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
                (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i))
    (List.range 360).all valid=true) (i : Fin 360) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=254+i.val ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  let j := i.val
  let N := 254+j
  let f := word >>> (64*j)
  let a := fun i : Fin 8 => (f >>> (8*i.val))%256
  let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7
  let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7
  let t := (N-b)/A
  let d := 840
  have H : 0<t ∧ t+7<1*d ∧ N≤1*(d*A) ∧ t*A+b=N ∧
      ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
            0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
              (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
              (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
              (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i) :=
    of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  obtain ⟨H,I,J,K,L⟩ := H
  exact (eight_at (R:=d*A) (u:=1) a H I J rfl K L 0).1

/-- Most rows cover a whole progression. For the other rows, use two
starts to cover its even and odd parts. The parity on the reflected
side depends on which half of the doubled period contains the start. -/
private theorem eight_split {r : ℕ} (hr : r ≤ 12960)
    (P : ℕ → Prop) (q : ℕ) :
    let N := if r<614 then 12960+r else r
    let u := if r<614 then 2 else 1
    (∀ m : ℕ, P (N+25920*m) ∧ P (1*25920-N+25920*m)) →
    (∀ m : ℕ, P (N+12960+25920*m) ∧ P (u*25920-(N+12960)+25920*m)) →
    P (N+12960*q) ∧ P (12960-r+12960*q) := by
  intro N u h k
  have H := h (q/2)
  have K := k (q/2)
  have move {a b : ℕ} (hh : P a) (e : a=b) : P b := e ▸ hh
  have hq : q%2=0 ∨ q%2=1 := by omega
  by_cases hs : r<614
  · have hn : N=12960+r := by unfold N; rw [if_pos hs]
    have hu : u=2 := by unfold u; rw [if_pos hs]
    rcases hq with he|he
    · exact ⟨move H.1 (by omega),move H.2 (by omega)⟩
    · exact ⟨move K.1 (by omega),move K.2 (by omega)⟩
  · have hn : N=r := by unfold N; rw [if_neg hs]
    have hu : u=1 := by unfold u; rw [if_neg hs]
    rcases hq with he|he
    · exact ⟨move H.1 (by omega),move K.2 (by omega)⟩
    · exact ⟨move K.1 (by omega),move H.2 (by omega)⟩

/- Eight five-bit fields index the divisors of 720. The end fields gain
an extra factor of seven because the period is prime to seven. A first
field of 31 instead points to two records for the doubled period. -/
set_option maxHeartbeats 1500000 in
private theorem eight_packet (len lo word : ℕ) (hl : lo+len≤12961) (h :
    let cert := fun f N u R : ℕ =>
      let a := fun i : Fin 8 =>
        (if i.val=0 ∨ i.val=7 then 7 else 1)*
        ((0xb41683c0b424078168501203c0c02d0a02407818050120400f0300a02408018050100300801 >>> (10*((f >>> (5*i.val))%32)))%1024)
      let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7
      let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7
      let t := (N-b)/A
      let d := R/A
      decide (0<t ∧ t+7<u*d ∧ N≤u*R ∧ d*A=R ∧ t*A+b=N ∧
        ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
              0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
                (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
                (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
                (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i))
    let valid := fun j : ℕ =>
      let r := lo+j
      let N := if r<614 then 12960+r else r
      let u := if r<614 then 2 else 1
      let f := word >>> (40*j)
      let g := word >>> (40*((f%1099511627776)/32))
      if f%32=31 then
        (cert g N 1 25920 && cert (g >>> 40) (N+12960) u 25920)
      else cert f N u 12960
    (List.range len).all valid=true) (i : Fin len) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if lo+i.val<614 then 12960+(lo+i.val) else lo+i.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(lo+i.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  let P := fun n : ℕ => (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=n ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j))
  let cert := fun f N u R : ℕ =>
    let a := fun i : Fin 8 =>
      (if i.val=0 ∨ i.val=7 then 7 else 1)*
      ((0xb41683c0b424078168501203c0c02d0a02407818050120400f0300a02408018050100300801 >>> (10*((f >>> (5*i.val))%32)))%1024)
    let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7
    let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7
    let t := (N-b)/A
    let d := R/A
    decide (0<t ∧ t+7<u*d ∧ N≤u*R ∧ d*A=R ∧ t*A+b=N ∧
      ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
            0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
              (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
              (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
              (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i))
  have rep (f N u R : ℕ) (hh : cert f N u R=true) (m : ℕ) :
      P (N+R*m) ∧ P (u*R-N+R*m) := by
    let a := fun i : Fin 8 =>
      (if i.val=0 ∨ i.val=7 then 7 else 1)*
      ((0xb41683c0b424078168501203c0c02d0a02407818050120400f0300a02408018050100300801 >>> (10*((f >>> (5*i.val))%32)))%1024)
    let A := a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7
    let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5+6*a 6+7*a 7
    let t := (N-b)/A
    let d := R/A
    have H : 0<t ∧ t+7<u*d ∧ N≤u*R ∧ d*A=R ∧ t*A+b=N ∧
        ∀ i : Fin 8, let D := i.val.factorial * (7-i.val).factorial
              0<a i ∧ a i ∣ D ∧ (Nat.gcd 8 d ∣ t+i.val → D ∣ 315*a i) ∧
                (Nat.gcd 3 d ∣ t+i.val → D ∣ 560*a i) ∧
                (Nat.gcd 5 d ∣ t+i.val → D ∣ 1008*a i) ∧
                (Nat.gcd 7 d ∣ t+i.val → D ∣ 720*a i) := of_decide_eq_true hh
    obtain ⟨H,I,J,K,L,M⟩ := H
    exact eight_at a H I J K L M m
  let j := i.val
  let r := lo+j
  let N := if r<614 then 12960+r else r
  let u := if r<614 then 2 else 1
  let f := word >>> (40*j)
  let g := word >>> (40*((f%1099511627776)/32))
  have H : (if f%32=31 then
      (cert g N 1 25920 && cert (g >>> 40) (N+12960) u 25920)
    else cert f N u 12960)=true :=
    List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  by_cases e : f%32=31
  · rw [if_pos e,Bool.and_eq_true] at H
    exact eight_split (r:=r) (by unfold r j; omega) P q
      (rep g N 1 25920 H.1) (rep (g >>> 40) (N+12960) u 25920 H.2)
  · rw [if_neg e] at H
    have V := rep f N u 12960 H q
    rw [show u*12960-N=12960-r by unfold u N; split <;> omega] at V
    exact V


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_small (i : Fin 360) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=254+i.val ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_small_packet 0x301806010203010130100f020103010130180601010302013018030402030101301806010103010130120c020103010130100f010103010130180304010301013018030302030101301803020303010130120c01010301013018030202030201301803030103010130180302020301013018030103030101301803020103020130180301020302013018030201030101301803010203010130100c0201030101301803010103020130180301010301023018030101030101301406020203010130100c01010301013014030601030101300f0c020103010130140602010301013014060102030101300c0f02010301013014060101030201300f0c010103010130140601010301013012060203030101300c0f0101030101301403040103010130120603010301013012060202030101301206010303010130120306010301013014030301030101301206020103010130120601020301013014030201030201301206010103020130140302010301013012060101030101300c0c02010301013014030101030201301203040103010130140301010301013010060202030101300c0c0101030101300f060302030101301203030103010130100602010301013010060102030101300f060301030101300f06020203010130120302010301013010060101030101300a0c0201030101300f060201030101300f0601020301013012030101030101300f060101030201300a0c0101030101300f06010103010130100303010301013010030202030101300f030401030101300f030302030101300f03020303010130100302010301013010030102030101300f030301030101300f030202030101300f0301030301013010030101030101300c060202030101300f030201030101300f030102030101300c060102030201300c060201030101300c060102030101300f030101030101300c060101030201300a060401030101300c06010103010130060c020103010130040f0101030101300c030401030101300a060301030101300a06020203010130060c01010301013009060302030101300c030301030101300a060201030101300a06010203010130090603010301013009060202030101300c030201030101300a06010103010130040c020103010130090602010301013009060102030101300c030101030101300806020203010130040c01010301013009060101030101300a0303010301013008060201030101300806010203010130090303020301013008060101030201300a0302010301013008060101030101300903030103010130090302020301013008030401030101300a03010103010130060602020301013009030201030101300903010203010130080303010301013006060201030101300606010203010130090301010301013005060202030101300803020103010130060601010301013004060203030101300506020103010130050601020301013008030101030101300406020203010130030604010301013005060101030101300603030103010130040602010301013004060102030101300306030103010130030602020301013006030201030101300406010103010130050303010301013003060201030101300306010203010130060301010301013002060202030101300503020103010130030601010301013004030301030101300206020103010130020601020301013005030101030101300106020203010130040302010301013002060101030101300303030103010130010602010301013001060102030101300403010103010130010601010302013003030201030101300106010103010130020303010301013002030202030101300103040103010130030301010301013001030203030101300203020103010130020301020301013001030301030101300103020203010130010301030301013002030101030101300103010203020130010302010301013001030102030101300103010103020230010301010302013001030101030102300103010103010110240303010301011024030202030101102403010303010110240302010302011024030102030201102403020103010110240301020301011024030101030202102403010103020110240301010301021024030101030101101e06040303010110180f030103010110180f020203010110180f0103030101101e060402030101101e06030303010110180f020103010110180f0102030101101e060401030101101e060302030101101e06020303010110180f0101030101101e030602030101101e060301030101101e060202030101101e060103030101101e030601030101101e060102030201101e060201030101101e06010203010110180c0202030101101e060101030201101e030402030101101e06010103010110180c020103010110180c0102030101101e030401030101101e030302030101101e03020303010110180c0101030101101e030202030201101e030301030101101e030202030101101e030103030101101e030201030201101e030102030201101e030201030101101e030102030101101e030101030202101e030101030201101e030101030102101e03010103010110140c040103010110120f030103010110120f020203010110120f0103030101101806040203010110140c030103010110120f020103010110120f01020301011018060401030101101806030203010110140c020103010110120f010103010110180306020301011018060301030101101806020203010110140c0101030101101803060103010110180601020302011018060201030101101806010203010110100f020103010110180601010302011018030402030101101806010103010110120c020103010110100f010103010110180304010301011018030302030101101803020303010110120c01010301011018030202030201101803030103010110180302020301011018030103030101101803020103020110180301020302011018030201030101101803010203010110100c0201030101101803010103020110180301010301021018030101030101101406020203010110100c01010301011014030601030101100f0c020103010110140602010301011014060102030101100c0f02010301011014060101030201100f0c010103010110140601010301011012060203030101100c0f0101030101101403040103010110120603010301011012060202030101101206010303010110120306010301011014030301030101101206020103010110120601020301011014030201030201101206010103020110140302010301011012060101030101100c0c02010301011014030101030201101203040103010110140301010301011010060202030101100c0c0101030101100f060302030101101203030103010110100602010301011010060102030101100f060301030101100f06020203010110120302010301011010060101030101100a0c0201030101100f060201030101100f0601020301011012030101030101100f060101030201100a0c0101030101100f06010103010110100303010301011010030202030101100f030401030101100f030302030101100f03020303010110100302010301011010030102030101100f030301030101100f030202030101100f0301030301011010030101030101100c060202030101100f030201030101100f030102030101100c060102030201100c060201030101100c060102030101100f030101030101100c060101030201100a060401030101100c06010103010110060c020103010110040f0101030101100c030401030101100a060301030101100a06020203010110060c01010301011009060302030101100c030301030101100a060201030101100a06010203010110090603010301011009060202030101100c030201030101100a06010103010110040c0201030101 _ i
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_0 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 0+j.val<614 then 12960+(0+j.val) else 0+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(0+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 0 0x221e306c84000405a941221e116c840004659443221e01ec84000405a58122ca69eea0000425a4e222c5086d0600046588a322ca2aed85004425a4032294916c84000405a8c222cab9ee04000435a403211e706c840004259542211e60ec84000425a4232354116d04004405a443211e51ec84000415956222c47aec06000405a803211e32ec84000a2588042214c0ec84004a058824211e136c84000405a463211e03ec8400045588042294706d0400041594e3229460ed04000a0588442214936c840044159404229451ed04000405950322c4e9ec470004259404211e20ed0422c403e181211e116d040004159424211e01ed04004405888422c43aeca622c401e1e0221435ec84000405944422c429eec022c433e0032214166c8422c40abc462114b3ec8400040588a422d2e1eec222c404e003221472ed0422c4036122229420ed4422c42061c12294116d4422c410e1c1221453ed0422c40161c122c499ee0522c4136063211475ec8422c403e0632114c0ed0422c420e16222c41aec0722c40360832114b1ed0422c401e16222ca39ee6422c500d0072214706d4422c430e0c3221460ed4422c41061822114936d0422c400e1822114076c8422c420e0e322c4c9ec2822c41160e3221432ed4422c401e0e3211464ed0422c410e1032214136d4422c4016103221403ed4422c40851e422cab66ec222c411e004211435ed0422c420e02422cab76e8422c40061232114166d0422c401e02422d229ecc822c410e04422c4b66ee122c4016044211472ed4422c4106064221420eda422c400e0642214116da422ca0850a6211453ed4422c400608422ca79ecc822c453d2c022c4b86de622c43850a6211424ed4422c4783e4522c499ecc822c417526322ca386e8422c4b2d24422c479ed8722c42652822114706da422c479bc88211460eda422c41850c622c4e16ee222c459bd47211451eda422c469bca822ca09ede622c40850e6211432eda422c4583e6522d215eee222ca29bcc8211403eda422c418500722c4186ea322c459bcc822cab4eea422c436524422ca65eee222ca09bd0822ca566ee222c49650e722d2c36e2722c43052e022c429edc722c409bda722ca09ed6822c41152e022c5036d093ada71ace022ca586de722c45152a222c439ed6822c414d28322ca286e2622c4b3514722c4276ee222c416522522cac0eec422ca15bee222c4586e2622c40352a222ca976e073ad2c12ce022c419ed883ad6732ce022d2076e6622c5002a2822c4c0eee33ad473ace022ca936ec422c465d14722c4b1eee322c435ab0022ca09ec2922c424d24522c4686dc822c4162b0022c439ec293ad274ace022c4616f0022c427508822c4b36ea522c4073ea422c429ec493acac3ace022c464eee322c41750a822c4086e4622c431528422c419ec6922c421d28422c413ef0022ca06510822c409ec893ac4c4ace022c4166ee322c4183dc822cab36e6722c40052a322c4566ea53aca762ce022d210eee43ad6702ce122c4b5ee0822c401bf0022c4966e473ad470ace122c4186de822c414bee322c4586d293ad2712d8022ca60eee422ca04d16822c4b2ee8622c404ab0122c4576e4722c4283ce922c4676e0822c413520622ca32eee43ac8c02d8022c471eee43acac0ace122ca136ee43ac6c0ad8022c4206f013ac4c12d8022c410ef013ac6c1ace122c4016f013ac2c1ad8022ca076e2822c423d1a822c404eee43ac2c2ace122ca766dc922c4503ee422c4966dc93ac474ad8022cae1ec2a22c405d00922ca276dc922c403bec522c4e36c0a22ca0350a922c4576dc922c414d06922ca61ee873ac075ace122c4916e8722c404d08922c464ee6822c451d0c922ca00eee522c4e0bc0a22c472ee8722c425aaa622c4b5ec0a22c4e03c2a22c430eee53acc70ace222c4216ee53aca70ad8122c411eee522c431d10922c424ee873aca71ace222c4e06cca3ac671ad8122c432eea622c430d12922c4676c0a22c421512922c4136ea63ac672ace222c403eea63ac272ad8122c492ee0922c418286a22c495ec8a22c463aa8822c4576c4a22c408288a22c4b36cea22c400d14922c454ee0922c452aaa722ca55ecca22c400516922c4376c8a22c4173c0a22c465ecea22c455bc8a22c4006ec622c423be0922c475ec0b22ca20be2922c4076cca22c4263caa22c4106ea722c415aa4922c492ed4a22c427294a22c4566c2b22c425bcca22ca25ec6b3ac2702ce322c4076c0b3ac070ace322c422ee4922c4012ac722c4366c6b22c405bd0a22c4036e4922c425bc0b22c472ed8a22c420aaa822c415ed4a22c4063c0b22c430ee6922c401aaa822c4216e6922c452bd4a22c405ed6a22c407290b22ca136daa22c400be4922c424ed8a22c423bd4a22ca04ed0b22c424bc8b22c415eccb22c4233d6a22c433edaa22c413bd6a22c434ed0b22c414bcab22c405eceb22c435a94b22c404edaa22c422bd8a22c4606dca22c416294b22ca31ed4b22c4033d8a22c4516dca22c4233ceb22c414ed2b22c406296b22c4706d6b22c493280c22c422edca22c402bdaa22ca02ed6b22c403bd0b22c4036dca22c400aa8922c4236d4b22c423a9ea22c413ed4b22c412bd2b22ca01ed8b22ca003d4b22c4136d6b22c470a9cb22c403ed6b22c4103dca22c431ed8b22c400bdca22ca00edab22c416280c22c412ed8b22c4113d4b22c470ec0c22c401bd4b22c430edab22c406282c22c4106dea22c4013d6b22c400edea22c430aa0a22ca02ec2c22c4212a0a22c451ec2c22c405a86c22c4236c0c22c4003d8b22c413ec0c22c424a8ac22ca01ec6c22c461a8ec22c4136c2c22c470a90c22c403ec2c22c433a8cc22c431ec6c22c4303c0c22c4006dcb22c420bc0c22c412ec6c22c404a8cc22c421ec8c22c4002a2a22c430ecac22c401a9eb000000525f59d69cd167000000521f00000051df000000519f000000515f000000511f00000050df000000509f59d6ecae67000000505f000000501f0000004fdf0000004f9f0000004f5f0000004f1f0000004edf0000004e9f0000004e5f5b160cbe670000004e1f0000004ddf0000004d9f0000004d5f0000004d1f59d6bcba670000004cdf0000004c9f0000004c5f0000004c1f0000004bdf0000004b9f0000004b5f0000004b1f0000004adf0000004a9f0000004a5f0000004a1f00000049df000000499f000000495f000000491f00000048df000000489f000000485f000000481f00000047df000000479f000000475f000000471f00000046df000000469f000000465f000000461f00000045df000000459f000000455f000000451f00000044df000000449f000000445f000000441f00000043df000000439f000000435f000000431f00000042df000000429f000000425f000000421f00000041df000000419f000000415f000000411f00000040df000000409f000000405f59d65c86c7000000401f0000003fdf0000003f9f59d63c8ec70000003f5f59d62c92c70000003f1f59d61c96c70000003edf0000003e9f0000003e5f0000003e1f0000003ddf0000003d9f0000003d5f0000003d1f0000003cdf0000003c9f0000003c5f0000003c1f0000003bdf0000003b9f0000003b5f0000003b1f0000003adf0000003a9f3b147c88e70000003a5f0000003a1f00000039df000000399f000000395f000000391f00000038df000000389f39dc7c88e7000000385f000000381f00000037df000000379f000000375f000000371f00000036df000000369f39d4cc88e7000000365f000000361f00000035df000000359f000000355f000000351f00000034df000000349f39d2cc94e7000000345f000000341f00000033df59d66c816c000000339f000000335f000000331f59d65c896c39d47ca4e700000032df000000329f59d63c916c000000325f59d62c956c000000321f00000031df000000319f39cacca4e7000000315f000000311f00000030df000000309f000000305f000000301f0000002fdf0000002f9f39c4cca8e70000002f5f0000002f1f0000002edf0000002e9f0000002e5f0000002e1f0000002ddf0000002d9f39c4cc95870000002d5f22cab2ec0b0000002d1f0000002cdf0000002c9f22cab1ec4b0000002c5f22c4b3ec0b39c47cb8e722c4b36c2b0000002c1f22cab06cab0000002bdf22c4b2ec6b0000002b9f0000002b5f0000002b1f39c47ca9870000002adf0000002a9f0000002a5f22c4b0eccb0000002a1f22c4b06ceb00000029df000000299f000000295f000000291f00000028df000000289f000000285f000000281f00000027df000000279f000000275f000000271f00000026df000000269f000000265f000000261f00000025df000000259f000000255f000000251f00000024df000000249f000000245f000000241f00000023df000000239f000000235f000000231f00000022df000000229f000000225f000000221f00000021df000000219f000000215f000000211f00000020df000000209f000000205f000000201f0000001fdf0000001f9f0000001f5f0000001f1f0000001edf0000001e9f0000001e5f0000001e1f (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_240 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 240+j.val<614 then 12960+(240+j.val) else 240+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(240+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 240 0x22e930edc0000409a94c22e9336c62002600956722e931ed41000409a58c22dd586c20000475be4a0104b08942000ac5b86d24c5516d02000439a40d22e9306d8100040995cc0104b09483000a25be6a22e9316ce20004c5bc0d24c551ec23000405bac922e930ed02000409a80d22e905ed41001405bcad22e69aec20000415d00c22e931ec03000409a46d22e9066ca20004b5bc4d22df55ed6000041994ed22e8c86da0000a55bdcc22e9036de00004b5b8ed22e67aec80000425cd2c24c509ec02000a15ba6b22df55ece10004c5a96d22d359ec20000a558aaa22e905ec030044658aaa22e7366ca2000a65bccd24c4baec610004758aaa22e879ed01000415be4b24ca7aed400004b5a98d22df55ec22000a2596aa22df39ec01004a65964c22df536dc0000a55bd0d22e9036d62000a15a68b22e879ec42000475bd0d22dd0aec20000495964c22df53ed61004415bdec24cb336e20008a15b98d22e61aed20000a55966c22d5586c61000415aa8b22df50ede0000a35b98d22e734ec83000425ba0c22df536d02008415bd4d22dd55ed41000a05bd4d22cb59ecc0214405880022e61aec81008405bd6d22dd566ca2210415880022e60aeca120c425880022df506dc1204a15880022dd55ecc2208435880022dd536de0204a05882022df50ed621a0a05880022e8786d42204435882022df09eda019ca15880022dd54ed22134405880022e732ec6418d205880022c559ec6112ca15880022dd50ee00185225880022dd536d6212ca05882024ca1aec03185215882022cb3aecc00b8a05880022e8786c04121215880022d5576ce2119405880022dd53ecc30b8435880022dd506de1119235880022dd51eda20b1205880022cb3aec01120a65880022e6c86d82111435880022d5576c2303ca15880022dd53ec040ad225880022d555edc10b4465880022dd536c2403ca05882022cb586ca20b4a15940022dd52ec640aca75880022dd50ed430b4455884022dccaeda0039205882022c53aec610a1455880022dd51eca4035425880022e6c86c6408dc25880022e704ec45035255880022dd50ecc403c405888022c5586ce2035405884024c469ee01025c15880022d5566c04081c55880022e703eca5034a95880022d355eda2025c05882022dcbaed41021c35880022d550ee40035215942022e659ec64021c25882022d551ee01011e25880022cb0aeda0015e05882022df33ee2100de35880022cb576d82011e15882022e619ed43015c65880022cb55ee2000de25882022d5536d83005e55880022de1aede0009e35882022d4eaed6100de05940022d350ee60011c65882022d553ed04001e55882022df31ee41005c95880022dc6aede0009e05942022d3516e21001e35940022cb0aeca2005e15942022d353eda3009c65940022cb576c64001c95882022d550edc3005c75940022e6b5ee22009c65886022cb536e60005c65942022d5516d64001c75942022c555ee010052e5880022de2aecc30094c5884022c50aece20054c5940022d551ecc50094b5942022cb566d040012e5882022d353eca50054c5886022dc1aee000094b5888022c554ee210014c5942022cb55ed240054b5944022c50aec230092c5944022dd336e220014c5888022d350eda40092c588a022cb52ee020052c5946022cb39ec64001c05a46022cb506e61001c55880122e665ee62005c35882122d5086e210012b5a40022c553ee02004ae5946022d4baed03005c15940122cb50ee220012c588c022c551ee61001c25940122cb536da4005c05942122df32ec06000ae5948022caeaed82001c15942122c555ecc5005c05888122d309ed04000ae588c022dc0aed630052b5882122c5386e210004e5a42022cb51edc4001495940122d2caec64000ac5a82022cabaee20005475944122cb09ede2004ab5a4a022e6166e43005295944122caeaec64000ab5a86022c550ee03001475946122d41aee40000419880022c509ee21001235b80022cacaedc20004e5940122cb506da5000409882022e605ee630004c5a88022e695ec27004ac588a122cb52ec060004c5a4c022c5506de4000ac5946122cb09ed64000a75b82022d21aee60001465880222c4baee01000495b82022d25aede20004c5a40122cacaed04001215a92022ca6aee60001455884222c5376e420004b5a44122c4caeda3001265940222ca7aee21000475b88022c551eca60004c5890122dd306c87000ab5882222c49aee21000455bc2022cb336ea00004b594e122c550ecc6001255944222d25aed64000a05bc6022c509ed25000495a86122dce2eec00004c5884222d3086c06000435bc6022c5086e42000a65a4c122de186e430004b5942222c4baed44000425bc8022c4caeca5000a25b80122c5506c270004b5888222ca3aee41000415bca022ca5aee02000455b80122d21aeda4000a15a98022c47aee02000465a8c122d302eec0000a7594a222d2e9ec06000415b92022c4e9ee42000435b84122ca0aee61001225882322c5316ec0000465a80222c43aee61000425a9a022c533ee82000415b88122dc586e24000a1589e022c49aed25000405b8a122cb04eec0000455a84222c5376d06000415a5c022cb066e82000435a5412354706c84000455a4a2235460ec84000a55942322ca5aed45000425a561235451ec84000435a88222c4b9ee8100041595e00000004e5f5d565c89670000004e1f0000004ddf0000004d9f5d563c91670000004d5f5d562c95670000004d1f0000004cdf0000004c9f5d560c99670000004c5f0000004c1f0000004bdf0000004b9f0000004b5f0000004b1f0000004adf5ca62c81670000004a9f5ca61c85670000004a5f5ca60c89670000004a1f00000049df000000499f000000495f000000491f00000048df000000489f000000485f000000481f00000047df000000479f000000475f000000471f5c269c816700000046df000000469f000000465f000000461f0904b008805c267c8d6700000045df5c266c9167000000459f000000455f000000451f00000044df000000449f000000445f000000441f00000043df000000439f0204b10880000000435f000000431f00000042df5c260ca567000000429f59ec5c8567000000425f000000421f00000041df59ec3c8d67000000419f010ab09480000000415f59ec1c95670104b30880000000411f00000040df5c96eca567000000409f000000405f000000401f0000003fdf0000003f9f0000003f5f0104b109000000003f1f0000003edf0000003e9f0000003e5f0000003e1f0000003ddf0000003d9f0000003d5f5c96bcb5670000003d1f0104b008810000003cdf0000003c9f0000003c5f0000003c1f0000003bdf59e70c8d670000003b9f0000003b5f0000003b1f5b26bca9670000003adf0000003a9f0000003a5f0000003a1f00000039df000000399f000000395f5c965cbd67000000391f00000038df000000389f000000385f000000381f00000037df000000379f000000375f000000371f00000036df000000369f59e6ecad67000000365f000000361f00000035df000000359f000000355f000000351f00000034df000000349f000000345f5b260cbd67000000341f5b173ca96700000033df000000339f000000335f59e6bcb967000000331f00000032df000000329f000000325f000000321f00000031df000000319f000000315f000000311f5c962c826700000030df5c961c8667000000309f5c960c8a67000000305f000000301f0000002fdf0000002f9f0000002f5f0000002f1f0000002edf0000002e9f0000002e5f0000002e1f0000002ddf0000002d9f0000002d5f5c169c82670000002d1f0000002cdf0000002c9f59d73cb9670000002c5f5c167c8e670000002c1f5c166c92670000002bdf0000002b9f0000002b5f0000002b1f0000002adf0000002a9f0000002a5f0000002a1f00000029df5c162ca267000000299f000000295f000000291f5c160ca66700000028df59e65c8667000000289f000000285f000000281f59e63c8e6700000027df59e62c9267000000279f59e61c9667000000275f000000271f00000026df000000269f000000265f000000261f00000025df000000259f000000255f000000251f00000024df000000249f000000245f000000241f00000023df000000239f000000235f000000231f00000022df59d6eccd67000000229f000000225f000000221f00000021df000000219f5b162cd167000000215f59d70c8e67000000211f00000020df000000209f5b16bcaa67000000205f000000201f0000001fdf0000001f9f0000001f5f0000001f1f0000001edf0000001e9f0000001e5f0000001e1f (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_480 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 480+j.val<614 then 12960+(480+j.val) else 480+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(480+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 480 0x0066b82560000a0325620226b3b96100040329620066c80961000a23096302a6104d6000046289630226b13d61004404896300270489620044000a60026663bd6100041489630026b815610004100a6000270395620004008a6002e6b02563000a002563006659896100442025630026e7096200c4200964002639956100040029630066e13d61000a20096400e6b3bd61000a0109640026c5b96100045009640166e00a6000441189640026b6396100043109640026b04d600004028964002698096200042015640026b4bd61000401156400a653cd600b4ab0088025a610ed800066634d60120ab1888001a6b3a563259331eca00026734d6003c4b00880002663cd600b44b188800026e1396224e901ec200026e28a6022f071ec0000a6b3b9620b44b01480002697296222f0716c200026e116601204b19480002605cd600a14b088800026c3b96222f033ec000026c48a6022f0706c6000a6b13d620a8ab2888000262825620352b088800026c39660110ab388800066b1bd620a8ab114800026c13d6222f013ec400026960a60110ab2948000263051600a12b09480002620d16022f003ec6000261151601104b48880002601d1600a84b294800026704d610294b188800026570a601104b3948000e6b03963110ab1890000262739620294b01480002693a66022f011ecc0002632cd610914b194800066c039630a84b189000026134d611104b12480002603cd610292b19480002673aa600344b314800026262660034ab1090000e66396610a0ab0a48000269339630292b08900002615aa600344b289000026603a60010ab388820026131566010ab115410004398a4a0104b0a5a0006610256624cb53ec02006600a5660104b3894100262025660104b48882002610a5660104b0a90100260125660104b29541000409964a0104b3948200e6100967010ab1890200e600896724c5536d2100a620096722e709ec2000a6108967010ab0150200663009670104b009e000662089670104b1248200661109670104b63d410204b5a9a2010ab0cd010104b5b9e0020ab1b9a20104b71620010ab625e10104b0cda0010ab4aa20010ab59640010ab629a20104b5bd020114b489440104b725a20112b0a6210104b629e10112b325a30104b72903010ab2b9e10104b14c82010ab4b903010ab5a9430114b2a4850104b2ba200104b3b9e10104b4b9a2010ab2bd03010ab48a410112b3a4850112b016220104b13de10104b2bda20104b3bd030104b03a40020ab0a5a40104b32a210104b49641010ab1bc840112b1a505010ab016800104b714850112b029050104b1bd43010ab4a885010ab595050104b0b9e20104b624850104b339040104b4a9440104b595a40204b00a23010ab029e3010ab138850104b0bd040104b30a420114b008860104b02a220104b139440104b2b885010ab10a23010ab289e4010ab389a5000000305f010ab0a945010ab295a50104b28a230104b325450104b489a50104b039050104b295e40104b395a5000000301f0000002fdf0000002f9f0204b109060104b00a430104b125a50000002f5f0000002f1f0000002edf0000002e9f0000002e5f010ab024860000002e1f0000002ddf0204b00887010ab095060104b089e50104b1a4860104b309060000002d9f0104b028860000002d5f0000002d1f010ab108870000002cdf0000002c9f0000002c5f0000002c1f0104b109460104b288870000002bdf0000002b9f0104b114870000002b5f0000002b1f0000002adf0000002a9f0000002a5f0000002a1f0104b0090700000029df000000299f000000295f000000291f00000028df000000289f000000285f000000281f00000027df000000279f000000275f000000271f00000026df000000269f000000265f000000261f00000025df000000259f000000255f000000251f00000024df000000249f000000245f000000241f00000023df000000239f000000235f1044000960000000231f1004100960100400896000000022df000000229f000000225f09c4000960000000221f0984100960094a00096000000021df090a100960090a00896002c400096008ca10896002841009600284008960088a110960024a100960024a0089600844600960080a310960020a300960020a208960015210096000d4000960011220096000941009600094008960005420096000541089600014300960001420896000141109600014018960001250896000921015600012318960004a90096000121289600012301560000a90896000121115600004b009600044918960000a628960004a338960000a530960000a611560004a048960000473096000046389600044348960000a231560000462956000443395600004531560004a10a5600004058960000a20a5600004149560000a01a560000450a5600084102960000431a5600044202960000412a5600004302960000420a9600004112960000401a96000047009610004608961000a0289610004518961000a10956100043289610004501561000413096100040389610004219561000000219f0004029561000000215f000000211f00000020df000000209f000000205f000000201f0000001fdf0000001f9f0000001f5f0000001f1f0000001edf0000001e9f0000001e5f0000001e1f00440009625d566c816700041009620004008962 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_720 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 720+j.val<614 then 12960+(720+j.val) else 720+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(720+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 720 0x000a0616620004233a61000413ba610004070a620004114d63000401cd630004303e61000420be610004113e61000401be61000a61b965004a611663000433aa620004928a63000a333965000404aa620004738a63000a200ac0000453b9650004548a630004500ac0000424b9650004203a62000410ba620004013a620004028ac000042016c000041096c000040116c00004033d650004c01566000422a6630004b1156600040326630004212a63000411aa63000a2589660004708a640004610a640004558966000a209664000436096600049025660004230a640004138a640004259566000a13256600040615660004702966000460a966000433a566000451a966000a618967000404a56600040026640004132966000403a96600047289670044611567008404896700045389670004619567000a03156700042489670004200a650004108a650004010a65000a102567000a00a567004420a5670044112567000430a5670004212567000411a5670044002967004a2009680004102967000400a967000a208968000a110968000a0189680004508968008410156800043189680044201568000412896800043015680004209568000411156800040195680452b009410126b324800126b48900044ab0a94003d4b1b8800126b395000295310900029eb5a480011d33888003d2b609400444b32881011d3294800293328900035eb1a481034532a4800126b19540035eb028810213358880011d318900029eb1b880021531a480011d3015000126b024810215302880028b348900021cb808800115360880028b339500029eb3a481011d30888102133315000215310940021532888102853495000126b108820113361480021330a5000213328940011532a880028532a5000213311540011334a4800113358900029cb4a88101c203ac0701c013ac070115330940010b37148001c003ac27020b34894001153314810213301501020b339540010b362480011331a9000113331540011530a48101153289010205349540011eb3b9000115311501011330a54001053628800113338901020532a540010b32b880011332950101153009410115318882010535a500011eb329a0010533b8800285300902010b332540010b3489a0010b30390001133015410105313c80010b349501011eb4a482011eb0b901010531b900010533294001053495a0010b32a501011cb714820112b82900010b312901011eb1a5a1010532a5a0010533a501011cb62482010530b881010532a901010b302541010b31a482010b3309020205300942010b302882011eb0a542010531a5410104b9a500011cb139410105302941010531a8820105331502010b310942010b3288830114b725410112b34c80010b311483010530a50201053289420104b83900011cb295e101053115420105329483010b300903020ab4bda00112b14d000114b4b9410114b5a9a101053009a201053189030104b98882011cb129030105301503010ab824820212b0bd020114b1b9e00112b04c81010ab3cd000104b82541010ab0d0800105308884020ab629420104b828820104b4cd000112b615e1010ab738820112b71503010ab1cd400112b1bda10112b3a6200104b73941010ab63c82010ab70a200112b33942010ab5b9a10114b30a21 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_960 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 960+j.val<614 then 12960+(960+j.val) else 960+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(960+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 960 0x01a8218960016860096001a80289600128700960012860896001a801156000e870896000e86109600128328960006890096000a86189600128038960002890896000a860156000a83309600068701560002862896000683389600028530960002861156000680489600066e00960002814896000680395600026e08960002813956000a6b309600068202560006810a56000283025600026c309600028112560002801a56000a693956000a66589600028002960006675896000a81109610068308961002850096100266609600026b02560002821896100681015610028028961002820156100261709600028011561001d308960002663a560006634a5600026c00961002662a9600026b10961002653296000a6638961002605a5600066738961002614a96000e6003960002691956100a610396000a600b960006620396000266315610026303960002620b9600026113960002601b9600015331560002660a56100a6302961001d00a96000a6112961002632a561001530a560001e680960002603a561002621a9610066610962001eb5a9600026710962002661896200a6038962001330a960002660156200263309620015318961001e67296000deb3a5610015301561025e113961001eb61561001ee02961001c198960001eb03d60000b3329600026102562001eb4a561001500b960005e633d60001eb3a961001e733d60001e63bd60001cb71561001ee11562001c182960002630096300130595610014699560001cb62561000530b960009c1815610026001563000b31a561011e63a562001c381561000b302961001e6339610014b809610015038962001419a560001cb2b961000531a961001e60bd610014b5bd60000b05a561005e63a9620012b815610005033d60001219a960001439896100053389620014183960001c363961000505a961000a69a9600014099561000b01b961001c114d6000123995610014c71562001c65a9620004b989610012c5b961001e238a60000ab825610005061562001c928a600012b04d600005003d61001462cd600012b4bd61000504a5620014e10a600004b82961000503a962000419b960000a39a5610004e0cd600012e28a600014073d61000ac5bd610012e11660000a09a9610004c34d600005010a60000439a961000a5989620012c39660000a3839610004798962000ae48a600012305160000a2995620004664d60001201d1600004599562000ac60a60001402cd61000a5829620004174d60001232cd610004782962000a970a600004083d610004c04d61000462d1600004b14d6100045351600004e12a600014648a61000a763d62000414d160000a34cd610004963d620004c3aa600012603a60000a273d620004198963000a65aa60000425cd61000a1825630004064d61000ac0bd630004572660000ab1bd630004b0ba60000a10d1610004b71564000450516100041829630004315161000421d161000473ba60000402d1610004714d62000454ba60000a034d62000452cd620004713e60000415ba60000423cd62000452be60000a1626610004333e60000423be60000464aa610004b38a620004c19662000ab32565000435aa61000a50ba610004162a610004c3a565000470ba610004613a61000455b964000a2596620004363964 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_1200 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 1200+j.val<614 then 12960+(1200+j.val) else 1200+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(1200+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 1200 0x02de90140402de63080402de72882402de7194040ad493142402de34880402de61942402de53084402de24882402de61888402de33142402de04940402de50240402de23144402de04886402de21a40402de13146402d4e2882402d4e1940402de03148402d4e1142402d4e1886402d4e0944402d4c4882402d4e0146402d4e088a402d4b4940402de0024a402d4c3144402d496082402d495940402d4c308a402d4b2a40402d495886402d4b3148402d457082402d4b1a44402d4b0a82402d437140402d475946402d493244402d427142402d455a40402d4c0892402d417144402d46588c402d473284402d407146402d425a80402d463286402d406280402d415a82402d460b80402d406246402d405a84402d45328a402d41614e402d405a4a402d413380402d403b80402d431b84402d403382402d412b84402d405952402d410bc0402d4013c0402d405894402d400bc2402d403a90402d4003c4402d450a54402d404956402d41038c402d400b8c402d412a54402d40038e402d420a94402d402a56402d401a94402d40315a402d401296402d401a5840228b1088b02d41289c402d400298402d400a5a402d41115c402d40195c40a26b1090b121eb5948b0bd2b7088b221530a9a403deb3090b211eb73c8403deb0288b129cb3288b02d40009e40128b3088b221eb3bd440c44b0b88b02a6b0248b211530bd0403deb1094b2294b73d0402a6b0950b048ab4894b048ab0388b0128b1090b211eb729a4414410096040ca0009604104200960408a100960408a008960404a200960404a108960400a300960400a2089603a442009603a0a1009603a0a00896039ca20096039ca1089603344100960330a00096038d21009603854000960330430096032ca20096032ca1089603252000960328a208960328a11096031d400096032122009603194100960319400896031d220896031d21109603154300960315420896031541109602bca2009602bca1089602bca0109602bc45009602444200960244410896024440109602b921089602b920109601cc41009601cc4008960240a1109601c8a1009601c8a0089602b5401896023d23009601c520009601c842109601c84118960240420956024041115601c141009601c140089601c4a5089600d0a0009601c123089601c122109600d043009600d042089600d041109600d0401896014c460896014ca0289600d04001560148a608960145430896014542109601452600960148a328960051210096005120089600cd41109600cd40189600cd25089601452030960050a6009600c5c200960050a5109600c1e0009600c92708960050471096004dc10096004dc00896005045289600504601560050433096005042389600c1c318960049c308960049c210960049c118960045e300960045e208960045e110960045e01896004d291096004d4601560045e001560045c708960041e6009600492b08960041e51096004d261956004d4031560041e22896003a610096003a6008960041c910960041e1195600454b18960041c72896009280089600454b015600366500960041c61956003663109600366218960026810096002680089600326510960036610956002283009600228208960022811096001e830896001a850096001e811896001a8310960 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_1440 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 1440+j.val<614 then 12960+(1440+j.val) else 1440+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(1440+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 1440 0x6484702ce00ca6610960648270ace014266095606480712ce0142651956002e79ab96a0ca613896024b035d1082266b19560237099d1e41b66c0156000e79362c20c6690156001e7983f210ca6002560259559bd080c26c089606402c0ace004a6b089606400c12ce004e661956000279ad16904a692896063ccc0ace004e63315600526b16d650be6e089606394c02ce004a654896025a899aa2804e630a56063c6c2ace004a6158960629e71ace00466c0956061a2702ce004a66025606356c1ace01326e19560635a73ace00c26232560237019d2240466931560612271ace00466649560640270ad8004e630156163c0762ce004a6610961640271ace10426b315606296c3ace00466612960621100ace00466630961601ec3ace0042653a96060d700ace0042615a560605701ace0042664896160dac5ace0042630b96060d1032ce003e665a5606053032ce00327029560609103ace00426612561605ac62ce00426059561614704ace01026e709603dd672ace0042613a561604d04ace0042631a961610105ace00ae6081560600905ace004263389623dc6c3ace003e611bd60608d00ad8003e6b109623d5ec02ce00167329560601100ad800a26b629603dc0c4ace003a66709613d2671ace000a73395606004c82ce000a73125603dc8c02ce103a6b389623dc6c0ace104261015633dc2c0ad8002e6b709613dca73ace1002730a96051ca23916700a70139603d1703ace000e66995603dc8712ce20326b12962490420088b00270595613d54c3ace1006703a561208ab0080001e66815613b6cc12ce000e6b809611a0ab008000226b3b961128ab0882000663839600000002d1f5866298a6e0000002cdf211eb7288d0000002c9f5866158b2a0000002c5f5826258b2a2114b3bee8582609966e0000002c1f211530a90d0000002bdf2114b73e2a0000002b9f596635be6e0000002b5f0000002b1f211eb3bc8d58e655be6e0000002adf5aa675956f0000002a9f2114b1d1ea0000002a5f582675be6e0000002a1f59e6c5896f211eb1bd0d00000029df000000299f5ae615a56f000000295f62de712ce0000000291f59a6b5956f00000028df000000289f2214b7294d58a6e5896f000000285f000000281f00000027df5a2665a56f62dac1ace062dc73ace0000000279f000000275f2114b73c8d000000271f00000026df596695a56f62d6c32ce02114b1be8a62d4c3ace0000000269f62c9002ce0596675a96f62c700ace05866b5a56f62c5012ce058e6058ace62c301ace062d4762ce0000000265f5866258ace62dc70ace15826358ace62ccc5ace0000000261f00000025df62da71ad8062cac62ce062d6c02ce162da72ace162d4c0ace1000000259f592605b96f62d2c12d8062d6732d80000000255f62d473ad80000000251f586635b96f00000024df000000249f000000245f62d274ad80000000241f62ccc3ace162cac3ad8000000023df000000239f3d9e70ace062d075ace162c8c4ace162c4c4ad80000000235f62cc762ce162ca762d8062d6702d81000000231f62d470ad8162c0c5ace13d9ac12ce03d9c732ce000000022df000000229f000000225f000000221f62c2772ce162cac0ad8100000021df3d9a74ace03d94c32ce062c6c1ad8162cc73ad81000000219f3d87002ce062c2c2ad813d8500ace03d9675ace03d83012ce0000000215f3d8101ace0000000211f3d9c702ce100000020df000000209f3ce871ace062c075ad813d9a712d80000000205f62c0762ce23d88c62ce03d94c02ce162d070ace33d8c772ce03d92c0ad8062c670ae0062cc71ace33d92c1ace13d90c1ad8062c271ae0062ca72ace33d90c2ace13d8cc2ad80000000201f62c6732ce33d8cc32ce13d8ac32d8062c073ad823d88c3ad803ce675ace00000001fdf0000001f9f0000001f5f3d86c4ace13d82c4ad800000001f1f0000001edf3d88762d803d94702d814354b1a8840000001e9f22d410080422d40088040000001e5f22d40008243ce2772ce03d8cc02ce23d8ac02d813d80772ce13d88c0ad813ce673ace13d86c12d8101c2b380073d84c1ad81411eb1a88401c0b3840701c0b380273ce2c32ce10000001e1f3d8a74ace23d80c32ce23aec75ace01ad47008041ad46088044294b1a9041ad45188045d121594001ad432880412de0008041ad41308041ad40388041ad42194041ad40308241ad40294041ad41194241ad42094441ad40288641ad40194441ad41094641ad40114641ad40188a41ad40094843a0ab0088b12d4b008041ad40088c45c5e5588201ad40008e43d80732d823a04b1888b0ade60080412d47308040ade51080412d49014240ade5088240ade2288040ade3188240ade0308040ade1288240ade1194040ade2094240ade0288440ade0194240ade1094440ade0114440ade0188840ade0094640ade0108a40ade00148412d41314840ad4c288040ade0008c40ad4b308040ad4c1140402de9188040ad4c0942402de910824 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_1680 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 1680+j.val<614 then 12960+(1680+j.val) else 1680+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(1680+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 1680 0x02c4018844000420cc0002c40088840004014c20036792e2c0000ab6256d0466cce260000493ba6b253035be84000a15ba6b25e819d1e40004913e6b03e791e16738e600896004275c8ac538a61089602470e5d1e43826308960247019d1a4322620096003a7998b2131e630096004e791d16a31e6110960236995bda431e6001560213159a9e43126600960022795e2c030e670096003a7982b212ba6200960249f95aa24302690096023f099d1a430e603896003e79a896b306660156003e7983ac71c660009600666700acd2b26608960245f95bde42b66301560246959d1042b6611156002e7983f202aa6900960247099bc8814a620096024b0e5bda81c2610156024b019bd082aa633896002a79852c523a623096022a995aa24052600896023f019d1e414662289600227976167146603096000a795e2c1146611956024a80cbd040ce6301560002624b96a238a35a800002610ba69235215a800231405a80000262016c8235205a820231235a80022d425a800234a65a800229435a80022d255a80000e620b96b21dc05a80022d405a840219c15a800229255a82022ca95a800219c05a820209e05a800221475a800205e15a800215c25a820201e25a800205e05a820215c15a840201e15a820205c65a800209c55a820201c75a800211c15a8602152b5a800201c65a820205c55a8402094b5a80020d2c5a8002112b5a820209c25a8802014c5a8002054b5a8202092c5a82020cae5a80010440009602144e5a82010041009601004008960208ae5a8202204b5a8a0205c05a8c009c40009602012c5a8600984100960094a000960201c05a8e0090a100960090a00896002c400096008ca10896002841009600284008960088a110960024a100960024a0089600844600960080a310960020a300960020a208960015210096000d4000960011220096000941009600094008960005420096000541089600014300960001420896000141109600014018960001250896000921015600012318960004a90096000121289600012301560000a90896000121115600004b009600044918960000a628960004a338960000a530960000a611560004a048960000473096000046389600044348960000a231560000462956000443395600004531560004a10a5600004058960000a20a5600004149560000a01a560000450a5600084102960000431a5600044202960000412a5600004302960000420a9600004112960000401a96000047009610004608961000a0289610004518961000a10956100043289610004501561000413096100040389610004219561200a55a8c20004029561200a25a981200475a8c2204a25a902200405bcc1200465a8e2200a55a803200a05a9a1204425a9a1200475a803200435a9a1200405bc02200405a9e0204455a843208435a8630044000962204a05a88300041009620004008962204435a883208415a8a3200a05a8a3204425a8a3200415a942200435a8a3000000261f200405a96238167004e0204405a8c300000025df200415a8c3211f30a9ea58a675bf28200405a8e358e6e9a56e204405a804592655d2ca200415a8042214b75228000000259f200405a824000000255f586675d2ca2114b1e088582609becb000000251f221534a9ea00000024df2214b72b04000000249f58e695a729000000245f592609be6d221eb1d10a5866e5bacc000000241f211530aac800000023df2294b72ac8000000239f58a629a6cc000000235f582695ab292114b752485ba605aa6e000000231f221530aa2a00000022df211eb3d10a000000229f582619aacc000000225f582625d2cb211eb1bec8586669bd6e000000221f211530bdea00000021df211eb1d14a000000219f582625bb29000000215f58e635d26d211eb72a2a000000211f00000020df5827058a6e000000209f2294b1d1aa000000205f58a6c5aacd211530aa4a000000201f2114b3d288596655d16e0000001fdf59e625bacd0000001f9f2114b7510a0000001f5f58a675d16e221530a88d596655bacd2214b3d1aa582605cecc0000001f1f58e665bacd0000001edf2114b72ae80000001e9f5826e5aa6e0000001e5f58e6098a6e0000001e1f58a6198a6e (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_1920 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 1920+j.val<614 then 12960+(1920+j.val) else 1920+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(1920+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 1920 0x0004758801004a159401000415a84000046588210044558841000405a860000455940100443594210084159441000455886100442594410004159520000435944100441594610004158940000425946100440594810004058960000415948100440588c100a6baa56500040594a100669a966200e73396c100040588e100e7313e630044058802002751156700041588020026b06160002732cd65000405882200261aba6100a653e160002700d26100a7302ac10026736160002663e160002732a6c10167005165002669d1630027312ac100263aaa6200a7313a64002605e16000e701516500267a8a6300a73116c200265ab9650127312a6500270626c1006733bd6600265a966300e6316161002702d1650066606161002619ce610026706161002660e1610167012ac2002651e16100a703be64002632e161016733a5680026136161002603e1610026e6516500e6e3ce63002609d164002733b9670066584e620027300ac3002659cd65022691526300261a8a640027313d67002609bac00026e04ec000662aa566006703ba6500263aa5660067014d660026c64e63006600616200265851650026106162002600e16200673039680026974e6300670126c300265a896700673016660026583ac101266052c00026c2d2630027002ac300262a956700a6c3ce640066c5bac200a66152c00026074ec000269052c00026682ac20066b04ec1002665d2630066e15166002656526300270116c4002679b967002633d2c0002692cec10027338969002604d2c0002673cec1002732956900a69152640026384d660026b052640026098ac30066c3bac3002615cec10066c14e650026c70ac400e61052c100263826c3002663d2640026b2ce6500663052c1002637516600661152c10026082ac300262152c1002605d26400270026670026580ac40026614ec2002619b96800a6c03ac40026364e65006603cec20026199666002613cec20026363ec30026c13ac4002674d16700267052650026572ac40066b3be66002651d265002693bac400262651670066b3a6c50026135265002603d2650026664d680026913ec400265995690026e03a670026263ac40066104ec30026174d680026204ec3002610cec30026014ec30026173e660026b3ba67002662d168006633d16800260826670026c03e67002690bac50026b13e67002614d16800a623bac5002662bac50026c3aa680026533ac50066300b200026280a680066110b200026073a670026210b200026118b200066001720002625be67002610172000260097200066b016c60066172a6800a6704d690026272a680026938ac60066648ac6002673ba680026748ac60026714d69002654ba6800267396c6002652cd690026713e68002615ba68002623cd69002652be6800267126c600261596c6002623be68002652a6c60026602ac600263326c6002623a6c6002697096a0066939669002622aac60026c3a56a0026032ac600667016c70026628ac70066338ac70026530ac700266116c7002655966900a6612a690026070a690026902a6900262316c700261396c7002665a96a00662026c7002627256a00263026c7002620a6c700261126c723c405a8000066b1256b002604aa690026002ac70026b1a56b002653b96a002666156b0026500ac8 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_2160 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 2160+j.val<614 then 12960+(2160+j.val) else 2160+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(2160+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 2160 0x0126000943012601888405663825620566e3a563012600148405a613aa6004a751896205a6901661056608296204a7501562056611d16005a633b963042752b9600566614d6105663739620566b12a60052669a96105a6313d6303e7572560056613cd610566363d620467538962052701966005a6b0156504275329610566c116610526b82562052703a563056625aa6005a6600a6203a75815600566703a600526b0d1600566913d630526e596600c667a896103e752bd600566912661052639a562052673d16004e66a89610566014d6203e739a5600566203e60052609a962042750296204e73196600566b3956503a7563960056623aa61052638396204e733a56304a66a95610566638a6202a75989600526e396610466ba8961042751156304e70596600566103a61036758096104a730266004e6b9a56204a733a96304a61aa5610a275815610267599560052613d16104e60a896204a6e3d16004661ab9600566112a620327563d6003e7500a6004a63a896203e7539563046732a660056631396502a73a89600467312a6004663aa96103e7512563042735966009273a9560042702d16004a7003a6004e639b962036753bd6104266aa9610526015162016759a560052653ba6105263809650526514d6303a75196600526603e6101a759896104a7012a6104e6b4cd6202a7514d600427348a61052663aa6200a759a960042733966104a609bd620427313d63036753166005663025660127599561042731266103e6ba95620467339565036750a660056600296601673aa56004e6c3ba6104260aa96201e753cd6002a7558a6004a6b1516201a73a89610327502a600366babd60036750396302e752a660056601156700a73aa96002e7512a600466698a61032751396302675596600526b0256601273a9561032751166103a6baa5620227504d6102275616600526200ac1002759896202a7538a610466682a610127505160022754a66004e6b3bd6500e750d160022753aa600426384d6200a75151600267548a6104a6b04d64002758296202675396610426b989650267513d6300e75716600466b0516300a7534d6101e7503a6003a63ab962006753cd6100e756266004a663be6200273a896203e730166303e6b65162221435a88400a755aa6004a6c00ac1104405880001e7512a611004158800016753bd630027562a60100405882000a756396309c405880003e70096c00984158800094a058800046613ce61090a158800094435880002c4058800090a058820028415880008c45588000904358820024a158800080a5588000844658800024a058820020a358800084a159400015215880000d40588000112258800009415880000d2358800005425880000940588200014358800005255880000923588200014258820005405884000921594000012558820004a958800009205942000123594000052159420008a6594000004b58800004a759400008495884000121594400044959400008a559440000a759420004495886000847594400004959420004a559460008465946000049588800044759460008a05a420000a35a400004455a400008435a420000475948000446588c0008415a800000455a420004425a800008405a820000435a800000a5588010044658801000425a820 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_2400 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 2400+j.val<614 then 12960+(2400+j.val) else 2400+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(2400+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 2400 0x000a55cd010004174d600004664ce1000475cd010004c0cd410004274cc10004764c020004364da00004174ce10004664c22000473cdc00004074d010004274c02000454cdc0000464cd410004174c22000a25cca2000415cdc00004074c42000455cca20004164d41000425cd610004714de00004064d61000473cd02000435ccc2000453cda1000405cd81000423cde0000424cda10004064ce2000415cd02000435cc03000434cd220004164c03000425cc230004634c830004064c23000413cdc1000430ce000004214e00000405cc63000404cd42000424cca3000461cce3000432cd82000433ccc30004134d82000403cd82000404ccc30004004e20000401cde1000413cd03000433cc040004704c64000422cd23000404cc040004034d230004204dc2000410cdc20004014dc20004134c64000403cc64000420cd630004034c84000401cd63000a004ce4000430ccc40004104d83000400cd83000420cce40004114ce4000401cce4000410cd040004014d040004214c05000411cc05000420cc250004004d24000401cc25000410cc450004014c450004104c65000400cc6503e61114800004004c850b6612948012262314800aa6918880122660090002d4364c4a03e610090003e60089000b660024800aa6719480122601a4800aa63488800366b0888012260028800aa6339480112690890003669288800a26b094800a2693888003667388800aa63124800926e0888003665488800aa602a4800a26739480036653948003661588800926c3088002a6c09480036660248002a6b194800366512480036670150003666095000226e18880036651950003660324800226e0148002a6649480036613150002a690a48002a69289000226b48880092617088002a61614800226b39480022695888002a654890003662095400126e3888002a614a4800226b124800126e294800226c0950002263708800226b1950002a651250002a67015400126c494800126e1890002260714800226c108810126e0150002266495000126770880022690a5000126b324800126b4890003661088820226161500012657148001269589000226548940012693a880012665a480022614a500012656248001267595000126c0954001263709000126b1954002265125400126262880012691a90001269315400126071500012661b8800126632900012652b880012625a50001263338800126062500012617088102a61089020126161540012663a481012630bc800126213c80012611bc800126b10882012614a54001261589a0012605a481012602b900012614a881012615950101265125a0012652a5010126602901012622a5a0012623a50101260325a0012620b8810126003940012601b881012603290101260495410126502541012651a4820126312541012621a54101261289e0012602a541012603a482012610a9410126012941012602a8820126600942012661888301265109420126302502012620a50201260025a1012601a50201260309420126211542012600290204e738156001260314830566b0cd60012650090305a664b96201262009a20126102483012600a4830126028903012620150301261095030126011503042757156005a6104d61056609896204e750096201263008840126208884 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_2640 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 2640+j.val<614 then 12960+(2640+j.val) else 2640+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(2640+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 2640 0x04d274cc000004c5890104c4274c60000405b8a1221475aa440cd429cc8402e903cc840cde734dc402e9034ca40ae8284c640ae8e1cd4404de284ce402e8e74c240000001e5f229475a8880ae8084ca402e901cd0404de774d440adf374c04211e35a88802e900cd2412e823cdc40ae895cd442ade034e0402df52cc240cde234de404d4c84ce40ae8764d6402df51cc64211435be2402df514c840ae875cd8402df50cca402e809cc040adf35cce432d412cc4802e8684ca40cde20ce0404d459cce4221475a90804deb0cde414d404ce0402e8584cc40000001e1f02e8e34d8412de79cce402e8c5cd6404d429cd2402e8384d040ae825cdc404de54cde40ae8064dc402e8b5cd8404d4784d84221435a9480ae871cde402e8e0cdc414d4204e440cd4934e0404de714e0402d5564c842ade30cc6802e8c34dc40ae804cde42904004c0004de23ce0428c4104c00284a004c002884204c00280a104c00280a00cc002244004c00280a004c20280430cc0021ca004c002204204c00218a104c00218a00cc0021c420cc00218a004c201b04104c001aca004c002052104c001a8a104c001a8a00cc001ac420cc001a8a004c201a12004c001a84214c001384204c00138410cc001384014c001384104c20138400cc20134a304c000bca004c0012d2104c0012d200cc000bc4304c000444004c000bc4114c000b92004c000bc410cc200bc4014c20040a104c00040a00cc000b54104c00040a004c20040430cc000404214c0003d2104c0003d200cc000404114c2003d2004c20040410cc400404014c4003ca604c00040400cc6003ca514c000404004c80039430cc000394214c00031c104c00031c00cc000392514c00031c004c2002dc304c0002dc20cc00025e104c00025e00cc00029c214c00025e004c20021e304c00021e20cc00021e114c0001de30cc00019e504c0001de11cc00019e314c00019e21cc00015e604c00019e02cc00011e704c00011e60cc00015e50cc2000de70cc0000de614c0000de704c20005e904c00009e61cc00009e70cc20001e90cc00009e704c40001e904c20005cc04c00001e62cc00001e71cc20001cc0cc00001e714c40001cb1cc00001e70cc60001cb14c20001e704c80001c934c00001e04cc20001cb04c60001e234c60001c64cc000054e14c20001e134c80001c73cc400014e1cc20001c734c600014e14c40001c25cc20000b00cc00001c064c20000b004c20001e20cd000012e2cc40001c05cc600014c34c60001c24cca0000501cc20001c70cd000005014c40001e114c41000500cc600014764c400005004c80001c234d00000ae4cc40001475cc800014c0cd000014274c400004e5cc200012e04c01000ac64c400014b2cc010012b34ce00012764ca0000ac5cc800014b1cc410004b74c20001275ccc0004ae2cc010012274ca0001265cce00012c1cc610004c64ca0000ae2cc210004e34d00000a084c200004c5ccc0000ae1cc610004384c200004e3cc21001425cc610004284c400004b5cd000004c5cc010004184c600004b64c010004e0cd600004084c80001215cd400004b5cc410004674d000004c4cc810004c34d600004e0cce10004774c210004e04d010004574d200004674c410004b34d800004764d400004c1cda0000a65ccc10004664d600004574c810004c3cc020004274d40000465cd80 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_2880 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 2880+j.val<614 then 12960+(2880+j.val) else 2880+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(2880+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 2880 0x50d431cc0401df339247505460cc0401e2b81227501470cc040306babca75014704c2401d73802074bd4104c04030533d0c7505412cc4401db362a075014134c2401d733cd67501431cc6401c3384c475014034c4401d6baa987501421cc8401d33812074b94514c0401d33802274a9e00cc0401cd3829e74b9422cc0401d0babce74a9e004c240312b84d674b54904c0401d1380a274a5e214c0401cabac447445421cc0401cd33d127445430cc2401cd38122704dc02cc40001255a801000000229f159590cd0b000000225f459eb5ce8b000000221f429475a88400000021df0db0b0ce2b000000219f158b95cc8b411e35a88425a933ce2b000000215f000000211f3b14738b2700000020df000000209f059f92cc8b000000205f458b334e8b429435a9044ade004c04000000201f39dc738b270000001fdf0000001f9f0000001f5f059f904d0b0000001f1f059d94cc8b421475a9040000001edf39d4c38b270000001e9f0000001e5f05b0b3ce2b3cd430cc043cd4214c043cd411cc043cd420cc243cd4114c243cd401cc243cd410cc443cd4014c443cd4104c64245e35a8844ad4634c243cd4004c844ad4904c84059d90cd4b4ad434cc244ad405cc044ad4534c644ad424cc444ad461cca4411435bc8434d4904c044ad4704cc44ad4334ca434d471cc044ad451ccc434d4714c2434d461cc241044b0080034d433cc04249475a9041004b0880034d404cc041004b0082034d4234c4409c4b0080042de72cc2434d4134c64094ab0080034d431cca40984b00820090ab0880002c4b00800090ab0082008cab108000284b0880008cab088200284b00820024ab08800088ab10820024ab00820088ab08840084ab18820080ab2880000d4b00800084ab014200152b008200094b08800020ab088400094b008200054b108000112b008400054b088200014b188000054b008400014b108200014b014000014b088400092b014200014b008600052b188400012b288200012b194000052b014400012b114200012b188600012b094400012b108800012b014600012b088a000c4b48820004ab39400008ab29440000ab48820004ab388600084b48840000ab394200004b58800000ab31440000ab38880000ab1a400000ab308a00004b49420000ab02800000ab0a4400004b48880000ab024600044b1a4400004b2a4200004b1a8000004b314a00004b128200004b1a4600004b0a8400004b124800004b028600004b0a4a0000ab094210004b19500000ab014410004b308210004b294010004b095200044b188810004b288610004b089400044b014810004b009600004b188a10004b094812294e5bd040004b014a10004b088c104e8b04c040004b008e1211ee5a9a40044b00802211e19a9041cde064cc40004b08802221e75bd440004b00822221499a90404e8634c2404e872cc44229e35a9e40594274c64229419a94404e805cc0404e8534c64235475bda404e861cca40594074ca404e814cc6404e8704cc42214e5bd4404e804cc84221419bc840594264d0404e832ccc414de75cce404e8134cc404e803ccc404e831cd0404e8034ce4211e75bda41ae8074c64211499a94404e8214d2404e811cd242214e5a9e40cd5314c84221419a9a4059433cd8414de73cd6404e8104d4404e800cd4404df03cc4404e8004d6404df034c642114e5bda40ae902cc04211419bd0404df02cca412e8774c44221435d084059421cdc404df01ccc4059402cdc404df014ce4229435bde404df00cd041ae8234d840ae8e64c042ade75cda4211475d08412e8764ce402e9304c0414d4284d0404dee5ccc4221475bde404d533cca40cde75cd6412df35cc2404de784c44229435aa441ae801cdc404d5074c4412e874cd440cd500cd84211435d10402e904cc240000001e1f04d5314d2412e8264d44 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_3120 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 3120+j.val<614 then 12960+(3120+j.val) else 3120+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(3120+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 3120 0x0db1514e84200a09d0270316938967201409bd6809d6939167200a09be840db154cde6200439d027392cc1cf28200a29aac309d6560567200409d12625b0c1cf00200429d0470316739567200459aac30316360567200a05d2e009d6360d67200419d0670316260967200b05bcc90316160d67200409d08709d6161567200465d2a20316061167200a39be06382cc34f28200a69bd883bac70932a200ae5be6609d613a967200a59bda809d603ad67200a29bde701d6c39567200479bda805b151cec2200ab5d12801d6960967201265bea53aecc1872a200499bc4938ac7153282004e5aac53aacc2832a201255d1683aecc0132a200455d28401d6761567200a19bdc83aacc10f2a201405d1883aacc0932a200a59bca901d693a567201465be670db109cde6200479bca93aec748b2a2012c5bda93a6cc3072a200459aa473a6cc28f2a201215d1a801d6262567200ae5bda93a6cc09b2a200459bce93a2cc38b2a201405d06939ecc4832a200a65d1a83a2cc2972a2004b5d00939acc4872a200a15d2263aac702b2a200439aa28382d00072a200429bd2939acc3172a200505a88a39acc29b2a200a25bee439ecc0272a200475bec5392cc5832a200a35d1c839acc0a72a200495d08938ecc5872a205225be6838acc6032a2004b5be4838acc58b2a200a55d0c9386cc6072a204a75be68396cc02b2a200415d207382cc60b2a200465d0e9382cc5932a200469a80a38ecc12b2a2004e5bc2a38ac770f2a201c25a90b39ac71372a200a29a84a386cc3272a200a15d129386c77132a200459a84a386cc1af2a201c05a92b382c77172a200a65aaa7392c72b72a200439a88a396c703b2a201265bcea382c76272a200415d14938ac73372a2044e5a8eb38ec713b2a200405d16905a791cec2201265bc2b38ac71bb2a200ac5a9aa0d9d5ccd44204ac5a92b15955ccd052004b5bd0a158b984ee02004c5bc0b0d9f94cee12044b5bc2b382c72bb2a200409a80b15935ccda4205225bcab0da793cc89201215bd4a05b09acde7201205bd6a05b07ace262044c5a94b05a90ccd45200425aac715b055cf02200a05aaa80d955cce41204425aaa805b02ace85208a55bccb15a83cce24204a95a98b05a7914e85201455a82c1d9590cec4200a65bccb05a794cde7200415be490db099ce282004b5a98b1da63cce44204475bceb0d8b9acc87200a25bdaa15a6bcce24204a25bd2b05a791ce46200455bdaa05b019cf00200a35bd2b0d859acd46204455bd2b05b132ce8720c495a88c0d95984e84204a55a9cb1d8b934ee3200415aa8915a63ccec0205215a8cc0db101ce88204475a9cb05b01ace27201225a8cc058b9ace24204425bd4b05b103cee5200415bdca0d9399cde6204415bd6b05b1064e87200a15aa0a159593cec4208475a8ec15a7584f00204a55a90c059f94cee220c405bc0c05b039cee4208415bc0c15b050cf04200a05a9eb0d9d91cee3204425a9eb05b0c64f02200435bc0c05a8ccce2401e8b811a71da60ccda7200405aa2a0db055cf0301e73399c705955cce42200415bc4c0da6ccce44208425a94c0da83cce25200405bc6c05a85ccec0204435a94c059d984de7200a05a96c0d9591cf0001e2ba80c70d9f94cda9200435a96c059f934ec401df3828c70da9574f0103073a804705a6ecce82210405a80d0db0914f0420c415a80d0d9395cee3200a15a80d05859acd47204435a80d05b1074c8b208415a82d0d9f0cce44200a05a82d0da8176c80208405a84d0da63ccec1200435a82d0db019cd4a204415a84d059f3cce24200425a84d05a8e3ec8001d13a90270d9f90cde9200415a86d059399cde701d13a8867059f904ec501d13a84870d8595cf00200405a88d05955ccd0601cd3a9447058b984ee201cd3a906705a8e1ed0001cd3a88a705a85cce4501cb3aa00705a703ec8001cd3a80c70d855ccd4601cb3a9847059d91cee40317363d670da6e1ed4001cb3a90a7058599ce8501c73aa40705a66ccee001cb3a88c70d8b92cf0101c73aa04705b055cf0401cb3a8107058b5cce2401c93a88e705a6ccce4501c53aa0670d8593cf0101c33aa4475854104c0401c13aa807581400cc2401c33a910751d400cc0401c33a89275194204c0401c13a9507519410cc0403073835a75194104c2401e2b829e7515430cc0401c13a814750d450cc0401dcba81c7000000455f000000451f00000044df000000449f000000445f000000441f00000043df000000439f000000435f000000431f00000042df559533cd4b000000429f000000425f000000421f5d9eb1cdeb00000041df559334cd4b000000419f4da730cd0b649473cce7559531cdab000000415f5d8ab9cd0b000000411f00000040df000000409f658ab1ce2b000000405f641c73cce7000000401f0000003fdf0000003f9f0000003f5f0000003f1f0000003edf0000003e9f0000003e5f6414c3cce70000003e1f0000003ddf45a933cc8b0000003d9f6584b0ce4b0000003d5f558535cdab0000003d1f6414764ce70000003cdf0000003c9f0000003c5f45a931cd0b0000003c1f5594b84dab0000003bdf0000003b9f640ac64ce70000003b5f0000003b1f558b314deb0000003adf0000003a9f0000003a5f559eb04e2b0000003a1f641473cd8700000039df4da8b0cdeb000000399f3da935cc8b000000395f4da6b74dab000000391f00000038df631503cce72db0b1cd0b000000389f5584b9cdab000000385f000000381f00000037df000000379f000000375f61dd03cce7000000371f559cb0ce4b00000036df4d9d35cdab000000369f3da932cd4b000000365f000000361f630b064ce725b0b5cc8b00000035df45a732cdab000000359f000000355f000000351f3da9304dab00000034df61d5064ce7000000349f000000345f000000341f00000033df000000339f35a9364d0b000000335f000000331f3ddcc3cce74da6b1ce2b00000032df25b0b2cd4b000000329f000000325f000000321f00000031df000000319f3ddc764ce7000000315f000000311f00000030df25b0b04dab000000309f000000305f000000301f35a9334dab3dcb03cce75d84b04e8b0000002fdf1db0b64d0b0000002f9f0000002f5f0000002f1f0000002edf0000002e9f3ddc73cd870000002e5f0000002e1f0000002ddf0000002d9f0000002d5f3da7314deb0000002d1f0000002cdf3d5d03cce70000002c9f0000002c5f3d9f384d4b0000002c1f1db0b34dab0000002bdf45a8b04e4b0000002b9f3dca784ce70000002b5f5584b34e8b0000002b1f0000002adf0000002a9f4d93314e4b0000002a5f0000002a1f3d55064ce700000029df000000299f359f39cd0b000000295f000000291f00000028df459f31ce2b000000289f3ca8c64ce7000000285f000000281f00000027df000000279f000000275f458b39cdab000000271f3da8b34e4b3c2903cce700000026df000000269f000000265f000000261f4d9eb0ce8b00000025df000000259f000000255f3ca8c3cd87000000251f05b130cd4b00000024df000000249f000000245f000000241f00000023df4d9cb34e8b3ca8764d87000000239f000000235f2da934cdeb000000231f00000022df000000229f000000225f000000221f3c28784ce700000021df000000219f000000215f000000211f00000020df358b3acd0b000000209f000000205f3c1d53cce7000000201f0000001fdf1d8b93cc8b01d61380072da930ce2b01d603840701d60380270000001f9f3c8b564ce70000001f5f0000001f1f0000001edf1d8b91cd0b0000001e9f3d8539cdeb0000001e5f435435a8843c15564ce798663589600000001e1f1da9384dab (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_3360 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 3360+j.val<614 then 12960+(3360+j.val) else 3360+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(3360+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 3360 0x396d062b28200a79bec006c451ce29200a79d145392cc98f28200465e08306c490cd4a200a05e16238ad05b728200429d24239ac79a328200a15e0c306c4304e49200479d18505a79acc832004b9be6406ca604d0b200415e182392cc82f28200435e0e311d67381672004e9bd2738ad02bf28200a69be83382cc99b28200a05e0240b16538567200a19bec111d6538d67200435e024382d033f282004e9bc8806c422cdaa200405e1230b16338d67200425e0440b16239167200469d0860d9f9acde1200415e0640b16139567200ac9bcc8382cc83728200405e08406c4504d4b201c15d147386c79af28200a19d0c638acc73f28200ab9bd0809d6b38167200a59be65392cc4c728200439d0e615b1504da8200479be653a2c734f28200ab5d2251da7934da6200429d106000a763d62000414d160000a34cd610004963d620004c3aa600012603a60000a273d620004198963000a65aa60000425cd61000a1825630004064d61000ac0bd630004572660000ab1bd630004b0ba60000a10d1610004b71564000450516100041829630004315161000421d161000473ba60000402d1610004714d62000454ba60000a034d62000452cd620004713e60000415ba60000423cd62000452be60000a1626610004333e60000423be60000464aa610004b38a620004c19662000ab32565000435aa61000a50ba610004162a610004c3a565000470ba610004613a61000455b964000a2596620004363964000a0616620004233a61000413ba610004070a620004114d63000401cd630004303e61000420be610004113e61000401be61000a61b965004a611663000433aa620004928a63000a333965000404aa620004738a63000a200ac0000453b9650004548a630004500ac0000424b9650004203a62000410ba6210440588000004028ac0100415880000041096c000040116c010040588200004c0156609c40588000004b115660984158800094a058800000411aa63090a158800094435880002c4058800090a058820028415880008c45588000904358820024a158800080a5588000844658800024a058820020a358800084a159400015215880000d40588000112258800009415880000d2358800005425880000940588200014358800005255880000923588200014258820005405884000921594000012558820004a958800009205942000123594000052159420008a6594000004b58800004a759400008495884000121594400044959400008a559440000a759420004495886000847594400004959420004a559460008465946000049588800044759460008a05a420000a35a400004455a400008435a420000475948000446588c0008415a800000455a420004425a800008405a820000435a800000a5588010044658801000425a8200004758801004a159401000415a84000046588210044558841000405a860000455940100443594210084159441000455886100442594410004159520000435944100441594610004158940000425946100440594810004058960000415948100440588c12004b2bc4100040594a12004b5a8022004b03d4000040588e12044b4a862004405880220c4b2a8c200041588022004b3a9412004b03cc100040588222084b2a8e2200ab029a1200ab1a9022004b2a9812004b3a8c22004b03c022004b029e02004b1a9a12044b32803200ab1a843204ab028832004b3a8032044b2a8432004b32823000000255f200ab028a32044b1a8832004b2a8632004b0a942000000251f2004b029622004b1a8a32044b028c306c4b04c8b00000024df2004b0a8c3000000249f2004b028e3000000245f2044b02804000000241f00000023df2004b0a804000000239f2004b02824000000235f000000231f00000022df000000229f5d9eb74d0b000000225f55a6b34d4b000000221f00000021df000000219f000000215f000000211f5d9530cd4b00000020df000000209f000000205f55a6b14dab000000201f0000001fdf0000001f9f5d8b35cd0b0000001f5f559eb84c8b0000001f1f6592b34deb0000001edf0000001e9f0000001e5f0000001e1f (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_3600 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 3600+j.val<614 then 12960+(3600+j.val) else 3600+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(3600+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 3600 0x050471096004dc10096004dc00896005045289600504601560050433096005042389600c1c318960049c308960049c210960049c118960045e300960045e208960045e110960045e01896004d291096004d4601560045e001560045c708960041e6009600492b08960041e51096004d261956004d4031560041e22896003a610096003a6008960041c910960041e1195600454b18960041c72896009280089600454b015600366500960041c61956003663109600366218960026810096002680089600326510960036610956002283009600228208960022811096001e830896001a850096001e811896001a831096001a8218960016860096001a80289600128700960012860896001a801156000e870896000e86109600128328960006890096000a86189600128038960002890896000a860156000a83309600068701560002862896000683389600028530960002861156000680489600066e00960002814896000680395600026e08960002813956000a6b309600068202560006810a56000283025600026c309600028112560002801a56000a693956000a66589600028002960006675896000a81109610068308961002850096100266609600026b02560002821896100681015610028028961002820156100261709600028011561001d308960002663a560006634a5600026c00961002662a9600026b10961002653296000a6638961002605a5600066738961002614a96000e6003960002691956100a610396000a600b960006620396000266315610026303960002620b9600026113960002601b9600015331560002660a56100a6302961001d00a96000a6112961002632a561001530a560001e680960002603a561002621a9610066610962001eb5a9600026710962002661896200a6038962001330a960002660156200263309620015318961001e67296000deb3a5610015301561025e113961001eb61561001ee02961001c198960001eb03d60000b3329600026102562001eb4a561001500b960005e633d60001eb3a961001e733d60001e63bd60001cb71561001ee11562001c182960002630096300130595610014699560001cb62561000530b960009c1815610026001563000b31a561011e63a562001c381561000b302961001e6339610014b809610015038962001419a560001cb2b961000531a961001e60bd610014b5bd60000b05a561005e63a9620012b815610005033d60001219a960001439896100053389620014183960001c363961000505a961000a69a9600014099561000b01b961001c114d6000123995610014c71562001c65a9620004b989610012c5b961001e238a60000ab825610005061562001c928a600012b04d600005003d61001462cd600012b4bd61000504a5620014e10a600004b82961000503a962000419b960000a39a5610004e0cd600012e28a600014073d61000ac5bd610012e11660000a09a9610004c34d600005010a60000439a961000a5989620012c39660000a3839610004798962000ae48a600012305160000a2995620004664d60001201d1600004599562000ac60a60001402cd61000a5829620004174d60001232cd610004782962000a970a600004083d610004c04d61000462d1600004b14d6100045351600004e12a600014648a61 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_3840 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 3840+j.val<614 then 12960+(3840+j.val) else 3840+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(3840+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 3840 0x3992b0080b3a84b0084b3a4ab0882b3914b0080b334ab0880b404ab1140b334ab0082b3292b0080b38d4b0082b3894b1080b3254b0080b3894b0882b330ab1082b330ab0140b330ab0884b3344b0142b3214b1080b3814b1882b2c04b1080b2484b0080b2c04b0882b31d4b1082b2c04b0084b31d4b0884b305cb0082b301cb1080b3194b1084b301cb0882b2412b0080b301cb0084b244ab0882b3114b3080b1ccab0880b2bcab1140b1ccab0082b2bcab0942b2adcb0880b2444b1140b1c54b0080b2444b0942b1cc4b1882b1cc4b0940b1cc4b1084b1c8ab1882b1c52b1880b1c8ab1084b1c52b1082b1c52b0140b14d2b1080b1c8ab0088b0544b0880b1494b1080b0544b0082b1494b0882b0d0ab1082b0d0ab0140b0d0ab0884b1492b2880b0d0ab0086b229eb0884b0d04b2882b0c9cb0080b0514b0880b0d04b1142b0514b0082b0d04b0944b0d04b1088b0d04b0146b0d04b088ab148ab4880b0512b1882b0512b0940b0512b1084b0512b0142b0512b0886b0cd4b1142b0512b0088b049eb0880b0c1eb1082b049eb0082b0c1eb0884b0c5cb0942b04dcb1882b04dcb0940b04dcb1084b04dcb0142b04dcb0886b050ab2944b04dcb0088b049cb3080b0504b4884b050ab0242b0c1cb3084b049cb2884b045eb2882b045eb1940b049cb1144b045eb1142b045eb1886b045eb0944b045eb1088b045eb0146b045eb088ab049cb008cb02e8b0080b04d4b3944b03a6b1882b02a8b0880b03a6b1084b02a8b0082b03a6b0886b041eb2944b03a6b0088b041eb0a40b041eb288ab041eb0242b0366b3880b041eb114ab0268b1882b0268b0940b0268b1084b0268b0142b0268b0886b0366b1944b0228b2882b01e8b3080b0326b3884b0228b1142b01a8b3880b01e8b2884b01a8b3082b01a8b2940b01e8b1144b01e8b1888b01a8b2886b01a8b1944b01e8b0148b0128b4880b0168b3884b01a8b0948b0128b3940b0168b2944b00e8b4882b0128b3886b0168b288ab00e8b3942b0128b1240b00a8b4884b00e8b3888b0028b5880b00a8b3944b00e8b1242b0068b4886b00a8b388ab0028b4942b0068b2a40b00a8b1244b414410096040ca0009604104200960408a100960408a008960404a200960404a108960400a300960400a2089603a442009603a0a1009603a0a00896039ca20096039ca1089603344100960330a00096038d21009603854000960330430096032ca20096032ca1089603252000960328a208960328a11096031d400096032122009603194100960319400896031d220896031d21109603154300960315420896031541109602bca2009602bca1089602bca0109602bc45009602444200960244410896024440109602b921089602b920109601cc41009601cc4008960240a1109601c8a1009601c8a0089602b5401896023d23009601c520009601c842109601c84118960240420956024041115601c141009601c140089601c4a5089600d0a0009601c123089601c122109600d043009600d042089600d041109600d0401896014c460896014ca0289600d04001560148a608960145430896014542109601452600960148a328960051210096005120089600cd41109600cd40189600cd25089601452030960050a6009600c5c200960050a5109600c1e0009600c92708960 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_4080 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 4080+j.val<614 then 12960+(4080+j.val) else 4080+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(4080+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 4080 0x000590284503a751632100059024a549c420080b0005911505498430080b0028baa904494a10880b0026bacc42485200080b0028b1e000481210080b002933cc05481200880b0005900945488a50080b001f39d0c1481200082b001f3a8a60438410080b0027382a22484a31880b0012bcb880438400082b001f39d002434a20080b00273351e1434a10880b0014bca86142d200080b0027383c65434450080b001f39cda13bc410880b001f3aa583208ab0080000293026c03bc400882b00133ad0e0204ab08800001f3aa8c4421430080b0052bca4e1204ab00820001d3abca3200ab108000027335163200ab088200012bca50119cab088000014bc94a21344b00800001f30602018d2b008000014bc88e22044b014200026b4e080198ab08820002730ce611892b008200012bc94e21194b008000112b008400054b088200014b188000054b008400014b108200014b014000014b088400092b014200014b008600052b188400012b288200012b194000052b014400012b114200012b188600012b094400012b108800012b014600012b088a000c4b48820004ab39400008ab29440000ab48820004ab388600084b48840000ab394200004b58800000ab31440000ab38880000ab1a400000ab308a00004b49420000ab02800000ab0a4400004b48880000ab024600044b1a4400004b2a4200004b1a8000004b314a00004b128200004b1a4600004b0a8400004b124800004b028600004b0a4a0000ab094210004b19500000ab014410004b308210004b294010004b095200044b188810004b288610004b089400044b014810004b009600004b188a10004b09481000435d1000004b014a10004b088c1000a25cda00004b008e1000429a8430044b00802000409a542000419a8630004b0880200041995a20004b008220004599424000415d081000409a4c30004598884000405d0a10004298943000415cdc0000435cd410004198963000409a404000425cd610004e5a44500041994a40004b59641000435ccc200041988e4000405cd81000425cce200040989040004298805000415cd02000435cc030004198825000a25bdc2000425cc230004098845000455bdc2000415cc43000495b9040004c5a4e5000405cc63000a35a661000455b9e2000a15bd83000405be010004958a420044b59565000a05aa61000465a622000a15b9c3000435aa61000465bc05000415a680000a05bd240004758a62004a05bc65000435bd24000455bc45004435bc650004c594060004559662000a15a6030004358a81000425a642004415bca5000405bd44000425bca5004a15a9850004059681000a25a985000415aa03000495a406000405bcc50052258827000435a5e4000a05a9a5000405a623000475a806000435a9a50004159643000405a9e4000a2589e50004158a63000465a486000425a5c5004a5594270004258a24000495884700441595e5000a05a8a600042595e50044659447000435a8a6000475944700446588a7000435a4e60004659467004435a407000415a8c6000a05a427004425a427000405a8e6000435a427004405a807000405a526000415a807000a3588080044558808000405a827000a2588280004059586000405a48700045588280044259408000415950700043594080044159428008405888800042594280044059448000000259f000415944800440588a8000000255f0004059468000000251f211499bdaa00000024df000000249f221e35be2a000000245f000000241f00000023df000000239f211475d288000000235f211419aac8000000231f00000022df211e75be2a000000229f000000225f000000221f00000021df211ee5a88d000000219f221419aa2a000000215f000000211f229475be4a00000020df000000209f000000205f000000201f2114e5be2a0000001fdf211419bdea0000001f9f0000001f5f235475bc8d0000001f1f0000001edf0000001e9f01c2b38007211475bee80000001e5f01c0b3840701c0b3802741c4b0082b414ab0880b0000001e1f414ab0082b4012b0080b3ac4b0880b410ab0882b3ac4b0082b3a84b1080b3384b0080b3a84b0882b (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_4320 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 4320+j.val<614 then 12960+(4320+j.val) else 4320+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(4320+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 4320 0x31125588401cc415880024440588402b543588001c8a15880030145594002b542588201c8a0588201c520588002b525588201c843588202ad4658800299e0588001c14158800300ab58840235c1588000d0a0588001c4a558820235c0588200d043588001c44758820291e2588200d042588201c44658840291e0594000d040594001c44559420285e5588200d0405886014526588001b5e258800051215880014541594001b5e158820051205882014525588401b5c758800050a6588000c5c2588001b5c6588200c1e0588000c5c1588201b5c55940004dc1588000c5c0588401b54c5880004dc0588200c549588001866258800050465886014449594401866158820049c358820045e358800135e758820049c159400045e25882011a6358800049c059420045e05940011a6258820041e658800045c75882011a60594000492b58820045c658840112655882003a6158800045c559420112635940003a60588200454c588200928158800041c9588400454b594000366558800041e1594600454b588600c5265880102681588000452c5942003662594000268058820022835880003661594200326558840022825882001a855880001e8358820022805940003660588a001686588000228058860012875880001e80594200226b588000128658820016855884000e87588200068958800016835942000e8658840012855886000a86594000028958820006875940000a865886000e8558880006865942000a855944000287594200066e5880000a85588a00028659440006855946000a815a4000026e58820006825a40000a805a420002835a400006815a42000a6c59440002825a420006805a44000a6c588a0002805a8000066c5946000a6b59480002805a460002855880100683588210026b5a4000066b594a000681594010026c588c00028259401006805942100a6b5880100281594210068058881001d3588200026c588010066b58821002695a48000280588a1012675944100a69594210026b5884100a655a8a0001f059480006665a4c00066959441001f0588c0006625b80000669588a1002635b8000026959461006665a401002625b820001f05880100667594a1002615b840002665a421006655a441001d05a820002655a801006635a821001535a420002655a461001e699400002615a920002635a841001cb9882000153594c0002625a861001e599440001335a820002615a881001e5988a0001335a4800015359401001c99944000261589c000153588610014e98840001eb5bc00001ee5a461001c69a400001ee589a00026059541001c7994a0001505b82000133594610012e99440001e298821005505a9000005098840001e099401004535b8000014b9a420000b35a8c0005c5994010014c988e0000535b820001ec5a5010012c9a440001c5994211044b008000012b9a8200014c988211004b08800000ae9a4401004b00820001e75bc0109c4b008000014b98861000b359501094ab008000012c994210984b00820090ab0880002c4b00800090ab0082008cab108000284b0880008cab088200284b00820024ab08800088ab10820024ab00820088ab08840084ab18820080ab2880000d4b00800084ab014200152b008200094b08800020ab088400094b008200054b10800 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_4560 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 4560+j.val<614 then 12960+(4560+j.val) else 4560+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(4560+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 4560 0x046660bac004a603a6c103e6e326c00be6b0a6c1046632bac004669126c10466133ac0046603bac004662616c104a66016c203e6b5a6c00466203ec0046610bec00466013ec002a7330ac00b66b5aac00466332ac1046623aac103e61816c009273316c0036702a6c00466638ac203e6b1bac00367012ac004666296c2092730a6c00366e716c00466103ac1046600bac10be611bac103e664bac003e6b3a6c10366e626c004a6110ac303e635bac002a7300ac103e6163ac00466302ac2022731a6c00466112ac2046601aac20227302ac003e614bec00a26598ac00127360ac00aa6082ac003e60726c103e6903ac10466130ac30466038ac3022705a6c00aa6373ac003e6b0a6c2012733a6c002a6698ac003e633bac1012732aac00aa6363ec00366b33ec002a7002ac10366680ac103e6313ec1022701bac00aa6b596c20366b5aac103e653aac202a6682ac003e6b016c30127062ac00466100ac40226b826c0022703a6c10366672ac10926e5aac10126c98ac003e66396c302a6b726c1012703bac003e611bac20366b03ec10226c80ac103e66126c3022639a6c00127013ec00aa6b396c30366b3aac20126c82ac0036663bec1022609aac001273016c2036611cec00926c716c2012679a6c00926382ac10226383ac012c410080012c400880003e6338ac412c400082002a6614ec002a6373ac10226e13ec10366633ac203e60396c40126783ac002a613cec002a6363ec10226c3bec101266996c103e60126c4012701aac20926073ec102a6b596c30aca5008000226634ec00aca3108000ac47008000ac46088000aca0288000ac45188000aca1094000ac43288000ac45014000ac41308000ac403880002d430080002d420880002d411080002d401880002d250880002d401082002d231880002d400884002d212880002d221882002ca90880002d202882002c4b0080002d210942002ca62880002ca71882002ca53080002ca61140002c491882002c473080002c463880002c490142002c463082002c462940002c471942002c453140002c434882002c405880002c453086002c414940002c46188a002c433144002c404942002c431a40002c423146002c404888002c421a42002c413148002c402a42002c401a80002c40314a002c401282002c401a46002c400a84002c401248002c400286002c400a4a002c411150002c401950002c421940102c403082102c402940102c400952002c420944102c402886102c400894002c410946102c400096002c40188a102c40094810226213ec402c40014a102c40088c10126733ac402c40008e10126b2a6c50126c02ac5022614aac502c410080202c40088020126613ec402c4000822223019a8840a260016c6414415880040ca0588004104258800408a15880040c4358800404a258800408a058820400a35880040445588003a442588003a0a158800404a05884039ca2588003a0a0588203344158800330a05880038d21588003344058820330435880032ca2588003852358800325205880032c4558800385225882031d40588003212258800319415880031d2358800321215882031940588203154358800320a75880031923588202bca25880030d455880031126588002bc4558800244425880030546588002b922588002444158820 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_4800 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 4800+j.val<614 then 12960+(4800+j.val) else 4800+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(4800+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 4800 0x004ab2a5600366b71560001214a96003e611bd60000a932960016732956000046715600a26b6296000140039600366381560000a64a96003a66709610004e0156100a7348960000a35a9600366b2b960000a16296002e6681560000a70b96000e730a560001213256103a664a961001203a56103a6b389620004c02561006731a5600004b1256102e6b7096100045339600067302960000a63256102e6182560000a20bd60002730a960000414b96003a6613961000a01bd6001a6b81560005212956202e66639600004c10962006705a560000425a5610067311561004a629562022619956000049389620027319561001210256203a6113d61001200a56201a6399560000a10b96102666809610004503961006701b960000431396101a6b63960004461256200e669956000047125620027059561000460296201e6681561000423a5620066e5b960004a32896300e6b80961004a13096300e619a560000a2309630066c80961000a319563006639a5600004611563016619896100440489630226b13d610004139563002619a9600044202563006659896100043025630066383960000411256300a6199561000a2009640066e13d61000a108964012668096200045009640026c5b96103c4b00880002663cd60110ab388800066b1bd62110ab18900002627396202c402ccec02c411cd0c0000002a1f5da69c956102c4204d2c02c410cd2c02c4014d2c5e6615b96864267628e75c6799896200000029df5da60cb960000000299f000000295f000000291f5da65ca56100000028df642673b8e7000000289f5de739ba61000000285f5ca795bd62000000281f5e26c5bac100000027df5ca795a66063270614e75d667cb960000000279f000000275f000000271f5e2669b96600000026df000000269f000000265f632703a8e7000000261f00000025df000000259f5d662cbd60000000255f5d66bc8962000000251f5e2605cec06326c814e700000024df000000249f5e2619a665000000245f000000241f00000023df5ce7959565000000239f5da60c8963000000235f5d661cb961000000231f5ca73ca56000000022df5e2609b967000000229f5de7398a643de70394e75be7999563000000225f5d663ca962000000221f5de6e9ce6100000021df5be75c8960000000219f61e703b8e7000000215f5c67958a62000000211f5b6799bd6100000020df000000209f4126100ac04126008ac061e6c828e75ca70cb960000000205f5de6b5e161000000201f5de709aa640000001fdf5ba799a5630000001f9f3a26300ac03366000ac03a26110ac03a26018ac00000001f5f0000001f1f3a260016c00000001edf5d661c89643de6c3b8e73926700ac032a6500ac05e2609896932a6310ac032a6218ac03926328ac032a6028ac032a62016c032a61096c032a60116c00000001e9f39260296c05d269ca5633226710ac02466100ac02466008ac02be6118ac032266016c03226330ac02be61016c02be60096c03126b00ac032262296c00000001e5f32260316c01ca6300ac01ca6208ac01ca6110ac01ca6018ac03126638ac0322600a6c01ca60016c031266296c00000001e1f23e6900ac01c66700ac01c66608ac00d26200ac00d26108ac00d26010ac01c66328ac01c665016c01c66130ac01c66038ac01c662196c023e6048ac01c660296c023e61316c014a6710ac014a6618ac02aa6b096c014a6528ac014a66016c014a6330ac014a6238ac031265016c11466b00ac014a62296c01be6b18ac00526708ac00526610ac01be6b016c01be6930ac01466730ac01466638ac00526230ac00526138ac005263196c01be67316c005261296c01be6358ac01466058ac01be6160ac014661496c014a6300ac1146650a6c005260026c0146631a6c013e6e10ac0146612a6c00ca66316c0146620aac00c66c28ac0146601aac00c66b30ac00c66c116c00526200ac10526108ac10526010ac104a6e08ac00ca632a6c00c669396c00c66658ac00ca603a6c00c66560ac004a6c30ac00ca602aac00c669126c00ca6618ac113e6270ac00c662616c00ca66016c10ca6330ac10c6653a6c00c6661aac004a6660ac004a6b026c00466e196c00c66332ac00c6623aac013e6b016c104a6170ac00be6c58ac004a67326c004a663a6c00466b496c004a6c00ac104a662aac004a6b10ac104669596c00c6600bac00466b2a6c00466c02ac004a614aac00466b12ac003e70096c00be6b2aac004663716c00c6612a6c104a66316c104a6303ac0046655a6c004a6113ac004663626c00466c116c104a660a6c10be655aac0046625aac00be60726c00466062ac00367310ac0 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_5040 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 5040+j.val<614 then 12960+(5040+j.val) else 5040+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(5040+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 5040 0x0012e04c01000ac64c400014b2cc010012b34ce00012764ca0000ac5cc800014b1cc410004b74c20001275ccc0004ae2cc010012274ca0001265cce00012c1cc610004c64ca0000ae2cc210004e34d00000a084c200004c5ccc0000ae1cc610004384c200004e3cc21001425cc610004284c400004b5cd000004c5cc010004184c600004b64c010004e0cd600004084c80001215cd400004b5cc410004674d000004c4cc810004c34d600004e0cce10004774c210004e04d010004574d200004674c410004b34d800004764d400004c1cda0000a65ccc10004664d600004574c810004c3cc020004274d40000465cd80000a55cd010004174d600004664ce1000475cd010004c0cd410004274cc10004764c020004364da00004174ce10004664c22000473cdc00004074d010004274c02000454cdc0000464cd410004174c22000a25cca2000415cdc00004074c42000455cca20004164d41000425cd610004714de00004064d61000473cd02000435ccc2000453cda1000405cd81000423cde0000424cda10004064ce2000415cd02000435cc03000434cd220004164c03000425cc230004634c830004064c23000413cdc1000430ce000004214e00000405cc63000404cd42000424cca3000461cce3000432cd82000433ccc30004134d82000403cd82000404ccc30004004e20000401cde1000413cd03000433cc040004704c64000422cd23000404cc040004034d230004204dc2000410cdc20004014dc20004134c64000403cc64000420cd630004034c84000401cd63000a004ce4000430ccc40004104d83000400cd83000420cce40004114ce4000401cce4000410cd040004014d040004214c05000411cc05000420cc250004004d24000401cc25000410cc450004014c450004104c65000400cc6502cae3cc0a0004004c8502cae34c2a02c4184da902c4764e4802d2114ea602c4b14e8702c494ce6802ca634e8702c4b4cde902c4274e4802c460cee502c4c64c0a02c451cee502c4e34c8a02c432cee502c4c5cc4a02c4134ee502c403cee502c425ce8702cac34cca02c4064e8702c4b5cc8a02c414cea602c4e14d0a02d225ccea02cab34d0a02c4774c6a02c4e04d2a02c4b0ce2902c4674c8a02c455ce0902d225cc2b02c4364e0902c4714e8802c461ce8802c473ce2902c430cec602c4214ec602c411cec602c423ce8802c495cc2b02c4314ea702c415ce2902d2134d8a02c402cea702c471ce4902c4c1cccb02c493cd6a02c4374c2b02c475cc8b02c4074d2a02c4274c4b02c460ce6902c404ce4902c4174c6b02ca25cccb02c4264d6a02c4074c8b02c4134e6902c403ce6902c425cd8a02ca05cd0b02c4064d8a02c4264ceb02c435cd0b02ca32cdca02c405cdaa02ca134dca02c490cd6b02c472cd4b02c415cd2b02c433cdca02c453cd4b02d220cc2c02c404cdca02c424cd4b02c461cd8b02ca034d8b02c414cd6b02c4704dab02c4334d8b02c423cd8b02c451cdab02c4314dea02c421cdea02ca234c2c02c402cdea02c403cdab02c4534c2c02c424cc0c02c461cc6c02c470cc8c02c414cc2c02c4214dcb02c411cdcb02c404cc4c02c451ccac02c4234c8c02c413cc8c02ca01cccc02c4134cac02c403ccac02c431cccc02ca00cd0c02c412cccc02c421ccec02c430cd0c (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_5280 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 5280+j.val<614 then 12960+(5280+j.val) else 5280+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(5280+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 5280 0x04cb09cd6002e80acc8002e9334cc22114b1a9a802dd584ca002e8c9cc8102e9074c6204c5384d2104dd31cc2402e9334c0302e931cd2202df574c8104c5504d6202e932cc4304c5384c8204d42acd6002d559cc4002e931cc8302e7374c6202e9314ca302df55cda004d3084c0302e8c84dc002e9304cc304c4bacd4002e67acce004c509cc8204dd03cd6302d359cca002e905cc8302df564c6204c4baccc102e67acc2104d2e9cc0302df55cca202df39cc8102e8c84d0202e7364c4302e9034da204d333cd6302d53acc4002df53cda102dd574c6202e62acd4002e904cc24221435a88402e61acd6002d5584cc102e730ce2002df54cc4302e62accc104d5034e2102cb59cd2002e61acce102d5584c02211475a88402e60acd0102e62acc0202dd55cd2202cb59cc8102e61acc2202dd564c4302df50cda202e60acc4202c559cd4002dd55cc8302d3584c6202df514d2302df52cc2402e9014c65211435a90402c559ccc102dd50ce2002dd54cce302dd534da202e732cc0502cb3acd2002e809cc0402c559cc0202dd53cd2302dd54cc2402e7314c6502dd51cdc202cb3acc8102decacc6202d5574ca302dd53cc8402e7064c0502c53acd4004d2c84c8502cb584d0202dd514d8302dd52ccc402e8584c0502dccacdc002c53accc102dd51cd0402cb584c4302e6c84cc402dd52cc0502cb574e0002e679cc8402c53acc0202d5534e0102d3574c2402dd514c6502d353ce4002dd50cc852904004c0002c5584ca328c4104c00284a004c002884204c00280a104c00280a00cc002244004c00280a004c20280430cc0021ca004c002204204c00218a104c00218a00cc0021c420cc00218a004c201b04104c001aca004c002052104c001a8a104c001a8a00cc001ac420cc001a8a004c201a12004c001a84214c001384204c00138410cc001384014c001384104c20138400cc20134a304c000bca004c0012d2104c0012d200cc000bc4304c000444004c000bc4114c000b92004c000bc410cc200bc4014c20040a104c00040a00cc000b54104c00040a004c20040430cc000404214c0003d2104c0003d200cc000404114c2003d2004c20040410cc400404014c4003ca604c00040400cc6003ca514c000404004c80039430cc000394214c00031c104c00031c00cc000392514c00031c004c2002dc304c0002dc20cc00025e104c00025e00cc00029c214c00025e004c20021e304c00021e20cc00021e114c0001de30cc00019e504c0001de11cc00019e314c00019e21cc00015e604c00019e02cc00011e704c00011e60cc00015e50cc2000de70cc0000de614c0000de704c20005e904c00009e61cc00009e70cc20001e90cc00009e704c40001e904c20005cc04c00001e62cc00001e71cc20001cc0cc00001e714c40001cb1cc00001e70cc60001cb14c20001e704c80001c934c00001e04cc20001cb04c60001e234c60001c64cc000054e14c20001e134c80001c73cc400014e1cc20001c734c600014e14c40001c25cc20000b00cc00001c064c20000b004c20001e20cd000012e2cc40001c05cc600014c34c60001c24cca0000501cc20001c70cd000005014c40001e114c41000500cc600014764c400005004c80001c234d00000ae4cc40001475cc800014c0cd000014274c400004e5cc20 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_5520 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 5520+j.val<614 then 12960+(5520+j.val) else 5520+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(5520+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 5520 0x1d9ec1cc0015a670cc0015a6614c002228b1a88415a660cc20259c064c4015a651cc2015a6234c002494b1a944259c05cc800da830cc000da8214c000da811cc0023deb3a9040da8114c200da801cc200da810cc400da8014c402128b3a8840da800cc601d93014c200da8004c800da6b0cc0023deb1a9440da6b04c2015a600cce00da692cc0015a6004d002128b1a9040da673cc0001d6138007221f30a88401d603840701d60380270da6634c4005a8714c2005a861cc2005a870cc4005a833cc0005a8704c6005a8334c20235530a90405a6e04c0023d4b7290405a813cc400da6704ce0229534a88405a803cc60235eb3bc8405a8034c8005a6b3cc000da6614c0105a6b34c2005a8214cc005a6c1cc6005a820cce0211f30a90405a675cc00229eb7290405a8014d0005a665cc2005a811cc0105a6564c20235eb3a9a405a6934ca005a6074c00229530a94405a8104c6123d4b1bd441593014c2105a8004c81221534a904059f01cc60229eb3bd04059f014c8005a692cc01221530bc840af0704c002354b73c8405a691cc41059d04cc2005a605cce005a6534d20221eb72944059ee5cc6005a615cc01059533cc2005a634cc410595334c4005a6534c8105a624cc61221530a9a4059334cc20211eb73c8405a6134d6005a603cd60211534a94405a651cce1221eb3bd44059d02cc010593334ca0211530bd0404e903cc002294b73d0402f091cc2002f0734c0002f063cc00059530cc21211eb729a402f072cc4002f0904c80059332cc0102f034cc20221eb3a9e402f0534c6002f024cc4002f061cca00593314c6102f014cc6002f0704cc002f0334ca002f004cc8002f051ccc0211eb3bda402f032ccc004e9004c2102f0134cc002f003ccc02214b73d4402f0034ce002f012cd0002f032cc0102f030cd202354b1aa2402f003cc0102f031cc4102f0034c2102f012cc412214b1d08402f030cc8102f002cc6102f000cd4002f020cca12214b729e402f001cca104e8c64c410584c9cc8002f0104cc1211eb1aa2404e8c5cc8102f0004ce104e704cc4104dd50ccc02114b3d08402f0104c0202f000cc0204d5564c0002f0004c222214b3bde404dd50cc0104d555cc4004dd504c2104e659cc602114b1d10402e951cc20058b03cd6102e9514c400593014c232354b1a88804e7014d2102e9504c8004e8b34d4104d355cca02214b3aa4404d553cd0004df364c4104e7014c8204e609cce004e700cca204df35cc8104cb574c6004d553cc4104e6e64c22211eb1a88804d551cd4004e8274c8204d5514d6004d354cc4102e755cc2004e894cc0304d5504d8004d551ccc104cb564d002114b1be2404df34cc2204d550cd0102e754cca004e8934c8304d551cc0204cb564c4104d350cda004dc7acc0002e753cce004cb55cc8102e7534d0004d3514d2104d352cc2204e6c64c032214b3a90802e753cc2104d351cc6202e7534c4104cb534da004df32cc0302e7514d4002e752cc8102e750cd6004cb53cd212214b1a94804df314c6302e7384ca002e7514cc104c555cc0202e750cce104cb53cc8202e7504d0104cb534ca204e8104e012114b1bc8804c553cd4102e750cc2204c5534d6102e709cca02114b3a94802e934cc6202e82acc4004c553ccc204cb52cc0302e81acc6004c551cda1 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_5760 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 5760+j.val<614 then 12960+(5760+j.val) else 5760+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(5760+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 5760 0x12c400880000133614e012c40008200013333800000538084000153038800053303c00000b3724400013361421001330bc00001333a8e00013303c200013332900000b3714e0001334a421001530a56000053728400aca50080000153488020aca3108000ac47008000ac46088000aca0288000ac45188000aca1094000ac43288000ac45014000ac41308000ac403880002d430080002d420880002d411080002d401880002d250880002d401082002d231880002d400884002d212880002d221882002ca90880002d202882002c4b0080002d210942002ca62880002ca71882002ca53080002ca61140002c491882002c473080002c463880002c490142002c463082002c462940002c471942002c453140002c434882002c405880002c453086002c414940002c46188a002c433144002c404942002c431a40002c423146002c404888002c421a42002c413148002c402a42002c401a80002c40314a002c401282002c401a46002c400a84002c401248002c400286002c400a4a002c411150002c401950002c421940102c403082102c402940102c400952002c420944102c402886102c400894002c410946102c400096002c40188a102c4009481000532942402c40014a102c40088c1000532888402c40008e10012b0ccc10004b5cd000012b04ce102c410080202c40088020004b350a002c4000822000ab051000004b5cc410004b2d0c0000ab150010004b82522000ab0d0210004b1d100000ab050410004b828230004b2d0010004b0d1200004b82483000ab34c020004b1d0410004b2cda00004b150610004b739220004b0d0810012b4b8040004b050a1000ab1cc82000ab5bc630004b0cdc00004b738830004b34c620004b1cd41000ab04cc20004b14d610004b2cca20004b63c830004b70a210004b04d810004b1ccc2000ab04c030004b14ce2000ab625a30004b0cd02000ab1ba010014b0a5a40004b1cc030004b4b9c20004b14c230004b4aa210004b0cc430004b629a30004b04c630004b0ba60000ab2b9a30004b4bc640004b03e01000ab5a8850004b13a210004b2b9e20004b3b9a30004b4b9040004b3aa020004b33cc4000ab0aa220004b0a6800004b13da30004b2bd040004b48a420004b5a8c50004b33c050004b1bd24000ab03c850004b2b9640004b2bc450012b30886000ab0b9050004b03d440004b1bc85000ab608060004b016810004b0b9a40014b088070004b0aa030004b03cc50004b329650004b13925000ab029a50004b026230004b1a5e4000ab324260004b608660004b029e40004b1a9a50004b4a4060004b08a63000ab314c60004b3a8060004b125c50004b328260004b10a240004b289e50004b324860004b2a8660004b115e50044b1a4c60004b395060004b1a8a60044b028c6000ab0a4070004b1a4e60004b0a8c60004b125060004b028e6000ab188c70004b289660004b025260004b1a4270004b0a8070004b124470004b028270004b0a4670004b015860004b02487000ab014080004b114e70084b014280004b095070004b109270004b288280004b194080044b014480004b114280004b188680004b094480004b108880004b014680004b088a8259c934c20259c74cc00259cb04c80259e234c802594e2cc002ce803cc002494b3a904259c264c00 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_6000 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 6000+j.val<614 then 12960+(6000+j.val) else 6000+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(6000+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 6000 0x015e708964015e610964019e03096400de900964011e6189640254b18964009e908964011e601564011e330964005e910964009e62896400de338964001e918964009e61156400de048964001e901564001e63096400de039564001e719564009e139564001e348964005e23956400de10a564001e339564009e20a564009e112564001e049564001e502564005e11a564001e312564001e21a564005e102964001e02a5640014e19564001e10a964001e0129640054c39564011465956400d4b125640054960964015463a5640014b495640054c1256400946615640094b029640014959564081400b9640014b2a5640014c0296400941715640014b129640054271564009463a9640014371564005473a96400941625640154303964001455a5640154113964001436256400d4503964005415a96400d4313964001425a964005460396400140629640014703964001460b9641492b08820001451b9640d04b01400001432b96414cab114000014133964001403b96414c4b388000054103d64005400bd640014203d64001410bd640014013d640cd4b108200cd4b014000cd4b088401484b488000c1eb008001452b194200c5cb088200cd2b1940004dcb088000c94b2882004dcb008200cd2b09440050ab28840050ab194200c94b09440050ab11440050ab188800504b314000504b38840049cb18820045eb18800049cb10840045eb10820045eb01400045eb08840049cb00880045eb008600504b114a00504b188c004d4b3140004d4b388400504b014c003a6b0880004d4b2944003a6b0082004d4b0a400041eb28840041eb194200504b01401041eb11440041eb18880041eb09460041eb108a0041eb014800268b08800045cb094a00268b008200366b114000366b188400366b094200228b188000366b014400228b108200228b014000228b0884001e8b1882001a8b2880001e8b1084001e8b0142001a8b1140001a8b1884001a8b094200168b3080001a8b0144001a8b088800128b3880009040588800128b308200128b294000168b1144000e8b388200128b2886000e8b3084000e8b294200068b4880000a8b3884000e8b28880020425888000a8b294400028b488200068b3886000a8b288a00028b394200068b124000028b314400028b388800028b1a40001046588800028b124200028b02800010a1594800028b288c00028b024600068b014e00028b114c00028b189000028b094e00068b188210028b015000028b089200068b014210028b1140101042589000026b708200028b108610028b014410028b08881005f329420001f331400001f3388400026b5a400001f330860001f329440005f311480001f30a4000104058881001f302420009d348860001f3114a0001d358820005f300900001f3108e0001f3014c0001f308900001d349440005d32a420001d332400001d3488a0001f310821001f301401001d32a440001d31a820001f300861001d312840001d31a480001d30a860001d3124a0001d3028800026b0a5400015370840001d3024c00026b1a4a1001d311520001d3294210026b028a1001d310940001535a420001d3024010013371440001d3114810026b1894100133708a000153594c00026b015410013362440001335a820001d300901001533a8a012c4100800 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_6240 (j : Fin 240) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 6240+j.val<614 then 12960+(6240+j.val) else 6240+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(6240+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 240 6240 0x01cd33ba6722c430882004266635672004b6296b200ab1bd2b2084b4a9ab2004b3bd0b2004b5a98b01ec1809672416239667200ab03d4b3ac5082d832084b03d6b2044b13d4b01ec6629672044b0bd6b2004b1bd4b11d753a1672004b13d6b09e70625671317362d670c961839672004b03d8b01ec63b96701ec263567200ab029eb1317082167132603c5672044b129eb1c165602673accc74d822004b1a9eb11e62835671496639667149626066701ec13bd6701e708016709e6c825671496060e6701e733ad670326b82567149633a267031756156709d756196713167a8167132663826713166a856719d66a8d670326982d671326538a6713165a8d67031753a96704163a8567042623866704162a89670426138a6703266835670426038e670326b63d670c96660e670416c8396709e658396711d6ca8167049693cd6703263839670b16ba81670c9673a6670c96361a671316e64567141663aa6729d673b6670496e38e6703173825670b169a91670496c6026709e666456711e6560a673ac2715a0001d75629670b167a99670b26639a670b26260e6709e673cd67041703826709e6e3826709d6ea856711e6061a6701d753b9670b2633a6670c161802670317363d670c1608066704161845670b161aa9670b2603aa670326c392670316ca956709d6ca9967032696066709e6960e670316ba996709d6baa1670496362a6701e6b3cd670326761267041673d167032666166709e6661a6703169aa5670c160636670326561a67049633ba67041668066719d6c62e6703167aa967032663aa6703166aad673ac700ace8032616266701e6e39a67041638166709d65ab56701e6c6126719d638266703163ab567032623b667131618266701e633d1673ac072ce4309d61ab96704166636673ac0734e0401d6caa9670b16b8126701e628066701d733cd6701e6180a673ad2c12d8801e6080e673ac2c02ea33aca72aea319d6363e6701e6662a6701e693b6670316984d673ac8c2ae06031706226709d70626673acc74ae0621d62382c701d67ab96701e663ba6701e626366709d6e816673ac4714d86131603c6670b16c3be6711d613d9673aca762d8801d703d16711d62836673ad2702e0701d62abd6701e613be6701d708026709d61851673acc712e4601d733ae670316b826673ac2712ea43ac4c02e0709d6e63a6719d67386c713166382c719d6638ac73ac8732e070316982e671316538ac709d673d96704163382c7205400096404162386c72014100964201400896403166836670416038ec701d678516719d400096419d603a2c7199410096419940089640000001e1f0316383a67195430096412d4000964195411096412941009641294008964191411896418d431096418945089641854600964189431896412543089641254210964125411896418145189640b5430096403d40009640b541109640b540189640b1450096412143015640b143109640b142189640ad4600964099e0009640a947009640a946089640b14011564095e2009640394508964091e300964029e000964091e1109640394128964039430156403942095640394111564025e300964025e208964025e110964025e018964021e5009640354601564021e31096401de508964019e60096401de318964019e51096401de12896401de301564 (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_6480 (j : Fin 1) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if 6480+j.val<614 then 12960+(6480+j.val) else 6480+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(6480+j.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  apply eight_packet 1 6480 0x2012b029cb (by decide) _ j q
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem eight_tail (i : Fin 6481) (q : ℕ) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=(if i.val<614 then 12960+(i.val) else i.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) ∧
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=12960-(i.val)+12960*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  by_cases h : i.val < 240
  · let r : Fin 240 := ⟨i.val-0,by omega⟩
    rw [show i.val=0+r.val by change i.val=0+(i.val-0); omega]
    exact eight_0 r q
  by_cases h : i.val < 480
  · let r : Fin 240 := ⟨i.val-240,by omega⟩
    rw [show i.val=240+r.val by change i.val=240+(i.val-240); omega]
    exact eight_240 r q
  by_cases h : i.val < 720
  · let r : Fin 240 := ⟨i.val-480,by omega⟩
    rw [show i.val=480+r.val by change i.val=480+(i.val-480); omega]
    exact eight_480 r q
  by_cases h : i.val < 960
  · let r : Fin 240 := ⟨i.val-720,by omega⟩
    rw [show i.val=720+r.val by change i.val=720+(i.val-720); omega]
    exact eight_720 r q
  by_cases h : i.val < 1200
  · let r : Fin 240 := ⟨i.val-960,by omega⟩
    rw [show i.val=960+r.val by change i.val=960+(i.val-960); omega]
    exact eight_960 r q
  by_cases h : i.val < 1440
  · let r : Fin 240 := ⟨i.val-1200,by omega⟩
    rw [show i.val=1200+r.val by change i.val=1200+(i.val-1200); omega]
    exact eight_1200 r q
  by_cases h : i.val < 1680
  · let r : Fin 240 := ⟨i.val-1440,by omega⟩
    rw [show i.val=1440+r.val by change i.val=1440+(i.val-1440); omega]
    exact eight_1440 r q
  by_cases h : i.val < 1920
  · let r : Fin 240 := ⟨i.val-1680,by omega⟩
    rw [show i.val=1680+r.val by change i.val=1680+(i.val-1680); omega]
    exact eight_1680 r q
  by_cases h : i.val < 2160
  · let r : Fin 240 := ⟨i.val-1920,by omega⟩
    rw [show i.val=1920+r.val by change i.val=1920+(i.val-1920); omega]
    exact eight_1920 r q
  by_cases h : i.val < 2400
  · let r : Fin 240 := ⟨i.val-2160,by omega⟩
    rw [show i.val=2160+r.val by change i.val=2160+(i.val-2160); omega]
    exact eight_2160 r q
  by_cases h : i.val < 2640
  · let r : Fin 240 := ⟨i.val-2400,by omega⟩
    rw [show i.val=2400+r.val by change i.val=2400+(i.val-2400); omega]
    exact eight_2400 r q
  by_cases h : i.val < 2880
  · let r : Fin 240 := ⟨i.val-2640,by omega⟩
    rw [show i.val=2640+r.val by change i.val=2640+(i.val-2640); omega]
    exact eight_2640 r q
  by_cases h : i.val < 3120
  · let r : Fin 240 := ⟨i.val-2880,by omega⟩
    rw [show i.val=2880+r.val by change i.val=2880+(i.val-2880); omega]
    exact eight_2880 r q
  by_cases h : i.val < 3360
  · let r : Fin 240 := ⟨i.val-3120,by omega⟩
    rw [show i.val=3120+r.val by change i.val=3120+(i.val-3120); omega]
    exact eight_3120 r q
  by_cases h : i.val < 3600
  · let r : Fin 240 := ⟨i.val-3360,by omega⟩
    rw [show i.val=3360+r.val by change i.val=3360+(i.val-3360); omega]
    exact eight_3360 r q
  by_cases h : i.val < 3840
  · let r : Fin 240 := ⟨i.val-3600,by omega⟩
    rw [show i.val=3600+r.val by change i.val=3600+(i.val-3600); omega]
    exact eight_3600 r q
  by_cases h : i.val < 4080
  · let r : Fin 240 := ⟨i.val-3840,by omega⟩
    rw [show i.val=3840+r.val by change i.val=3840+(i.val-3840); omega]
    exact eight_3840 r q
  by_cases h : i.val < 4320
  · let r : Fin 240 := ⟨i.val-4080,by omega⟩
    rw [show i.val=4080+r.val by change i.val=4080+(i.val-4080); omega]
    exact eight_4080 r q
  by_cases h : i.val < 4560
  · let r : Fin 240 := ⟨i.val-4320,by omega⟩
    rw [show i.val=4320+r.val by change i.val=4320+(i.val-4320); omega]
    exact eight_4320 r q
  by_cases h : i.val < 4800
  · let r : Fin 240 := ⟨i.val-4560,by omega⟩
    rw [show i.val=4560+r.val by change i.val=4560+(i.val-4560); omega]
    exact eight_4560 r q
  by_cases h : i.val < 5040
  · let r : Fin 240 := ⟨i.val-4800,by omega⟩
    rw [show i.val=4800+r.val by change i.val=4800+(i.val-4800); omega]
    exact eight_4800 r q
  by_cases h : i.val < 5280
  · let r : Fin 240 := ⟨i.val-5040,by omega⟩
    rw [show i.val=5040+r.val by change i.val=5040+(i.val-5040); omega]
    exact eight_5040 r q
  by_cases h : i.val < 5520
  · let r : Fin 240 := ⟨i.val-5280,by omega⟩
    rw [show i.val=5280+r.val by change i.val=5280+(i.val-5280); omega]
    exact eight_5280 r q
  by_cases h : i.val < 5760
  · let r : Fin 240 := ⟨i.val-5520,by omega⟩
    rw [show i.val=5520+r.val by change i.val=5520+(i.val-5520); omega]
    exact eight_5520 r q
  by_cases h : i.val < 6000
  · let r : Fin 240 := ⟨i.val-5760,by omega⟩
    rw [show i.val=5760+r.val by change i.val=5760+(i.val-5760); omega]
    exact eight_5760 r q
  by_cases h : i.val < 6240
  · let r : Fin 240 := ⟨i.val-6000,by omega⟩
    rw [show i.val=6000+r.val by change i.val=6000+(i.val-6000); omega]
    exact eight_6000 r q
  by_cases h : i.val < 6480
  · let r : Fin 240 := ⟨i.val-6240,by omega⟩
    rw [show i.val=6240+r.val by change i.val=6240+(i.val-6240); omega]
    exact eight_6240 r q
  by_cases h : i.val < 6481
  · let r : Fin 1 := ⟨i.val-6480,by omega⟩
    rw [show i.val=6480+r.val by change i.val=6480+(i.val-6480); omega]
    exact eight_6480 r q
  omega

theorem representation_eight {n : ℕ} (hn : 254 ≤ n) :
    (∃ y : Fin 8 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i=n ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 8,(s+j)) := by
  by_cases hs : n < 614
  · let i : Fin 360 := ⟨n-254,by omega⟩
    rw [show n=254+i.val by dsimp [i];omega]
    exact eight_small i
  by_cases h : n%12960 < 6481
  · let i : Fin 6481 := ⟨n%12960,h⟩
    by_cases h' : i.val < 614
    · have H := (eight_tail i (n/12960-1)).1
      rw [if_pos h',show 12960+i.val+12960*(n/12960-1)=n by
        change n%12960<614 at h'
        change 12960+n%12960+12960*(n/12960-1)=n
        omega] at H
      exact H
    · have H := (eight_tail i (n/12960)).1
      rw [if_neg h',show i.val+12960*(n/12960)=n by exact Nat.mod_add_div n 12960] at H
      exact H
  · let i : Fin 6481 := ⟨12960-n%12960,by omega⟩
    have H := (eight_tail i (n/12960)).2
    rw [show 12960-i.val+12960*(n/12960)=n by dsimp [i];omega] at H
    exact H

/-- Exceptional lower totals only. When the difference from the minimum
has no sufficiently short divisor sum, find a covering list of k divisors. -/
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, 2^k-2 ≤ n → n < k.factorial →
    let s := ∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p
    let r := k - (k.factorial).primeFactors.card
    (¬ ∃ h : ℕ, h < r ∧ ∃ d : Fin h → ℕ,
      (∀ i, 0 < d i ∧ d i ∣ k.factorial) ∧ ∑ i, d i = n-s-r) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i ∧ x i ∣ k.factorial) ∧
      (∑ i, x i) = n ∧
      ∀ p ∈ (k.factorial).primeFactors, ∃ i, p ^ (k.factorial).factorization p ∣ x i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392684.main := by
  intro h₁ h₂ k hk n hn
  by_cases h3 : k=3
  · subst k
    exact A392684.representation_three (by simpa using hn)
  by_cases h4 : k=4
  · subst k
    exact A392684.representation_four (by simpa using hn)
  by_cases h5 : k=5
  · subst k
    exact A392684.representation_five (by simpa using hn)
  by_cases h6 : k=6
  · subst k
    exact A392684.representation_six (by simpa using hn)
  by_cases h7 : k=7
  · subst k
    exact representation_seven (by simpa using hn)
  by_cases h8 : k=8
  · subst k
    exact representation_eight (by simpa using hn)
  have large : 9 ≤ k := by omega
  by_cases htail : k.factorial ≤ n
  · exact tableTail h₂ large htail
  have hmin : (∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p) +
      (k - (k.factorial).primeFactors.card) ≤ 2 ^ k - 2 := by
    by_cases small : k < 64
    · exact initialSmall (by omega) small
    · exact initialMin (by omega)
  let s := ∑ p ∈ (k.factorial).primeFactors, p ^ (k.factorial).factorization p
  let r := k - (k.factorial).primeFactors.card
  by_cases hshort : ∃ h : ℕ, h < r ∧ ∃ d : Fin h → ℕ,
      (∀ i, 0 < d i ∧ d i ∣ k.factorial) ∧ ∑ i, d i = n-s-r
  · exact initialInterval hmin hshort hn
  obtain ⟨x,hx,hs,hp⟩ := h₁ k large n hn (by omega) hshort
  refine ⟨x,fun i => (hx i).1,hs,1,by decide,?_⟩
  rw [initialFactorial]
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => (hx i).2)
    (initialCovers k.factorial_pos ?_)
  intro p hpk
  obtain ⟨i,hi⟩ := hp p hpk
  exact hi.trans (Finset.dvd_lcm (f:=x) (Finset.mem_univ i))

end OMA.R_oeis_a392684_R2
