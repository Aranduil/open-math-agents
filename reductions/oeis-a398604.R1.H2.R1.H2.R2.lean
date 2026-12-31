import OMAReductions.R_oeis_a398604_R1_H2_R1

-- Reduction of oeis-a398604.R1.H2.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A398604
-- Source: reductions/oeis-a398604.R1.lean by @i-qedaudit
-- Credit: @Deldor14 for the step divisors, @sunidhiashtekar for the bounded target.

/-!
# Sieve at a marked square

Compare the three filters in @thatoneguy006’s R1. Here we eliminate the
position j entirely and need no prime factorization of the marked root.

A 38-term interval spanning the square must extend a total of 37 steps.
We find two obstructions whose distances sum to at most 38, so the interval
cannot avoid both. This leaves a finite test in just the square root and
a step multiplier, with residue filters mod 23² and 31². We prove the
step and residue restrictions, the implication from the sieve test and
two explicit improved upper bounds. The finite sieve remains to certify.
-/

namespace OMA.R_oeis_a398604_R1_H2_R1_H2_R2

open OMA.S_oeis_a398604

-- Source: reductions/oeis-a398604.R1.lean
-- Credit: @i-qedaudit for inert_sq and inert_window.
private theorem inert_sq {r a : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (h : SumTwoSq a) (hd : r ∣ a) : r^2 ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨x,y,hxy⟩ := h
  have he := (Nat.eq_sq_add_sq_iff.mp ⟨x,y,hxy⟩) r
    (Nat.mem_primeFactors.mpr ⟨hr,hd,ha⟩) h₃
  rw [← Nat.factorization_def a hr] at he
  have h₁ := (hr.dvd_iff_one_le_factorization ha).mp hd
  apply (hr.pow_dvd_iff_le_factorization ha).mpr
  obtain ⟨k,hk⟩ := he
  omega

/-- An unforced inert prime has exactly one multiple along the progression.
Its index lies in the intersection of the first and last blocks of length r. -/
private theorem inert_window {n m d r : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (hlen : r ≤ n) (hstep : ¬ r ∣ d) (hb : d*(n-1) ≤ m)
    (hnorm : ∀ i < n, SumTwoSq (m-d*i)) :
    ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-d*i ∧ ∀ j < n, (r ∣ m-d*j ↔ j=i) := by
  let : Fact r.Prime := ⟨hr⟩
  have hdu : (d : ZMod r) ≠ 0 := fun e => hstep ((ZMod.natCast_eq_zero_iff d r).mp e)
  let z : ZMod r := (m : ZMod r) / (d : ZMod r)
  let i := z.val
  have hir : i < r := ZMod.val_lt z
  have bound (j : ℕ) (hj : j < n) : d*j ≤ m :=
    (Nat.mul_le_mul_left d (show j ≤ n-1 by omega)).trans hb
  have cast_i : (d : ZMod r)*(i : ZMod r) = (m : ZMod r) := by
    change (d : ZMod r)*(z.val : ZMod r) = _
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
  have hdiv (j : ℕ) (hj : j < n) :
      r ∣ m - d*j ↔ (d : ZMod r)*(j : ZMod r) = (m : ZMod r) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (bound _ hj), Nat.cast_mul, sub_eq_zero]
    exact eq_comm
  have hin : i < n := lt_of_lt_of_le hir hlen
  have divi := (hdiv i hin).mpr cast_i
  have sqi := inert_sq hr h₃ (hnorm i hin) divi
  have short : n ≤ i+r := by
    by_contra! h
    have e : m-d*i = (m-d*(i+r))+d*r := by
      have hj := bound (i+r) h
      rw [Nat.mul_add] at hj ⊢
      omega
    have divj : r ∣ m-d*(i+r) := (Nat.dvd_add_iff_left (Nat.dvd_mul_left r d)).mpr (e ▸ divi)
    have sqj := inert_sq hr h₃ (hnorm (i+r) h) divj
    have prod := (Nat.dvd_add_iff_right sqj).mpr (e ▸ sqi)
    rw [pow_two] at prod
    exact hstep ((Nat.mul_dvd_mul_iff_right hr.pos).mp prod)
  refine ⟨i,hir,by omega,sqi,?_⟩
  intro j hj
  refine ⟨fun h => ?_, fun h => h ▸ divi⟩
  have equal := (hdiv j hj).mp h
  have eqcast := mul_left_cancel₀ hdu (equal.trans cast_i.symm)
  have eqmod := (ZMod.natCast_eq_natCast_iff j i r).mp eqcast
  change j%r = i%r at eqmod
  rw [Nat.mod_eq_of_lt hir] at eqmod
  by_cases hjr : j < r
  · simpa [Nat.mod_eq_of_lt hjr] using eqmod
  · have hq : 1 ≤ j/r := (Nat.one_le_div_iff hr.pos).mpr (by omega)
    have hmul := Nat.le_mul_of_pos_right r hq
    have hrec := Nat.mod_add_div j r
    omega



/-- A compact parametrization independent of the position of the square. -/
def H1 : Prop := ∀ B d j t : ℕ, B ≤ 50000000000 → 0 < d → 4 ∣ d →
    IsAP SumTwoSq 38 B d → j < 38 → B-j*d=t^2 →
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 76973 ∧ d = 17556*h ∧ t ≤ 223606 ∧
      ∀ p : ℕ, p=23 ∨ p=31 → p ∣ d ∨
        ∃ a < p, p^2 ∣ t^2+a*d ∨ (a*d ≤ t^2 ∧ p^2 ∣ t^2-a*d)

/-- Two obstructed offsets with no space between them for 38 terms. -/
def H2 : Prop := ∀ h t : ℕ, 1 ≤ h → h ≤ 76973 → t ≤ 223606 → t % 2 = 1 →
    let d := 17556*h
    t.Coprime d →
    (∀ p : ℕ, p=23 ∨ p=31 → p ∣ d ∨
      ∃ a < p, p^2 ∣ t^2+a*d ∨ (a*d ≤ t^2 ∧ p^2 ∣ t^2-a*d)) →
    t ≠ 159373 → t ≠ 163841 →
    let obstruction := fun m : ℕ =>
      ∃ p ≤ 4096, p.Prime ∧ p%4=3 ∧ p ∣ m ∧ ¬ p^2 ∣ m
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r+s ≤ 38 ∧
      (t^2 < r*d ∨ obstruction (t^2-r*d)) ∧
      (50000000000 < t^2+s*d ∨ obstruction (t^2+s*d))

set_option maxHeartbeats 1500000 in
theorem H1_holds : H1 := by
  intro B d j t cap hd four ap hj sq
  have room : d*(38-1) ≤ B := by simpa [Nat.mul_comm] using (ap 37 (by decide)).1
  have norms (i : ℕ) (hi : i < 38) : SumTwoSq (B-d*i) := by
    simpa [Nat.mul_comm] using (ap i hi).2
  have small (p : ℕ) (hp : p.Prime) (hm : p%4=3) (hle : p ≤ 19) : p ∣ d := by
    by_contra nd
    obtain ⟨i,hi,hlo,_⟩ := inert_window hp hm (show p ≤ 38 by omega) nd room norms
    omega
  have a := small 3 (by decide) (by decide) (by decide)
  have b := small 7 (by decide) (by decide) (by decide)
  have c := small 11 (by decide) (by decide) (by decide)
  have e := small 19 (by decide) (by decide) (by decide)
  have div : 17556 ∣ d := by
    have f : 12 ∣ d := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd four a
    have g : 84 ∣ d := (show Nat.Coprime 12 7 by decide).mul_dvd_of_dvd_of_dvd f b
    have l : 924 ∣ d := (show Nat.Coprime 84 11 by decide).mul_dvd_of_dvd_of_dvd g c
    exact (show Nat.Coprime 924 19 by decide).mul_dvd_of_dvd_of_dvd l e
  clear a b c e small
  obtain ⟨h,hh⟩ := div
  refine ⟨h,by omega,by omega,hh,?_,?_⟩
  · by_contra! gt
    have u := Nat.pow_le_pow_left (show 223607 ≤ t by omega) 2
    omega
  intro p hp
  by_cases dv : p ∣ d
  · exact Or.inl dv
  right
  have pr : p.Prime := by rcases hp with rfl|rfl <;> decide
  obtain ⟨i,hi,lo,hit,_⟩ := inert_window pr (by omega) (show p ≤ 38 by omega) dv room norms
  have ri := (ap i (by omega)).1
  have rj := (ap j hj).1
  rw [Nat.mul_comm d i] at hit
  rcases le_total i j with ij|ji
  · refine ⟨j-i, by omega, Or.inl ?_⟩
    have le := Nat.mul_le_mul_right d ij
    rw [Nat.sub_mul, ← sq, show B-j*d+(j*d-i*d)=B-i*d by omega]
    exact hit
  · refine ⟨i-j, by omega, Or.inr ?_⟩
    have le := Nat.mul_le_mul_right d ji
    rw [Nat.sub_mul, ← sq]
    exact ⟨by omega, by rwa [show B-j*d-(i*d-j*d)=B-i*d by omega]⟩

/-- Explicit positive progression ending at 14905571017. -/
theorem improved38 : IsAP SumTwoPosSq 38 14905571017 356474580 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide, 6851, 121896, by decide, by decide, by decide⟩
  · exact ⟨by decide, 45666, 111641, by decide, by decide, by decide⟩
  · exact ⟨by decide, 32156, 114711, by decide, by decide, by decide⟩
  · exact ⟨by decide, 53534, 104739, by decide, by decide, by decide⟩
  · exact ⟨by decide, 54976, 102261, by decide, by decide, by decide⟩
  · exact ⟨by decide, 13494, 113759, by decide, by decide, by decide⟩
  · exact ⟨by decide, 62881, 93876, by decide, by decide, by decide⟩
  · exact ⟨by decide, 66074, 89691, by decide, by decide, by decide⟩
  · exact ⟨by decide, 13011, 109016, by decide, by decide, by decide⟩
  · exact ⟨by decide, 21049, 106086, by decide, by decide, by decide⟩
  · exact ⟨by decide, 32961, 101264, by decide, by decide, by decide⟩
  · exact ⟨by decide, 3754, 104739, by decide, by decide, by decide⟩
  · exact ⟨by decide, 1251, 103084, by decide, by decide, by decide⟩
  · exact ⟨by decide, 21866, 98961, by decide, by decide, by decide⟩
  · exact ⟨by decide, 17319, 98056, by decide, by decide, by decide⟩
  · exact ⟨by decide, 36394, 90741, by decide, by decide, by decide⟩
  · exact ⟨by decide, 21576, 93469, by decide, by decide, by decide⟩
  · exact ⟨by decide, 41354, 84471, by decide, by decide, by decide⟩
  · exact ⟨by decide, 64584, 65711, by decide, by decide, by decide⟩
  · exact ⟨by decide, 43101, 79214, by decide, by decide, by decide⟩
  · exact ⟨by decide, 11636, 87411, by decide, by decide, by decide⟩
  · exact ⟨by decide, 32646, 79711, by decide, by decide, by decide⟩
  · exact ⟨by decide, 5844, 83839, by decide, by decide, by decide⟩
  · exact ⟨by decide, 33861, 74566, by decide, by decide, by decide⟩
  · exact ⟨by decide, 20909, 76896, by decide, by decide, by decide⟩
  · exact ⟨by decide, 53634, 55831, by decide, by decide, by decide⟩
  · exact ⟨by decide, 40321, 63336, by decide, by decide, by decide⟩
  · exact ⟨by decide, 1821, 72646, by decide, by decide, by decide⟩
  · exact ⟨by decide, 45499, 53424, by decide, by decide, by decide⟩
  · exact ⟨by decide, 19574, 64689, by decide, by decide, by decide⟩
  · exact ⟨by decide, 5164, 64689, by decide, by decide, by decide⟩
  · exact ⟨by decide, 43899, 43906, by decide, by decide, by decide⟩
  · exact ⟨by decide, 8164, 58581, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2214, 56009, by decide, by decide, by decide⟩
  · exact ⟨by decide, 17001, 49964, by decide, by decide, by decide⟩
  · exact ⟨by decide, 17946, 45901, by decide, by decide, by decide⟩
  · exact ⟨by decide, 31059, 33284, by decide, by decide, by decide⟩
  · exact ⟨by decide, 8769, 40486, by decide, by decide, by decide⟩

/-- Explicit positive progression ending at 24370924033. -/
theorem improved39 : IsAP SumTwoPosSq 39 24370924033 289375548 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide, 20748, 154727, by decide, by decide, by decide⟩
  · exact ⟨by decide, 23406, 153407, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2364, 154229, by decide, by decide, by decide⟩
  · exact ⟨by decide, 49058, 145245, by decide, by decide, by decide⟩
  · exact ⟨by decide, 88396, 124095, by decide, by decide, by decide⟩
  · exact ⟨by decide, 36518, 146937, by decide, by decide, by decide⟩
  · exact ⟨by decide, 5732, 150339, by decide, by decide, by decide⟩
  · exact ⟨by decide, 16821, 148534, by decide, by decide, by decide⟩
  · exact ⟨by decide, 18600, 147343, by decide, by decide, by decide⟩
  · exact ⟨by decide, 13726, 146895, by decide, by decide, by decide⟩
  · exact ⟨by decide, 74032, 126477, by decide, by decide, by decide⟩
  · exact ⟨by decide, 33978, 141539, by decide, by decide, by decide⟩
  · exact ⟨by decide, 62119, 130536, by decide, by decide, by decide⟩
  · exact ⟨by decide, 47430, 135497, by decide, by decide, by decide⟩
  · exact ⟨by decide, 51435, 132944, by decide, by decide, by decide⟩
  · exact ⟨by decide, 64682, 125883, by decide, by decide, by decide⟩
  · exact ⟨by decide, 55033, 129276, by decide, by decide, by decide⟩
  · exact ⟨by decide, 10526, 139071, by decide, by decide, by decide⟩
  · exact ⟨by decide, 47595, 129988, by decide, by decide, by decide⟩
  · exact ⟨by decide, 50370, 127811, by decide, by decide, by decide⟩
  · exact ⟨by decide, 49047, 127192, by decide, by decide, by decide⟩
  · exact ⟨by decide, 350, 135255, by decide, by decide, by decide⟩
  · exact ⟨by decide, 7184, 133989, by decide, by decide, by decide⟩
  · exact ⟨by decide, 69102, 113755, by decide, by decide, by decide⟩
  · exact ⟨by decide, 40500, 125641, by decide, by decide, by decide⟩
  · exact ⟨by decide, 74118, 107903, by decide, by decide, by decide⟩
  · exact ⟨by decide, 35796, 124763, by decide, by decide, by decide⟩
  · exact ⟨by decide, 7986, 128429, by decide, by decide, by decide⟩
  · exact ⟨by decide, 19215, 126092, by decide, by decide, by decide⟩
  · exact ⟨by decide, 52446, 115015, by decide, by decide, by decide⟩
  · exact ⟨by decide, 27568, 122187, by decide, by decide, by decide⟩
  · exact ⟨by decide, 23637, 121826, by decide, by decide, by decide⟩
  · exact ⟨by decide, 37409, 117096, by decide, by decide, by decide⟩
  · exact ⟨by decide, 73918, 96735, by decide, by decide, by decide⟩
  · exact ⟨by decide, 13376, 119805, by decide, by decide, by decide⟩
  · exact ⟨by decide, 28062, 115997, by decide, by decide, by decide⟩
  · exact ⟨by decide, 26676, 115073, by decide, by decide, by decide⟩
  · exact ⟨by decide, 14106, 116039, by decide, by decide, by decide⟩
  · exact ⟨by decide, 14565, 114728, by decide, by decide, by decide⟩


set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a398604_R1_H2_R1.H2 := by
  intro param sieve B d cap hd four ap j hj t odd cop sq
  by_cases u : t = 159373
  · subst t
    exact ⟨22652,157755,by decide,by decide,by decide⟩
  by_cases v : t = 163841
  · subst t
    exact ⟨20200,162591,by decide,by decide,by decide⟩
  obtain ⟨h,lo,hi,hd',ht,res⟩ := param B d j t cap hd four ap hj sq
  subst d
  obtain ⟨r,s,hr,hs,short,below,above⟩ := sieve h t lo hi ht odd cop res u v
  exfalso
  rcases le_or_gt (j+r) 37 with low|high
  · clear above
    obtain ⟨le,hit⟩ := ap (j+r) (by omega)
    rw [Nat.add_mul] at le hit
    rw [← Nat.sub_sub, sq] at hit
    rcases below with no|⟨p,_,hp,hm,dv,nd⟩
    · omega
    · exact nd (inert_sq hp hm hit dv)
  · clear below
    have sj : s ≤ j := by omega
    have mul := Nat.mul_le_mul_right (17556*h) sj
    have room := (ap j hj).1
    have add : B-(j-s)*(17556*h) = t^2+s*(17556*h) := by
      clear * - mul room sq
      rw [Nat.sub_mul, ← sq]
      omega
    have hit := (ap (j-s) (by omega)).2
    rw [add] at hit
    rcases above with no|⟨p,_,hp,hm,dv,nd⟩
    · omega
    · exact nd (inert_sq hp hm hit dv)

end OMA.R_oeis_a398604_R1_H2_R1_H2_R2
